(ns urd.consensus.attest
  "Real vote attestations, and the commit certificates built from them.

  Every algorithm here takes its attestation scheme as configuration -- a
  `{:sign-vote :verify-vote}` pair -- and each one ships a `test-attestations`
  that is a hash of the voter and the payload. Those are labelled NOT
  CRYPTOGRAPHY in capitals and they mean it: anyone who can read the namespace
  can mint a vote for any validator. They exist to give tests the SHAPE, and
  `round-robin`'s `init` refuses to start without a scheme precisely so the
  stub cannot be reached by accident. This namespace is the thing `init` is
  waiting for.

  ## What an attestation is, and why it is not message authentication

  `urd.consensus.auth` already signs every message on the wire, and it is not
  enough. It proves who SENT a message; an attestation must prove who VOTED,
  and those separate the moment a vote is relayed. `answer-want-votes` exists
  to hand one peer another peer's votes, and `record-vote`'s docstring records
  what happened when votes were bare names: `:vote-bundle` and `:catchup`
  amounted to \"here are the validators I say voted\", and one peer could hand
  us a quorum it invented. An attestation is what makes a vote transferable
  through a party nobody trusts.

  ## The seam is `(voter payload)`, and the payload must bind the height

  Tendermint already took a payload -- `[height round value-id]` -- and its
  docstring gives the argument: without the height a signature replays at every
  later height, without the round it replays across rounds of the same height.
  Round-robin signed a bare `proposal-id`, which is NOT height-bound. That is
  safe only as long as a proposal id never repeats, and a proposal id may be a
  `snapshot-id` is a \"UUID or content-hash\" -- under the content-hash reading,
  proposing the same value at two heights yields the same id, and a vote cast
  at the first is a valid vote at the second. Round-robin now signs
  `[height proposal-id]`; Bullshark needs no change because `header-id` already
  digests the author and round along with the content.

  This namespace never looks inside a payload. It signs whatever the algorithm
  says a vote covers, which is what lets one implementation serve all three.

  ## Canonical CBOR, so a certificate is checkable off-platform

  An attestation covers `(wire/signing-bytes {:kind :urd/vote-v2 ...})` -- the same
  RFC 8949 encoding a transaction signature covers, for the same reason: a
  light client that wants to check that height H was really decided should not
  have to be written in Clojure to do it. `doc/interop/verify_certificate.py` verifies one.

  `:kind` is a discriminator. The vote payload and the transaction payload
  already have disjoint key sets, so their encodings could not collide anyway,
  but a security property that holds by accident of field naming is one field
  rename away from not holding.

  Validators use synchronous JVM signing and verification during state-machine
  transitions. Light clients use the asynchronous verify-certificate API on
  either platform. Every production vote uses RFC 10073 ML-DSA-65 + Ed25519."
  (:require [clojure.core.async :refer [go <!]]
            [org.replikativ.geheimnis.composite-sign :as sign]
            [urd.consensus.node :as node]
            [urd.wire :as wire]))

;; ============================================================
;; What a vote covers
;; ============================================================

(defn vote-bytes
  "The bytes an attestation by `voter` over `payload` covers.

  `payload` is opaque and algorithm-defined: round-robin's `[height
  proposal-id]`, Tendermint's `[height round value-id]`, Bullshark's
  `header-id`. Whatever it is, it must already identify the vote uniquely --
  see the namespace docstring on what a payload that omits the height buys an
  attacker."
  [chain voter payload]
  (wire/signing-bytes {:kind :urd/vote-v2 :chain chain :voter voter :payload payload}))

;; ============================================================
;; The synchronous seam
;; ============================================================

(defn voter-verifier
  "Verify hybrid votes against a lookup of trusted composite public keys."
  [chain public-keys]
  #?(:clj
     (fn [voter payload signature]
       (boolean
        (when-let [public-key (get public-keys voter)]
          (try
            (sign/verify-sync public-key (vote-bytes chain voter payload) signature)
            (catch Exception _ false)))))
     :cljs (throw (ex-info "Use verify-certificate on ClojureScript" {}))))

(defn attestations
  "The mandatory production composite attestation scheme: `{:sign-vote :verify-vote}`.

  Config:

    :chain        this deployment's identifier. REQUIRED. Without it a vote
                  signed on a testnet is a valid vote on mainnet, which is the
                  same argument `urd.consensus.auth` makes about messages.
    :peer-id      who we are. We can only sign as ourselves.
    :private-key  64-byte composite private key
    :public-keys  `{voter 1984-byte-composite-public-key}` for every validator we will
                  believe a vote from

  Drop-in for any algorithm's `test-attestations`. Throws on a partial config
  -- a validator that cannot check its peers' votes should refuse to start
  rather than start and count them.

  `verify-vote` returns `true` or `false` and never throws: it is called on
  attacker-supplied bytes from inside a state machine, and a malformed
  signature is a vote to ignore, not a node to crash. An UNKNOWN voter is false
  for the same reason, though `record-vote` has already checked the validator
  set by the time this runs."
  [{:keys [chain peer-id private-key public-keys]}]
  #?(:cljs
     (throw (ex-info (str "urd.consensus.attest/attestations is JVM-only: the "
                          "sign/verify seam is synchronous and ClojureScript "
                          "requires synchronous composite signatures. Use verify-certificate, "
                          "which is asynchronous and portable.")
                     {:platform :cljs
                      :chain chain :peer-id peer-id}))
     :clj
     (do
       (when-not (and chain peer-id private-key (seq public-keys))
         (throw (ex-info (str "attestations needs :chain, :peer-id, :private-key "
                              "and :public-keys")
                         {:missing (remove #(get {:chain chain :peer-id peer-id
                                                  :private-key private-key
                                                  :public-keys public-keys} %)
                                           [:chain :peer-id :private-key :public-keys])})))
       (when-not (and (bytes? private-key) (= sign/private-key-size (alength ^bytes private-key))
                      (every? (fn [[_ public-key]]
                                (and (bytes? public-key)
                                     (= sign/public-key-size (alength ^bytes public-key))))
                              public-keys))
         (throw (ex-info "Attestations require composite validator keys" {:peer-id peer-id})))
       {:sign-vote
        (fn sign-vote [voter payload]
          ;; We hold one private key. Being asked to sign as somebody else is a
          ;; caller bug, and a silent self-signature under their name would be
          ;; a vote that verifies against the wrong key and is dropped far from
          ;; here.
          (when-not (= voter peer-id)
            (throw (ex-info "cannot sign a vote as another validator"
                            {:asked-for voter :we-are peer-id})))
          (sign/sign-sync private-key (vote-bytes chain voter payload)))

        :verify-vote (voter-verifier chain public-keys)})))

;; ============================================================
;; Commit certificates
;; ============================================================

(defn generate-keypair
  "Generate a composite vote keypair, independent of the transport identity."
  []
  (sign/generate-keypair))

(defn byzantine-quorum-size
  "floor(2n/3) + 1 -- the threshold a CERTIFICATE must meet.

  Deliberately NOT `round-robin/quorum-size`, which is a crash-fault majority
  of floor(n/2)+1. The two differ from n=5 on and are supposed to: round-robin
  is a CFT reference algorithm deciding locally among peers it assumes are
  merely slow, while a certificate is a claim made TO A STRANGER under an
  adversarial assumption, where the property that matters is that two quorums
  intersect in more than f members.

  `quorum-thresholds-are-intentionally-different` in the generative tests pins
  the distinction so that nobody 'fixes' one to match the other. That test used
  to compute this inline, because the previous home for it -- `urd.crypto` --
  was an uncalled certificate layer that was deleted."
  [n]
  (node/byzantine-threshold n))

(defn certificate
  "A portable, third-party-checkable proof that `payload` was decided.

  `votes` is `{voter attestation}`, exactly as an algorithm accumulates it --
  round-robin's `(get (:votes state) proposal-id)`, and what it already
  broadcasts on `:finalizations`.

  ## There is no `:height` field, on purpose

  The obvious shape carries `{:chain :height :payload :votes}`, and it is
  wrong. Only `:payload` is covered by the signatures, so a `:height` beside it
  is a number an attacker rewrites freely -- and a verifier that returned
  `:valid? true` next to an attacker's height would be worse than one that
  never mentioned the height at all, because a caller would read it.

  The height belongs INSIDE the payload, which is exactly why round-robin's
  payload is now `[height proposal-id]` rather than a bare id. A caller that
  wants the height reads it from there, where the validators signed it. `:chain`
  is carried because it is signed too -- `vote-bytes` covers it -- so the
  verifier can be handed nothing but the certificate and the validator set."
  [{:keys [chain payload votes]}]
  {:kind :urd/commit-certificate
   :chain chain
   :payload payload
   :votes votes})

(defn verify-certificate
  "Check a certificate against `public-keys`. Returns a CHANNEL.

  Asynchronous, and therefore portable: this is the half of the attestation
  story a browser or Node light client actually needs, and Web Crypto gives it
  no synchronous option. Validators do not call this -- they verify each vote
  as it arrives, synchronously, through `verify-vote`.

  Returns `{:valid? bool :voters #{...} :quorum n :of n}`, not a bare boolean:
  a certificate one signature short of quorum and a certificate signed by
  nobody are different situations, and a caller that can only see `false`
  cannot tell them apart.

  Counts DISTINCT voters that are in `public-keys` and whose attestation
  verifies over this certificate's own `:chain` and `:payload`. A voter outside
  the set contributes nothing however well-formed its signature, which is what
  stops an attacker who mints keys freely from manufacturing a quorum."
  [{:keys [chain payload votes]} public-keys
   & [{:keys [quorum-size] :or {quorum-size byzantine-quorum-size}}]]
  (go
    (let [n (count public-keys)
          needed (quorum-size n)
          valid (loop [pairs (seq votes) acc #{}]
                  (if-not pairs
                    acc
                    (let [[voter att] (first pairs)
                          pk (get public-keys voter)
                          ok? (and pk (some? att)
                                   (let [v (<! (sign/verify
                                                pk (vote-bytes chain voter payload) att))]
                                     ;; superv puts a malformed key or signature
                                     ;; ON the channel. An exception object is
                                     ;; truthy, so `true?` and not truthiness --
                                     ;; see `urd.consensus.auth/try-verify`,
                                     ;; where taking the obvious route made
                                     ;; every malformed signature verify.
                                     (true? v)))]
                      (recur (next pairs) (cond-> acc ok? (conj voter))))))]
      {:valid? (>= (count valid) needed)
       :voters valid
       :quorum needed
       :of n})))
