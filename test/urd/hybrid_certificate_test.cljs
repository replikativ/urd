(ns urd.hybrid-certificate-test
  (:require ["node:fs" :as fs]
            ["@noble/post-quantum/ml-dsa.js" :refer [ml_dsa65]]
            [clojure.core.async :refer [<! go]]
            [clojure.test :refer [async deftest is]]
            [org.replikativ.geheimnis.composite-sign :as composite]
            [urd.consensus.attest :as attest]
            [urd.crypto :as crypto]))

(defn- decode-keys [entries]
  (update-vals entries crypto/hex->bytes))

(defn- fixture []
  (let [{:keys [chain height block votes validators]}
        (js->clj (js/JSON.parse (fs/readFileSync "doc/interop/certificate.json" "utf8"))
                 :keywordize-keys true)]
    [(attest/certificate {:chain chain :payload [height block] :votes (decode-keys votes)})
     (decode-keys validators)]))

(deftest python-certificate-verifies-in-node
  (async done
         (go
           (let [[certificate keys] (fixture)]
             (is (true? (:valid? (<! (attest/verify-certificate certificate keys)))))
             (doseq [offset [0 3309]]
               (let [corrupt (.slice (get-in certificate [:votes :v1]))]
                 (aset corrupt offset (bit-xor 1 (aget corrupt offset)))
                 (is (false? (:valid? (<! (attest/verify-certificate
                                           (assoc-in certificate [:votes :v1] corrupt) keys)))))))
             (done)))))

(deftest node-generates-and-signs
  (async done
         (go
           (let [{:keys [public private]} (<! (composite/generate-keypair))
                 message (crypto/hex->bytes "1234")
                 signature (<! (composite/sign private message))]
             (is (true? (<! (composite/verify public message signature)))))
           (done))))

(deftest browser-provider-interoperates
  (async done
         (go
           (let [message (crypto/hex->bytes "abcd")
                 [public signature]
                 (try
                   (composite/set-ml-dsa-implementation! ml_dsa65)
                   (let [[certificate keys] (fixture)
                         {:keys [public private]} (<! (composite/generate-keypair))]
                     (is (true? (:valid? (<! (attest/verify-certificate certificate keys)))))
                     [public (<! (composite/sign private message))])
                   (finally (composite/set-ml-dsa-implementation! nil)))]
             (is (true? (<! (composite/verify public message signature)))))
           (done))))
