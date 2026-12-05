#!/usr/bin/env bb
;; test/concurrent.bb : --concurrent turns a DO into DO CONCURRENT only when each iteration writes its own elements
;; and reads no other iteration's writes (fortran-cases/conc.lms: 3 loops qualify, a(i-1) and an empty range
;; one, i after the loop is kept); the two-path oracle then runs the corpus and the fuzzer with LEMMIS_CONCURRENT=1.
(require '[babashka.process :as p] '[babashka.fs :as fs] '[clojure.string :as str])
(def root (str (fs/parent (fs/parent (fs/absolutize *file*)))))
(def clotran (or (System/getenv "CLOTRAN") "/Users/james/clotran/clotran/clotran"))
(def src (or (System/getenv "LEMMIS_SRC") (str root "/src")))
(def out (:out (p/shell {:out :string :err :string :continue true :dir root :extra-env {"CLOTRAN_PATH" src}}
                        clotran "-m" "lemmis.fortran" "--concurrent" "test/fortran-cases/conc.lms")))
(def n (count (re-seq #"do concurrent" out)))
(def fails (cond-> []
  (not= 4 n) (conj (str "expected 4 do concurrent loops, got " n))
  (not (re-find #"a\(i\) = a\(i - 1\)" out)) (conj "the dependent loop is missing")
  (re-find #"do concurrent \(i = 2" out) (conj "a loop reading a(i-1) became concurrent")))
(def r (p/shell {:continue true :out :string :err :string :extra-env {"LEMMIS_CONCURRENT" "1" "LEMMIS_SRC" src}}
                "bb" (str root "/test/two_path.bb") (str root "/test/fortran-cases") (str root "/test/cases") "--fuzz" "1" "25"))
(def fails2 (cond-> fails (pos? (:exit r)) (conj (str "two_path with do concurrent:\n" (:out r)))))
(doseq [m fails2] (println "FAIL" m))
(println (if (empty? fails2) "concurrent: ok" "concurrent: failed"))
(System/exit (if (empty? fails2) 0 1))
