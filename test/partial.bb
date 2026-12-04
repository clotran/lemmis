#!/usr/bin/env bb
;; test/partial.bb : a module with a tier-B procedure. Without --partial it is refused; with it the tier-A
;; procedures are emitted as Fortran, the tier-B one is only named in a comment, and the result builds
;; with gfortran alone (no clotran).
(require '[babashka.process :as p] '[babashka.fs :as fs] '[clojure.string :as str])
(def root (str (fs/parent (fs/parent (fs/absolutize *file*)))))
(def clotran (or (System/getenv "CLOTRAN") "/Users/james/clotran/clotran/clotran"))
(defn ct [& args] (apply p/shell {:out :string :err :string :continue true :dir root
                                  :extra-env {"CLOTRAN_PATH" (or (System/getenv "LEMMIS_SRC") (str root "/src"))}} clotran "-m" "lemmis.fortran" args))
(def f "test/partial/mixed.lms")
(def out (str (fs/create-temp-dir) "/mixed.f90"))
(def fails
  (cond-> []
    (zero? (:exit (ct f))) (conj "no --partial: should refuse")
    (not (zero? (:exit (ct "--partial" f out)))) (conj "--partial failed")
    (not (and (fs/exists? out) (re-find #"function twice" (slurp out)) (re-find #"function useit" (slurp out))
              (not (re-find #"function names" (slurp out))) (re-find #"not translated.*names" (slurp out)))) (conj "wrong procedures emitted")
    (not (zero? (:exit (p/shell {:continue true :out :string :err :string} "gfortran" "-std=f2018" "-Wall" "-c" out "-o" (str out ".o"))))) (conj "gfortran build failed")))
(doseq [m fails] (println "FAIL" m))
(println (if (empty? fails) "partial: ok" "partial: failed"))
(System/exit (if (empty? fails) 0 1))
