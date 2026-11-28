/-
  Gadget A (K_{3,3} plus t~y2,y3); terminals (0,6).
  Kernel-checked (`decide +kernel`), no `native_decide`.
  60 matchings, 11 edges, terminals (0, 6).
-/
import CymanDzidoDisproof.ListCheck

namespace CymanDzido

def edgesA : List (Fin 7 × Fin 7) :=
  [(0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5), (4, 6), (5, 6)]

def pathsA : List (List (Fin 7)) := [
  [0, 3, 1, 4, 2, 5, 6],
  [0, 3, 1, 5, 2, 4, 6],
  [0, 3, 1, 4, 2, 5, 6],
  [0, 3, 2, 4, 1, 5, 6],
  [0, 3, 2, 4, 1, 5, 6],
  [0, 3, 2, 5, 1, 4, 6],
  [0, 3, 2, 5, 1, 4, 6],
  [0, 3, 1, 4, 2, 5, 6],
  [0, 3, 1, 5, 2, 4, 6],
  [0, 3, 1, 4, 2, 5, 6],
  [0, 3, 1, 4, 2, 5, 6],
  [0, 3, 1, 4, 2, 5, 6],
  [0, 4, 1, 3, 2, 5, 6],
  [0, 3, 1, 4, 2, 5, 6],
  [0, 3, 1, 4, 2, 5, 6],
  [0, 3, 1, 5, 2, 4, 6],
  [0, 3, 1, 5, 2, 4, 6],
  [0, 4, 2, 3, 1, 5, 6],
  [0, 3, 1, 5, 2, 4, 6],
  [0, 3, 1, 5, 2, 4, 6],
  [0, 3, 2, 4, 1, 5, 6],
  [0, 3, 2, 5, 1, 4, 6],
  [0, 3, 2, 4, 1, 5, 6],
  [0, 3, 2, 4, 1, 5, 6],
  [0, 3, 2, 4, 1, 5, 6],
  [0, 3, 2, 5, 1, 4, 6],
  [0, 3, 2, 5, 1, 4, 6],
  [0, 3, 1, 4, 2, 5, 6],
  [0, 3, 1, 4, 2, 5, 6],
  [0, 3, 2, 5, 1, 4, 6],
  [0, 3, 1, 4, 2, 5, 6],
  [0, 3, 1, 4, 2, 5, 6],
  [0, 3, 1, 5, 2, 4, 6],
  [0, 3, 1, 5, 2, 4, 6],
  [0, 3, 2, 4, 1, 5, 6],
  [0, 3, 2, 4, 1, 5, 6],
  [0, 3, 2, 5, 1, 4, 6],
  [0, 3, 1, 4, 2, 5, 6],
  [0, 3, 1, 5, 2, 4, 6],
  [0, 3, 2, 4, 1, 5, 6],
  [0, 3, 1, 4, 2, 5, 6],
  [0, 3, 1, 5, 2, 4, 6],
  [0, 3, 1, 4, 2, 5, 6],
  [0, 3, 1, 4, 2, 5, 6],
  [0, 3, 2, 4, 1, 5, 6],
  [0, 3, 2, 5, 1, 4, 6],
  [0, 3, 2, 4, 1, 5, 6],
  [0, 4, 1, 3, 2, 5, 6],
  [0, 5, 1, 3, 2, 4, 6],
  [0, 4, 1, 3, 2, 5, 6],
  [0, 4, 2, 3, 1, 5, 6],
  [0, 4, 2, 3, 1, 5, 6],
  [0, 4, 1, 3, 2, 5, 6],
  [0, 5, 2, 3, 1, 4, 6],
  [0, 4, 1, 3, 2, 5, 6],
  [0, 4, 1, 3, 2, 5, 6],
  [0, 4, 1, 3, 2, 5, 6],
  [0, 4, 2, 3, 1, 5, 6],
  [0, 5, 1, 3, 2, 4, 6],
  [0, 4, 2, 3, 1, 5, 6]]

theorem gadgetA_check :
    checkZip edgesA 0 6 (matchingsOf edgesA) pathsA = true := by
  decide +kernel

theorem gadgetA_isRobust : IsRobust (ofList edgesA) 0 (Fin.last 6) :=
  isRobust_ofList edgesA 0 (Fin.last 6) pathsA
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    gadgetA_check

theorem gadgetA_ncard : (ofList edgesA).edgeSet.ncard ≤ 11 :=
  (ncard_ofList_le edgesA).trans (by decide +kernel)

end CymanDzido
