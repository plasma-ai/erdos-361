module

public import Erdos361.Certificates.T4Exclusion.Checker

/-! # Literal exclusion at order 24, rank 7 (generated)

The levels of sets `V` whose fourfold sumset misses the target `12`, the insertion checks
between them, and the final checks on the choices of `U`. -/

@[expose] public section

namespace Erdos361.Certificates.T4Exclusion

/-- The sets of size 1 whose fourfold sumset misses `12`. -/
def level24_1 : List (List ℕ) :=
  [[0]]

/-- The sets of size 2 whose fourfold sumset misses `12`. -/
def level24_2 : List (List ℕ) :=
  [[0, 1], [0, 2], [0, 5], [0, 7], [0, 8], [0, 10], [0, 11], [0, 13], [0, 14], [0, 16], [0, 17], [0, 19], [0, 22], [0, 23]]

/-- The sets of size 3 whose fourfold sumset misses `12`. -/
def level24_3 : List (List ℕ) :=
  [[0, 1, 2], [0, 1, 7], [0, 1, 8], [0, 1, 13], [0, 1, 14], [0, 1, 16], [0, 1, 19], [0, 1, 22], [0, 1, 23], [0, 2, 7], [0, 2, 11], [0, 2, 13], [0, 2, 14], [0, 2, 19], [0, 2, 22], [0, 2, 23], [0, 5, 8], [0, 5, 10], [0, 5, 11], [0, 5, 14], [0, 5, 16], [0, 5, 17], [0, 5, 19], [0, 5, 22], [0, 5, 23], [0, 7, 8], [0, 7, 10], [0, 7, 13], [0, 7, 14], [0, 7, 16], [0, 7, 17], [0, 7, 19], [0, 8, 11], [0, 8, 13], [0, 8, 16], [0, 8, 17], [0, 8, 19], [0, 8, 23], [0, 10, 11], [0, 10, 14], [0, 10, 17], [0, 10, 19], [0, 10, 22], [0, 10, 23], [0, 11, 13], [0, 11, 16], [0, 11, 17], [0, 11, 22], [0, 11, 23], [0, 13, 14], [0, 13, 16], [0, 13, 19], [0, 13, 22], [0, 14, 17], [0, 14, 19], [0, 16, 17], [0, 16, 19], [0, 16, 23], [0, 17, 22], [0, 17, 23], [0, 22, 23]]

/-- The sets of size 4 whose fourfold sumset misses `12`. -/
def level24_4 : List (List ℕ) :=
  [[0, 1, 2, 13], [0, 1, 2, 14], [0, 1, 2, 19], [0, 1, 2, 22], [0, 1, 2, 23], [0, 1, 7, 8], [0, 1, 7, 13], [0, 1, 7, 16], [0, 1, 7, 19], [0, 1, 8, 13], [0, 1, 8, 16], [0, 1, 8, 23], [0, 1, 13, 14], [0, 1, 13, 16], [0, 1, 13, 19], [0, 1, 14, 19], [0, 1, 16, 23], [0, 1, 22, 23], [0, 2, 7, 13], [0, 2, 7, 14], [0, 2, 7, 19], [0, 2, 11, 13], [0, 2, 11, 22], [0, 2, 13, 14], [0, 2, 13, 22], [0, 2, 14, 19], [0, 2, 22, 23], [0, 5, 8, 11], [0, 5, 8, 16], [0, 5, 8, 17], [0, 5, 8, 19], [0, 5, 10, 14], [0, 5, 10, 17], [0, 5, 10, 19], [0, 5, 10, 22], [0, 5, 10, 23], [0, 5, 11, 16], [0, 5, 11, 17], [0, 5, 11, 23], [0, 5, 14, 19], [0, 5, 16, 17], [0, 5, 16, 19], [0, 5, 17, 22], [0, 5, 17, 23], [0, 5, 22, 23], [0, 7, 8, 16], [0, 7, 8, 17], [0, 7, 8, 19], [0, 7, 10, 14], [0, 7, 10, 17], [0, 7, 13, 14], [0, 7, 13, 19], [0, 7, 14, 17], [0, 7, 14, 19], [0, 7, 16, 17], [0, 7, 16, 19], [0, 8, 11, 13], [0, 8, 11, 16], [0, 8, 11, 23], [0, 8, 13, 16], [0, 8, 13, 19], [0, 8, 16, 17], [0, 8, 16, 19], [0, 8, 16, 23], [0, 8, 17, 23], [0, 10, 11, 17], [0, 10, 11, 22], [0, 10, 11, 23], [0, 10, 14, 17], [0, 10, 14, 19], [0, 10, 17, 22], [0, 10, 22, 23], [0, 11, 13, 16], [0, 11, 13, 22], [0, 11, 16, 23], [0, 11, 17, 22], [0, 11, 17, 23], [0, 11, 22, 23], [0, 13, 16, 19], [0, 16, 17, 23]]

/-- The sets of size 5 whose fourfold sumset misses `12`. -/
def level24_5 : List (List ℕ) :=
  [[0, 1, 2, 13, 14], [0, 1, 2, 22, 23], [0, 1, 7, 8, 16], [0, 1, 7, 13, 19], [0, 1, 8, 13, 16], [0, 1, 8, 16, 23], [0, 2, 7, 14, 19], [0, 2, 11, 13, 22], [0, 5, 8, 11, 16], [0, 5, 8, 16, 17], [0, 5, 8, 16, 19], [0, 5, 10, 14, 19], [0, 5, 10, 17, 22], [0, 5, 11, 17, 23], [0, 7, 8, 16, 17], [0, 7, 8, 16, 19], [0, 7, 10, 14, 17], [0, 8, 11, 13, 16], [0, 8, 11, 16, 23], [0, 8, 13, 16, 19], [0, 8, 16, 17, 23], [0, 10, 11, 22, 23]]

/-- The sets of size 6 whose fourfold sumset misses `12`. -/
def level24_6 : List (List ℕ) :=
  []

theorem step24_1 : stepOK 24 12 level24_1 level24_2 = true := by
  decide +kernel

theorem step24_2 : stepOK 24 12 level24_2 level24_3 = true := by
  decide +kernel

theorem step24_3 : stepOK 24 12 level24_3 level24_4 = true := by
  decide +kernel

theorem step24_4 : stepOK 24 12 level24_4 level24_5 = true := by
  decide +kernel

theorem step24_5 : stepOK 24 12 level24_5 level24_6 = true := by
  decide +kernel

theorem final24_4 :
    level24_4.all (fun l => extendOK 24 12 l [0] 2) = true := by
  decide +kernel

theorem final24_5 :
    level24_5.all (fun l => extendOK 24 12 l [0] 1) = true := by
  decide +kernel

theorem final24_6 :
    level24_6.all (fun l => extendOK 24 12 l [0] 0) = true := by
  decide +kernel

end Erdos361.Certificates.T4Exclusion
