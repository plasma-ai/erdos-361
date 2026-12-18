module

public import Erdos361.Certificates.Row26Doubled.Special

/-! # Row 26 doubled gate: special orders (generated) -/

@[expose] public section

namespace Erdos361.Certificates.Row26Doubled

/-- The loss words `(e, b, T, E, word)` closing leaves above the width budget. -/
def specialWords : List (ℕ × ℕ × List ℕ × List ℕ × List ℕ) := [
  (9, 3, [0, 1, 4, 5], [1, 4, 5, 6], [5, 6]),
  (9, 3, [0, 1, 5, 8], [1, 5, 6, 8], [5, 6]),
  (9, 3, [0, 1, 7, 8], [1, 6, 7, 8], [6, 8]),
  (9, 3, [0, 2, 4, 5], [2, 4, 5, 6], [2, 5]),
  (9, 3, [0, 2, 4, 7], [2, 4, 6, 7], [2, 6]),
  (9, 3, [0, 2, 7, 8], [2, 6, 7, 8], [2, 8]),
  (9, 6, [0, 1, 2, 7], [1, 2, 3, 7], [1, 3]),
  (9, 6, [0, 1, 2, 8], [1, 2, 3, 8], [1, 3]),
  (9, 6, [0, 1, 4, 8], [1, 3, 4, 8], [1, 4]),
  (9, 6, [0, 2, 5, 7], [2, 3, 5, 7], [3, 7]),
  (9, 6, [0, 4, 5, 7], [3, 4, 5, 7], [3, 7]),
  (9, 6, [0, 4, 5, 8], [3, 4, 5, 8], [3, 4]),
  (13, 1, [0, 3, 6, 9, 10, 12], [3, 6, 7, 10], [7, 10]),
  (13, 1, [0, 3, 6, 9, 10, 12], [3, 6, 7, 9, 10], [6, 9]),
  (13, 1, [0, 8, 9, 10, 11, 12], [8, 9, 10, 11, 12], [8, 11]),
  (17, 1, [0, 3, 4, 7, 8, 12, 13, 16], [4, 8, 9, 12, 13], [9, 13]),
  (17, 1, [0, 3, 4, 7, 8, 12, 13, 16], [4, 8, 9, 12, 13, 16], [4, 8, 16]),
  (17, 1, [0, 10, 11, 12, 13, 14, 15, 16], [12, 13, 14, 15, 16], [12, 13]),
  (17, 1, [0, 10, 11, 12, 13, 14, 15, 16], [11, 12, 13, 14, 15, 16], [11, 15, 16])]

/-- The reflected supports `(e, b, T, E)`, closed by their own arguments. -/
def specialReflected : List (ℕ × ℕ × List ℕ × List ℕ) := [
  (9, 3, [0, 1, 4, 5], [1, 4, 5]),
  (9, 3, [0, 1, 7, 8], [1, 7, 8]),
  (9, 3, [0, 2, 4, 7], [2, 4, 7]),
  (9, 6, [0, 1, 2, 8], [1, 2, 8]),
  (9, 6, [0, 2, 5, 7], [2, 5, 7]),
  (9, 6, [0, 4, 5, 8], [4, 5, 8]),
  (13, 1, [0, 4, 5, 6, 11, 12], [5, 6, 7, 12]),
  (13, 1, [0, 8, 9, 10, 11, 12], [10, 11, 12]),
  (13, 1, [0, 8, 9, 10, 11, 12], [9, 10, 11, 12])]

/-- The census at order 9, target 3. -/
theorem special_ok_9_3 :
    checkSpecialWith 9 3 (specialLeaf specialWords specialReflected 9 3) = true := by
  decide +kernel

/-- The census at order 9, target 6. -/
theorem special_ok_9_6 :
    checkSpecialWith 9 6 (specialLeaf specialWords specialReflected 9 6) = true := by
  decide +kernel

/-- The census at order 13, target 1. -/
theorem special_ok_13_1 :
    checkSpecialWith 13 1 (specialLeaf specialWords specialReflected 13 1) = true := by
  decide +kernel

/-- The census at order 17, target 1. -/
theorem special_ok_17_1 :
    checkSpecialWith 17 1 (specialLeaf specialWords specialReflected 17 1) = true := by
  decide +kernel

end Erdos361.Certificates.Row26Doubled
