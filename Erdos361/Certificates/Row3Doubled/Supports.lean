module

public import Erdos361.Certificates.Row3Doubled.Checker

/-! # Generated data for the doubled pair of ranges B and C of row 3: Supports -/

@[expose] public section

namespace Erdos361.Certificates.Row3Doubled

/-- The repairs `(T, E, r, s)` at order `9` and target `3`. -/
def repairs9_3 : List (List ℕ × List ℕ × ℕ × ℕ) := [
  ([0, 1, 4, 5], [1, 4, 5], 1, 0),
  ([0, 1, 4, 5], [1, 4, 5, 6], 1, 0),
  ([0, 1, 5, 8], [1, 5, 6, 8], 1, 0),
  ([0, 1, 7, 8], [1, 7, 8], 1, 0),
  ([0, 1, 7, 8], [1, 6, 7, 8], 1, 0),
  ([0, 2, 4, 5], [2, 4, 5, 6], 4, 0),
  ([0, 2, 4, 7], [2, 4, 7], 4, 0),
  ([0, 2, 4, 7], [2, 4, 6, 7], 4, 0),
  ([0, 2, 7, 8], [2, 6, 7, 8], 7, 0)]

set_option maxRecDepth 64000 in
theorem target9_3 : targetOK 9 3 repairs9_3 = true := by decide +kernel

/-- The repairs `(T, E, r, s)` at order `9` and target `6`. -/
def repairs9_6 : List (List ℕ × List ℕ × ℕ × ℕ) := [
  ([0, 1, 2, 7], [1, 2, 3, 7], 2, 0),
  ([0, 1, 2, 8], [1, 2, 8], 2, 0),
  ([0, 1, 2, 8], [1, 2, 3, 8], 2, 0),
  ([0, 1, 4, 8], [1, 3, 4, 8], 8, 0),
  ([0, 2, 5, 7], [2, 5, 7], 2, 0),
  ([0, 2, 5, 7], [2, 3, 5, 7], 2, 0),
  ([0, 4, 5, 7], [3, 4, 5, 7], 5, 0),
  ([0, 4, 5, 8], [4, 5, 8], 5, 0),
  ([0, 4, 5, 8], [3, 4, 5, 8], 5, 0)]

set_option maxRecDepth 64000 in
theorem target9_6 : targetOK 9 6 repairs9_6 = true := by decide +kernel

/-- The repairs `(T, E, r, s)` at order `17` and target `1`. -/
def repairs17_1 : List (List ℕ × List ℕ × ℕ × ℕ) := [
  ([0, 3, 4, 7, 8, 12, 13, 16], [4, 8, 9, 12, 13], 9, 13),
  ([0, 3, 4, 7, 8, 12, 13, 16], [4, 8, 9, 12, 13, 16], 9, 13),
  ([0, 6, 7, 8, 13, 14, 15, 16], [7, 8, 9, 15, 16], 7, 15),
  ([0, 10, 11, 12, 13, 14, 15, 16], [12, 13, 14, 15, 16], 12, 13),
  ([0, 10, 11, 12, 13, 14, 15, 16], [11, 12, 13, 14, 15, 16], 11, 13)]

set_option maxRecDepth 64000 in
theorem target17_1 : targetOK 17 1 repairs17_1 = true := by decide +kernel

end Erdos361.Certificates.Row3Doubled
