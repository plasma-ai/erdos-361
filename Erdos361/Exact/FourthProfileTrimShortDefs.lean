module

public import Mathlib.Basic.Real.Basic

/-!
# Reflected intervals of the shorter prefix at seven thirtieths

Work in units of one thirtieth. A pair (h,j) reflects the block of
h sums against j copies of an arbitrary member of one residue class.
-/

@[expose] public section

namespace Erdos361.Reciprocal

/-- Sum the positive gaps from the current endpoint to seven. -/
noncomputable def fourthShortGap (a p v d : ℝ) : ℝ → List (ℕ × ℕ) → ℝ
  | t, [] => max 0 (7 - t)
  | t, (h, j) :: xs =>
    max 0 ((30 - h * (a + v) + 2 * (v - d * p)) / j - t) +
      fourthShortGap a p v d ((30 - h * a - 2 * (v - d * p)) / j) xs

def fourthShortOne : List (ℕ × ℕ) :=
  [(2, 6), (3, 5), (4, 4), (5, 3), (6, 2), (7, 1), (5, 2), (3, 3)]

def fourthShortEven : List (ℕ × ℕ) :=
  [(2, 6), (4, 4), (8, 1), (6, 2), (4, 3), (2, 4)]

def fourthShortOdd : List (ℕ × ℕ) :=
  [(2, 6), (3, 5), (4, 4), (5, 3), (6, 2), (7, 1)]

end Erdos361.Reciprocal
