module

public import Erdos361.Exact.FourthProfileTrimShortDefs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The gap sums at seven thirtieths

All gaps have a fixed sign on each region except for two in the
unit-step case. Bound those two positive parts by their separate maxima.
-/

@[expose] public section

namespace Erdos361.Reciprocal

set_option maxHeartbeats 1000000 in
/-- With unit step the only varying signs are the gaps before
the threefold and sevenfold blocks. -/
theorem fourth_short_gap_one {a p v : ℝ} (ha : 3 ≤ a) (hp : (4 - a) / 3 ≤ p)
    (hl : p ≤ v) (_hu : v ≤ 2 * p) (hv : v ≤ 7 - 2 * a)
    (_h8 : 8 * a + 6 * v + 2 * p ≤ 30) (h9 : 30 ≤ 9 * a + 2 * v - 2 * p) :
    p + fourthShortGap a p v 1 (7 - a) fourthShortOne < 1 := by
  have h₀ : max 0 ((30 - 2 * (a + v) + 2 * (v - p)) / 6 - (7 - a)) =
      (30 - 2 * (a + v) + 2 * (v - p)) / 6 - (7 - a) := max_eq_right (by linarith only [ha, hp, hl, hv, h9])
  have h₁ : max 0 ((30 - 3 * (a + v) + 2 * (v - p)) / 5 - (30 - 2 * a - 2 * (v - p)) / 6) ≤ 1 / 255 :=
    max_le (by norm_num) (by linarith only [ha, hp, hl, hv, h9])
  have h₂ : max 0 ((30 - 4 * (a + v) + 2 * (v - p)) / 4 - (30 - 3 * a - 2 * (v - p)) / 5) = 0 :=
    max_eq_left (by linarith only [ha, hp, hl, hv, h9])
  have h₃ : max 0 ((30 - 5 * (a + v) + 2 * (v - p)) / 3 - (30 - 4 * a - 2 * (v - p)) / 4) = 0 :=
    max_eq_left (by linarith only [ha, hp, hl, hv, h9])
  have h₄ : max 0 ((30 - 6 * (a + v) + 2 * (v - p)) / 2 - (30 - 5 * a - 2 * (v - p)) / 3) = 0 :=
    max_eq_left (by linarith only [ha, hp, hl, hv, h9])
  have h₅ : max 0 ((30 - 7 * (a + v) + 2 * (v - p)) / 1 - (30 - 6 * a - 2 * (v - p)) / 2) ≤ 1 / 9 :=
    max_le (by norm_num) (by linarith only [ha, hp, hl, hv, h9])
  have h₆ : max 0 ((30 - 5 * (a + v) + 2 * (v - p)) / 2 - (30 - 7 * a - 2 * (v - p)) / 1) = 0 :=
    max_eq_left (by linarith only [ha, hp, hl, hv, h9])
  have h₇ : max 0 ((30 - 3 * (a + v) + 2 * (v - p)) / 3 - (30 - 5 * a - 2 * (v - p)) / 2) = 0 :=
    max_eq_left (by linarith only [ha, hp, hl, hv, h9])
  have h₈ : max 0 (7 - (30 - 3 * a - 2 * (v - p)) / 3) =
      7 - (30 - 3 * a - 2 * (v - p)) / 3 := max_eq_right (by linarith only [ha, hp, hl, hv, h9])
  simp only [fourthShortOne, fourthShortGap, Nat.cast_ofNat, Nat.cast_one, one_mul]
  linarith

set_option maxHeartbeats 1000000 in
/-- With step two only the final gap in the even residue can be positive. -/
theorem fourth_short_gap_two {a p v : ℝ} (ha : 3 ≤ a) (hp : (4 - a) / 3 ≤ p)
    (hl : 2 * p ≤ v) (hu : v ≤ 4 * p) (hv : v ≤ 7 - 2 * a)
    (h8 : 8 * a + 6 * v + 4 * p ≤ 30) :
    p + (fourthShortGap a p v 2 (7 - a) fourthShortEven +
      fourthShortGap a p v 2 (7 - a) fourthShortOdd) / 2 < 1 := by
  have h₀ : max 0 ((30 - 2 * (a + v) + 2 * (v - 2 * p)) / 6 - (7 - a)) = 0 :=
    max_eq_left (by linarith only [ha, hp, hl, hu, hv, h8])
  have h₁ : max 0 ((30 - 4 * (a + v) + 2 * (v - 2 * p)) / 4 - (30 - 2 * a - 2 * (v - 2 * p)) / 6) = 0 :=
    max_eq_left (by linarith only [ha, hp, hl, hu, hv, h8])
  have h₂ : max 0 ((30 - 8 * (a + v) + 2 * (v - 2 * p)) / 1 - (30 - 4 * a - 2 * (v - 2 * p)) / 4) = 0 :=
    max_eq_left (by linarith only [ha, hp, hl, hu, hv, h8])
  have h₃ : max 0 ((30 - 6 * (a + v) + 2 * (v - 2 * p)) / 2 - (30 - 8 * a - 2 * (v - 2 * p)) / 1) = 0 :=
    max_eq_left (by linarith only [ha, hp, hl, hu, hv, h8])
  have h₄ : max 0 ((30 - 4 * (a + v) + 2 * (v - 2 * p)) / 3 - (30 - 6 * a - 2 * (v - 2 * p)) / 2) = 0 :=
    max_eq_left (by linarith only [ha, hp, hl, hu, hv, h8])
  have h₅ : max 0 ((30 - 2 * (a + v) + 2 * (v - 2 * p)) / 4 - (30 - 4 * a - 2 * (v - 2 * p)) / 3) = 0 :=
    max_eq_left (by linarith only [ha, hp, hl, hu, hv, h8])
  have h₆ : max 0 (7 - (30 - 2 * a - 2 * (v - 2 * p)) / 4) ≤ 9 / 8 :=
    max_le (by norm_num) (by linarith only [ha, hp, hl, hu, hv, h8])
  have h₇ : max 0 ((30 - 3 * (a + v) + 2 * (v - 2 * p)) / 5 - (30 - 2 * a - 2 * (v - 2 * p)) / 6) = 0 :=
    max_eq_left (by linarith only [ha, hp, hl, hu, hv, h8])
  have h₈ : max 0 ((30 - 4 * (a + v) + 2 * (v - 2 * p)) / 4 - (30 - 3 * a - 2 * (v - 2 * p)) / 5) = 0 :=
    max_eq_left (by linarith only [ha, hp, hl, hu, hv, h8])
  have h₉ : max 0 ((30 - 5 * (a + v) + 2 * (v - 2 * p)) / 3 - (30 - 4 * a - 2 * (v - 2 * p)) / 4) = 0 :=
    max_eq_left (by linarith only [ha, hp, hl, hu, hv, h8])
  have h₁₀ : max 0 ((30 - 6 * (a + v) + 2 * (v - 2 * p)) / 2 - (30 - 5 * a - 2 * (v - 2 * p)) / 3) = 0 :=
    max_eq_left (by linarith only [ha, hp, hl, hu, hv, h8])
  have h₁₁ : max 0 ((30 - 7 * (a + v) + 2 * (v - 2 * p)) / 1 - (30 - 6 * a - 2 * (v - 2 * p)) / 2) = 0 :=
    max_eq_left (by linarith only [ha, hp, hl, hu, hv, h8])
  have h₁₂ : max 0 (7 - (30 - 7 * a - 2 * (v - 2 * p)) / 1) = 0 :=
    max_eq_left (by linarith only [ha, hp, hl, hu, hv, h8])
  simp only [fourthShortEven, fourthShortOdd, fourthShortGap, Nat.cast_ofNat, Nat.cast_one]
  linarith

end Erdos361.Reciprocal
