module

public import Erdos361.Exact.SquareRootBound
import Erdos361.Exact.FourCorrection
import all Erdos361.Exact.MiddleCorrection
import Erdos361.Exact.OrderFiveAll
import Erdos361.Exact.SquareRootCases
import Erdos361.Exact.ThirdJoinAll
import Erdos361.Exact.ThirdPlateauProfile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The square-root correction on both sides of one third and two thirds -/

@[expose] public section

namespace Erdos361.Reciprocal

/-- Below one third the outer modulus is twelve for both cutoffs. -/
theorem square_root_third_outer {s : ℝ} (hl : 1 / 4 < s) (hu : s < 1 / 3) :
    SquareRootBound s (fun n => ¬ 60 ∣ n) ∧ SquareRootBound (1 - s) (fun n => ¬ 60 ∣ n) := by
  have hs : 0 < s := by linarith
  have hceil : ⌈1 / s⌉₊ = 4 := by
    rw [Nat.ceil_eq_iff (by decide), lt_div_iff₀ hs, div_le_iff₀ hs]
    norm_num
    constructor <;> linarith
  have hmin : s ≤ 1 - s := by linarith
  have hmod : outerModulus s = 12 := by
    rw [outerModulus, min_eq_left hmin, hceil]
    decide
  have hmod' : outerModulus (1 - s) = 12 := by
    rw [outerModulus, sub_sub_cancel, min_eq_right hmin, hceil]
    decide
  have hlo := square_root_outer hs (by linarith)
  have hhi := square_root_outer (show 0 < 1 - s by linarith) (by linarith)
  rw [hmod] at hlo
  rw [hmod'] at hhi
  exact middle_merge_both (square_root_order_five hs (by linarith)) ⟨hlo, hhi⟩
    (by intro n hn; omega)

/-- Above one third the quarter bound covers multiples of thirty
outside the multiples of sixty. -/
theorem square_root_third_complete {s : ℝ} (hl : 19 / 60 ≤ s) (hu : s < 13 / 36) :
    SquareRootBound s (fun _ => True) ∧ SquareRootBound (1 - s) (fun _ => True) := by
  rcases eq_or_ne s (1 / 3) with rfl | h
  · simpa only [Nat.cast_ofNat] using And.intro
      (square_root_reciprocal 3 (by decide)) (square_root_complement 3 (by decide))
  rcases lt_or_gt_of_ne h with h | h
  · exact middle_merge_both (square_root_third_outer (by linarith) h)
      (square_root_third_interval hl h.le) (by intro n _; omega)
  refine middle_merge_both (square_root_order_five (by linarith) (by linarith))
    (Q := fun n => 30 ∣ n) ?_ (by intro n _; omega)
  exact middle_merge_both (square_root_four h (by linarith))
    (square_root_third_plateau_counts h hu) (by intro n hn; omega)

end Erdos361.Reciprocal
