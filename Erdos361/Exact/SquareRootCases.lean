module

public import Erdos361.Exact.SquareRootBound
public import Erdos361.Exact.OuterCorrection
import Erdos361.Exact.ComplementCorrection
import Erdos361.Exact.ReciprocalCorrection
import Erdos361.UpperBound.LargeCutoff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The two-term estimate in the outer ranges and at reciprocal cutoffs -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- One error bound works outside the exceptional progression. -/
theorem square_root_outer {c : ℝ} (hc : 0 < c) (hu : c < 1) :
    SquareRootBound c (fun n => ¬ outerModulus c ∣ n) :=
  square_root_of_linear hc (outer_approx hc hu)

/-- At a reciprocal cutoff the deficit 1 - k c is zero. -/
theorem square_root_reciprocal (k : ℕ) (hk : 0 < k) :
    SquareRootBound (1 / (k : ℝ)) (fun _ => True) := by
  apply square_root_of_linear (by positivity)
  simpa only [true_implies] using reciprocal_approx k hk

/-- Reflected cutoffs have no square-root contribution. -/
theorem square_root_complement (k : ℕ) (hk : 3 ≤ k) :
    SquareRootBound (1 - 1 / (k : ℝ)) (fun _ => True) := by
  have hk' : (1 : ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  have hc : 1 / (k : ℝ) < 1 := by
    rwa [div_lt_iff₀ (by linarith : (0 : ℝ) < k), one_mul]
  apply square_root_of_linear (sub_pos.mpr hc)
  simpa only [true_implies] using complement_approx k hk

/-- Above one the pairing count differs from its linear term by at most two. -/
theorem square_root_large {c : ℝ} (hc : 1 ≤ c) : SquareRootBound c (fun _ => True) := by
  refine ⟨2, ?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  intro _
  have hs : ¬ c < 1 / 2 := by linarith
  rw [squareRootCorrection, ite_eq_right (fun h => hs h.1), add_zero,
    leadingCoefficient_eq_leadingCandidate (by linarith : 0 < c), mul_comm]
  exact largeCutoffCandidate_bound hc hn

end Erdos361.Reciprocal
