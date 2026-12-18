module

public import Erdos361.UpperBound.Rows.Row0.SmallConductors
public import Erdos361.UpperBound.General.ChargedFibers
import Mathlib.Tactic.Linarith

/-! # Small orders at rank one -/

@[expose] public section

open Filter Topology

namespace Erdos361.Row0

/-- At orders eight and nine a rank-one surplus puts the zero tail below the small conductor. -/
theorem half_zero_of_small_order {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a Y t : ℝ} {x T : ℕ → ℕ} {e h : ℕ}
    (hP : StandingProfile U S P a) (hdiv : ∀ᶠ n : ℕ in U, 60060 ∣ n)
    (hexcess : 1 / 30 < P (7 / 30)) (hy : IsActualPeriod U S x Y)
    (hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 t))
    (hdvd : ∀ᶠ n in U, e ∣ x n) (he : e = 8 ∨ e = 9)
    (hr : e < h) (ht : 0 ≤ t) (hbudget : h * t ≤ 1 + Y) :
    ∀ᶠ n in U, 2 * (windowFiber (S n) (x n) e (T n) 0).card ≤ x n / e := by
  have h9 : (9 : ℝ) ≤ h := by exact_mod_cast (show 9 ≤ h by omega)
  have hδ : 2 * t - Y < 1 / 4 := by
    linarith [hy.pos, mul_le_mul_of_nonneg_right h9 ht]
  apply eventually_zeroFiber_le_half_of_noTail hP.le_atTop (by omega) hy hT hdvd le_rfl
  intro htail
  apply hexcess.not_ge
  refine rayCeiling_le (δ := 1 / 4) (d := e) (θ := fun _ => 0) hP hdiv
    (by rcases he with rfl | rfl <;> decide) ?_ (by simp) ?_
  · rcases he with rfl | rfl <;>
      norm_num [Certificates.Row0Planes.rayCeiling, Certificates.NQ.val, Certificates.NQ.den]
  filter_upwards [htail _ (sub_pos.mpr hδ)] with n hn
  intro z hz hle
  apply hn z ((ZMod.natCast_eq_zero_iff z e).mpr hz)
  simpa only [add_sub_cancel, add_zero] using hle

end Erdos361.Row0
