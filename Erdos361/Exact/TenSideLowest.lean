module

public import Erdos361.Exact.TenSideLowestData
import Erdos361.Exact.TenSideLowestMesh
import Erdos361.Exact.TenSideLowestSmall
import Erdos361.Exact.TenSideLowestWindow
import Erdos361.Exact.TenSideSmallStepDoubled
import Erdos361.UpperBound.Rows.Row3.Mesh
import Mathlib.Tactic.Linarith

/-! # Excluding small minima at the end of the order-ten plateau -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open TenSideLowest

/-- Reverse pairing handles all scales up to `11/500`. On the remaining interval,
the doubled pairs and the tripled pairs give strict bounds on the lower mesh. -/
theorem ten_side_lowest {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 60060 ∣ n ∧ 0 < leastPositive (S n))
    (ha : 0 ≤ a) (hb : a ≤ 1 / 25) (hm : P (67 / 220) = 3 / 55) : False := by
  rcases le_total a (11 / 500) with h | h
  · exact small_of_gate tripled_gate hP hS ha h hm
  have ha' : 0 < a := by linarith
  refine lower_mesh hP hS h hb hm ?_ (tripled_window hP hS ha' (by linarith) hm)
  intro p u v hp hu hv _ _ hbud
  have hp₀ : 0 < p := by omega
  have hp₁ : (1 : ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
  have hpa : 11 / 500 ≤ p * a := h.trans (le_mul_of_one_le_left ha hp₁)
  exact Row3.step_doubled_pair_of_le hP h (Row3.mesh_period hP ha' hp₀) hpa
    (hS.mono fun _ hn => hn.1) hm.ge hu hv hbud

end Erdos361.Reciprocal
