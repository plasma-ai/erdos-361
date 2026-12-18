module

public import Erdos361.HomMean
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.GroupTheory.OrderOfElement

/-!
# Sampling a cyclic phase on its orbit

An integer frequency on a cyclic group runs uniformly through the circle grid
of order equal to the additive order of that frequency.
-/

public section

namespace Erdos361

open scoped BigOperators

/-- A cyclic phase factors through a surjection onto its standard circle grid. -/
theorem exists_grid_phase_quotient {n q : ℕ} [NeZero n] [NeZero q] (r : ZMod n)
    (hq : addOrderOf r = q) : ∃ φ : ZMod n →+ ZMod q, Function.Surjective φ ∧
      ∀ x, ZMod.toAddCircle (r * x) = ZMod.toAddCircle (φ x) := by
  have hord : addOrderOf (ZMod.toAddCircle r) = q :=
    (addOrderOf_injective ZMod.toAddCircle (ZMod.toAddCircle_injective n) r).trans hq
  obtain ⟨m, _, hcop, hm⟩ := (AddCircle.addOrderOf_eq_pos_iff (NeZero.pos q)).mp hord
  have hgen : ZMod.toAddCircle (m : ZMod q) = ZMod.toAddCircle r := by
    simpa [ZMod.toAddCircle_natCast] using hm
  have hqn : q ∣ n := by
    rw [← hq]
    apply addOrderOf_dvd_of_nsmul_eq_zero
    simp [nsmul_eq_mul]
  let reduce := ZMod.castHom hqn (ZMod q)
  let φ := (AddMonoidHom.mulLeft (m : ZMod q)).comp reduce.toAddMonoidHom
  refine ⟨φ, ?_, ?_⟩
  · obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime m q).mpr hcop
    intro y
    obtain ⟨x, hx⟩ := ZMod.castHom_surjective hqn (↑u⁻¹ * y)
    refine ⟨x, ?_⟩
    change (m : ZMod q) * reduce x = y
    rw [← hu, show reduce x = ↑u⁻¹ * y from hx, ← mul_assoc]
    simp
  · intro x
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective x
    change ZMod.toAddCircle (r * (k : ZMod n)) = ZMod.toAddCircle ((m : ZMod q) * reduce k)
    rw [map_intCast, mul_comm r, mul_comm (m : ZMod q), ← zsmul_eq_mul, ← zsmul_eq_mul,
      map_zsmul, map_zsmul, hgen]

/-- Averaging any real statistic of a phase is exactly uniform averaging
on its native grid, even if the phase frequency is not a unit modulo `n`. -/
theorem mean_phase_eq_mean_grid {n q : ℕ} [NeZero n] [NeZero q] (r : ZMod n)
    (hq : addOrderOf r = q) (w : UnitAddCircle → ℝ) :
    (𝔼 x : ZMod n, w (ZMod.toAddCircle (r * x))) = 𝔼 y : ZMod q, w (ZMod.toAddCircle y) := by
  obtain ⟨φ, hsurj, hφ⟩ := exists_grid_phase_quotient r hq
  simp_rw [hφ]
  exact expect_comp_surjective_addHom φ hsurj (fun y => w (ZMod.toAddCircle y))

/-- A normalized error bound on the grid of the phase order holds with the
same error after pulling back to the original cyclic group. -/
theorem phase_error_le_of_grid_error {n q : ℕ} [NeZero n] [NeZero q] (r : ZMod n)
    (hq : addOrderOf r = q) (f g : UnitAddCircle → ℂ) {ε : ℝ}
    (herr : (𝔼 y : ZMod q, ‖f (ZMod.toAddCircle y) - g (ZMod.toAddCircle y)‖) ≤ ε) :
    (𝔼 x : ZMod n, ‖f (ZMod.toAddCircle (r * x)) - g (ZMod.toAddCircle (r * x))‖) ≤ ε := by
  simpa only [mean_phase_eq_mean_grid r hq (fun y => ‖f y - g y‖)] using herr

end Erdos361
