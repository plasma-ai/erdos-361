module

public import Erdos361.Exact.EighthRampData
import Erdos361.Exact.EighthRampDonor
import Erdos361.Exact.EighthRampLargeBounds
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The large-scale alternative on the order-eleven ramp above three eighths -/

@[expose] public section

namespace Erdos361.Reciprocal

open Shared

/-- Under strict excess at the anchor, the large-scale comparisons
force an unsaturated triple whose donor violates the Lev bounds. -/
theorem eighth_ramp_large {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (D : EighthRampData U S P a s)
    (hT : 1 / 12 < P (23 / 60)) (hlo : 1 / 10 < a) (hhi : a < 29 / 215) : False := by
  obtain ⟨ha₁, ha₂⟩ := eighth_ramp_large_bounds D hT hlo hhi
  have hunsat := eighth_ramp_unsaturated D hT ha₁ ha₂.le
  have hpair := (eighth_ramp_middle_pairs D hT ha₁ ha₂.le).1
  have hp : (4 * s - 3 / 5) / 11 - 5 * a / 8 ≤ P (s - 2 * a) := by
    unfold windowMass at hpair hunsat
    rw [show s - a - a = s - 2 * a by ring] at hpair hunsat
    linarith only [D.hm, hpair, hunsat]
  have hzero := profileZeroBelowScale U S P a D.hP.toIsProfile D.hP.scale a le_rfl
  have hwidth := profile_sub_le D.hP.toIsProfile (show a ≤ s - 2 * a by linarith)
  exact eighth_ramp_donor D hT ha₁ ha₂.le (by linarith only [hzero, hwidth, hp]) hunsat hp

end Erdos361.Reciprocal
