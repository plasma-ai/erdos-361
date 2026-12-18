module

public import Erdos361.Exact.EighthRampData
import Erdos361.Exact.EighthRampDonorLev
import Erdos361.Exact.EighthRampStep
import Erdos361.Exact.EighthRampWedge

/-! # The unsaturated short donor on the ramp above three eighths -/

@[expose] public section

namespace Erdos361.Reciprocal

/-- The unit wedge and the step-three reflection exclude every
unsaturated donor when the anchor bound is exceeded. -/
theorem eighth_ramp_donor {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (D : EighthRampData U S P a s) (hT : 1 / 12 < P (23 / 60))
    (ha₁ : 4 / 3 * ((4 * s - 3 / 5) / 11) ≤ a) (ha₂ : a ≤ s / 3)
    (hapack : 19 * a ≤ 8 * (s - (4 * s - 3 / 5) / 11))
    (hunsat : 2 * windowMass P a s + windowMass P a (s - a) ≤ a)
    (hp : (4 * s - 3 / 5) / 11 - 5 * a / 8 ≤ P (s - 2 * a)) : False := by
  rcases le_or_gt (1 - 2 * s + 2 * ((4 * s - 3 / 5) / 11)) (13 * a / 4) with h | h
  · exact eighth_ramp_wedge D hT h hapack
  obtain ⟨ρ, w, hρ, hl, hh, hw, hfill⟩ := eighth_ramp_donor_lev D hT ha₁ ha₂ hapack hp h
  exact eighth_ramp_step D hρ ha₁ hunsat rfl hp hl hh hw hfill

end Erdos361.Reciprocal
