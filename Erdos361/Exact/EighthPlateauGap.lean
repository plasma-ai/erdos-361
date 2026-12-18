module

public import Erdos361.Exact.EighthPlateauData
public import Erdos361.Exact.LongThirdGap
import Mathlib.Tactic.Linarith

/-! # Residue masses at and above three eighths -/

@[expose] public section

namespace Erdos361.Reciprocal

/-- Reflection in an omitted site of twice the chosen label gives
a half-density bound for every fixed modulus. -/
theorem eighth_plateau_gap {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (D : EighthPlateauData U S P a s) {e : ℕ} [NeZero e]
    {μ lam : ZMod e → ℝ} (hL : LabelProfile U S s e μ lam) (r : ZMod e) :
    μ r ≤ s / 2 := by
  obtain ⟨B, hB, hmass⟩ := D.hgap
  exact long_third_gap_of_eq D.hP (by linarith [D.hl]) hB (hmass.trans D.hm.symm) hL r

end Erdos361.Reciprocal
