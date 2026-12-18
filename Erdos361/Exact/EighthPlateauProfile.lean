module

public import Erdos361.Exact.EighthPlateauData
import Erdos361.Exact.EighthPlateauLarge
import Erdos361.Exact.EighthPlateauMid
import Erdos361.Exact.EighthPlateauMixed
import Erdos361.Exact.EighthPlateauPair
import Erdos361.Exact.EighthPlateauSmall
import Erdos361.Exact.EighthPlateauSparse
import Mathlib.Tactic.Linarith

/-! # Classifying equality at and above three eighths -/

@[expose] public section

namespace Erdos361.Reciprocal

/-- A competitive profile fills the interval above one quarter
or the first band of order eight, according to the minimum scale. -/
theorem eighth_plateau_profile {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (D : EighthPlateauData U S P a s) : EighthPlateauShape P := by
  have hc : LongThirdCap U S P := eighth_plateau_pair D
  rcases lt_or_ge (1 / 8) a with hh | hh
  · exact Or.inl (eighth_plateau_large D (hc (leastPositive_actualPeriod D.hP D.ha)) hh)
  have ht (ha : 1 / 12 ≤ a) := eighth_plateau_mixed D ha hh
  rcases lt_or_ge a (1 / 10) with ha | ha
  · exact (eighth_plateau_small D ha hc (eighth_plateau_sparse D) ht).elim
  · exact Or.inr (eighth_plateau_mid D ha hh hc (ht (by linarith)))

end Erdos361.Reciprocal
