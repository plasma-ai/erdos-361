module

public import Erdos361.Exact.EighthPlateauData
import Mathlib.Tactic.Linarith

/-! # Reversed windows on the plateau above three eighths -/

@[expose] public section

namespace Erdos361.Reciprocal

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

/-- After pairing the windows in reverse order, charge the part
above their common top by its width. -/
theorem eighth_plateau_reverse (D : EighthPlateauData U S P a s) {Y t : ℝ}
    (hc : WindowPairCap P Y) (hY : 0 ≤ Y) (k : ℕ) (ht : t ≤ s)
    (hb : t + (t - k * Y) + Y / 2 ≤ 1 / 2) :
    1 / 12 - (s - t) - k * Y / 4 ≤ P (t - k * Y) := by
  have hw := reverseWindows D.hP.toIsProfile hY hc t k (by linarith [D.hu]) (by linarith)
  rw [sum_windowMass_range] at hw
  linarith [D.hm, Shared.profile_sub_le D.hP.toIsProfile ht]

/-- At the fixed cutoff monotonicity suffices to retain the lower bound. -/
theorem eighth_plateau_fixed (D : EighthPlateauData U S P a s) {t : ℝ}
    (hc : WindowPairCap P a) (k : ℕ) (ht : t ≤ 23 / 60)
    (hb : t + (t - k * a) + a / 2 ≤ 1 / 2) :
    1 / 12 - (23 / 60 - t) - k * a / 4 ≤ P (t - k * a) := by
  have hw := reverseWindows D.hP.toIsProfile D.ha.le hc t k (by linarith [D.ha]) (by linarith)
  rw [sum_windowMass_range] at hw
  linarith [D.hm, Shared.profile_monotone D.hP.toIsProfile D.hu.le,
    Shared.profile_sub_le D.hP.toIsProfile ht]

end Erdos361.Reciprocal
