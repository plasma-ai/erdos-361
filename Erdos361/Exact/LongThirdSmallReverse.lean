module

public import Erdos361.Exact.LongThirdData
public import Erdos361.UpperBound.Anchors.A10.P8Power
import Erdos361.UpperBound.Anchors.A10.Fourfold
import Mathlib.Tactic.Linarith

/-! # Reversed windows and ninefold projection at three eighths -/

@[expose] public section

namespace Erdos361.Reciprocal

/-- Count the windows in reverse order, then charge the sites above
their common top to bound the mass left in the bottom prefix. -/
theorem long_third_reverse {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (D : LongThirdData U S P a s) {Y t : ℝ}
    (hc : WindowPairCap P Y) (hY : 0 ≤ Y) (k : ℕ) (ht : t ≤ 3 / 8)
    (hb : t + (t - k * Y) + Y / 2 ≤ 1 / 2) :
    1 / 12 - (3 / 8 - t) - k * Y / 4 ≤ P (t - k * Y) := by
  have hw := reverseWindows D.hP.toIsProfile hY hc t k (by linarith) (by linarith)
  rw [sum_windowMass_range] at hw
  linarith [D.hb, Shared.profile_sub_le D.hP.toIsProfile ht]

/-- At order at least seven, nine copies of the occupied labels
can miss the target only if at most two elevenths are occupied. -/
theorem long_third_nine : A10.PowerRankCap 9 (2 / 11) := by
  intro n e _ C h60 he hno _ _ hcard _
  have h7 := A10.seven_le_of_not_dvd_sixty he fun h => hno (h.trans h60)
  have h : 11 * C.card ≤ 2 * e := by omega
  have hr : (11 : ℝ) * C.card ≤ 2 * e := by exact_mod_cast h
  rw [div_le_iff₀ (Nat.cast_pos.mpr he)]
  linarith

end Erdos361.Reciprocal
