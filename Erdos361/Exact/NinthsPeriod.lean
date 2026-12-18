module

public import Erdos361.Exact.NinthsData
import Erdos361.UpperBound.Rows.T3.Shell
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith

/-! # Periods just above the first positive mass -/

@[expose] public section

namespace Erdos361.Reciprocal

open Shared

/-- At a trimmed minimum, positive mass in each right neighborhood
supplies an actual period strictly inside that neighborhood. -/
theorem ninths_period {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (D : NinthsData U S P a)
    (hp : ∀ t : ℝ, a < t → 0 < P t) {t : ℝ} (ht : a < t) :
    ∃ (y : ℕ → ℕ) (b : ℝ), a < b ∧ b < t ∧ IsActualPeriod U S y b := by
  let v := (a + t) / 2
  have hv : a < v := by unfold v; linarith
  have hv' : v < t := by unfold v; linarith
  have hm := hp v hv
  have hz := profileZeroBelowScale U S P a D.hP.toIsProfile D.hP.scale a le_rfl
  let r := a + P v / 2
  have hr : a < r := by unfold r; linarith
  have hrv : r ≤ v := by
    unfold r
    linarith [profile_sub_le D.hP.toIsProfile hv.le]
  have hlt : P r < P v := by
    have h := profile_sub_le D.hP.toIsProfile hr.le
    unfold r at *
    linarith
  obtain ⟨y, b, hl, hu, hy, hb⟩ := T3.exists_member_of_lt D.hP (D.ha.trans hr.le) hrv hlt
  exact ⟨y, b, hr.trans_le hl, hu.trans_lt hv', hy, hb, D.ha.trans_lt (hr.trans_le hl)⟩

end Erdos361.Reciprocal
