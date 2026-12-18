module

public import Erdos361.Exact.EighthPlateauData
import all Erdos361.Exact.SevenEndHighEquality
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Four windows with two different periods near one fifteenth -/

@[expose] public section

namespace Erdos361.Reciprocal

open Shared

/-- For a member of scale Y above one twelfth use consecutive windows
of lengths Y, a, a, Y. The two outer windows have the tighter budget.
The prefix below these windows must fit both in the first twelfth and
in the sites above the minimum. -/
theorem eighth_fifteen_flat {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (D : EighthPlateauData U S P a s)
    (hl : 69 / 1000 ≤ a) (hu : a < 13 / 180) (hc : LongThirdCap U S P)
    (hp : P (1 / 12) ≤ 13 / 120 - 3 * a / 2) :
    P (1 / 4 - 9 * a / 4) ≤ P (1 / 12) := by
  by_contra! h
  obtain ⟨y, Y, hY, hY', hy⟩ := open_period D.hP (by norm_num) (by linarith) h
  let t := min s ((1 + 4 * a + 3 * Y) / 4)
  have ht : t ≤ s := min_le_left _ _
  have ht' : t ≤ (1 + 4 * a + 3 * Y) / 4 := min_le_right _ _
  have ht₀ : 3 / 8 ≤ t := le_min D.hl (by linarith)
  have houter := hc hy t (t - Y - a - a) (by linarith) (by linarith) (by linarith)
  have hinner := hc (leastPositive_actualPeriod D.hP D.ha) (t - Y) (t - Y - a)
    (by linarith) (by linarith) (by linarith)
  let A := t - Y - a - a - Y
  have hq : 1 / 12 - (s - t) - (a + Y) / 2 ≤ P A := by
    unfold windowMass at houter hinner
    unfold A
    linarith [D.hm, profile_sub_le D.hP.toIsProfile ht]
  have hs := D.hu
  have hcap := (profile_monotone D.hP.toIsProfile
    (show A ≤ 1 / 12 by unfold A; linarith)).trans hp
  have he : t = s := by
    rcases min_choice s ((1 + 4 * a + 3 * Y) / 4) with he | he
    · exact he
    change t = _ at he
    linarith
  have hA : a < A := by
    by_contra! hle
    rw [profileZeroBelowScale U S P a D.hP.toIsProfile D.hP.scale A hle] at hq
    linarith
  have hw := profile_sub_le D.hP.toIsProfile hA.le
  rw [profileZeroBelowScale U S P a D.hP.toIsProfile D.hP.scale a le_rfl] at hw
  unfold A at *
  linarith

end Erdos361.Reciprocal
