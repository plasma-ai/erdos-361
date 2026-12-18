module

public import Erdos361.Exact.EighthJoinData
import Erdos361.Exact.EighthJoinFourPower
import Erdos361.Exact.EighthJoinFourShell
import all Erdos361.Exact.SevenEndHighEquality
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Reflected periods near one eleventh at 23/60 -/

@[expose] public section

namespace Erdos361.Reciprocal

open Shared

/-- Place a proposed period between two minimum periods.
Reflect the uncovered shell through the target minus three minima. -/
theorem eighth_join_four_inner {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (D : EighthJoinData U S P a)
    (hl : 10 / 119 ≤ a) (hu : a < 1 / 11) (hc : LongThirdCap U S P) :
    P (4 / 5 - 8 * a) ≤ P (1 / 9) := by
  rcases le_or_gt (4 / 5 - 8 * a) (1 / 9) with h | h
  · exact profile_monotone D.hP.toIsProfile h
  by_contra! hp
  obtain ⟨y, Y, hY, hY', hy⟩ := open_period D.hP (by norm_num) h.le hp
  have hya : a ≤ Y := by linarith only [hu, hY]
  have hx := leastPositive_actualPeriod D.hP (by linarith)
  let T := (1 + 4 * a + Y) / 4
  have h₁ := hc hx T (T - a - Y)
    (by unfold T; linarith) (by unfold T; linarith) (by unfold T; linarith)
  have h₂ := hc hy (T - a) (T - a)
    (by unfold T; linarith) (by unfold T; linarith) (by unfold T; linarith)
  unfold windowMass at h₁ h₂
  rw [profileZeroBelowScale U S P a D.hP.toIsProfile D.hP.scale
    (T - a - Y - a) (by unfold T; linarith)] at h₁
  have hr := reflectedShell_minimum D.hP (by linarith) 3 (by unfold T; linarith : 0 ≤ T)
    (show T ≤ 23 / 60 by unfold T; linarith)
  unfold T at hr h₁ h₂
  push_cast at hr
  rcases le_max_iff.mp hr with hr | hr <;> linarith only [D.hm, hl, hY', h₁, h₂, hr]

/-- The two gaps overlap. The remaining mass through one tenth
forces a period just above one eleventh, where reflection excludes
both the equal and the staggered strings of three windows. -/
theorem eighth_join_four_sliver {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (D : EighthJoinData U S P a)
    (hl : 113 / 1250 ≤ a) (hu : a < 1 / 11) (hc : LongThirdCap U S P)
    (hq : 1 / 12 - 13 * a / 15 ≤ P (23 / 60 - 3 * a)) : False := by
  have hmono := profile_monotone D.hP.toIsProfile
  obtain ⟨h₁, h₂⟩ := eighth_join_four_gaps D (by linarith) hu hc
  have hq' : P (23 / 60 - 3 * a) ≤ P (1 / 10) :=
    (hmono (by linarith : 23 / 60 - 3 * a ≤ 1 / 6 - a / 2)).trans
      (h₂.trans ((hmono (by linarith : 1 / 5 - a ≤ 1 / 9)).trans h₁))
  have h₀ := profileZeroBelowScale U S P a D.hP.toIsProfile D.hP.scale a le_rfl
  have hp := profile_sub_le D.hP.toIsProfile (by linarith : a ≤ 1 / 10)
  let R := 17 / 60 - 2 * a - P (1 / 10)
  have hR₀ : 1 / 11 ≤ R := by unfold R; linarith
  have hR₁ : R ≤ 1 / 10 := by unfold R; linarith
  have hR' : P (1 / 11) < P R := by
    have h := profile_sub_le D.hP.toIsProfile hR₁
    unfold R at h ⊢
    linarith [profile_sub_le D.hP.toIsProfile hu.le]
  obtain ⟨y, Y, hY, hY', hy⟩ := open_period D.hP (by norm_num) hR₀ hR'
  have hx := leastPositive_actualPeriod D.hP (by linarith)
  unfold R at hY'
  rcases le_or_gt Y (91 / 1000) with h | h
  · have hs := eighth_join_four_shell D (by linarith) (hc hy) (hc hy)
      (by linarith) le_rfl (by linarith) hy 3 0
    have hb := (hmono (by linarith : 23 / 60 - 2 * Y - Y ≤ 23 / 60 - 3 * a)).trans hq'
    norm_num at hs
    rcases hs with hs | hs <;> linarith
  · have hs := eighth_join_four_shell D (by linarith) (hc hy) (hc hx)
      le_rfl (by linarith) (by linarith) hy 0 3
    have hb := (hmono (by linarith : 23 / 60 - 2 * Y - a ≤ 23 / 60 - 3 * a)).trans hq'
    norm_num at hs
    rcases hs with hs | hs <;> linarith

end Erdos361.Reciprocal
