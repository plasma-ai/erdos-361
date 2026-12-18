module

public import Erdos361.Exact.LongThirdData
import Erdos361.Exact.LongThirdMidPower
import Erdos361.Exact.LongThirdSmallReverse
import Erdos361.UpperBound.Rows.T3.Shell
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Excluding minima from one twelfth to one ninth on the extended plateau -/

@[expose] public section

namespace Erdos361.Reciprocal

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

/-- Three reversed windows at an arbitrary period put every period
below one ninth at or below `(7/24 - a) * 4/9`. A positive mass
between those scales would give a period strictly between them. -/
private theorem long_third_mid_gap (D : LongThirdData U S P a s)
    (hu : a < 1 / 9) (hc : LongThirdCap U S P) :
    a ≤ 7 / 78 ∧ P (1 / 9) ≤ (7 / 24 - a) * 4 / 9 - a := by
  set L := (7 / 24 - a) * 4 / 9 with hL
  have hz := profileZeroBelowScale U S P a D.hP.toIsProfile D.hP.scale
  have hperiod {y : ℕ → ℕ} {Y : ℝ} (hy : IsActualPeriod U S y Y)
      (hlo : a ≤ Y) (hhi : Y < 1 / 9) : Y ≤ L := by
    by_contra! h
    let t := min (3 / 8) ((1 + 5 * Y) / 4)
    have htop : t ≤ (1 + 5 * Y) / 4 := min_le_right _ _
    have hq := long_third_reverse D (hc hy) hy.pos.le 3
      (show t ≤ 3 / 8 from min_le_left _ _) (by push_cast; linarith)
    push_cast at hq
    have hpos : 0 < P (t - 3 * Y) := by
      unfold t at hq ⊢
      rw [min_def] at hq ⊢
      split_ifs at hq ⊢ <;> linarith
    have hw : a ≤ t - 3 * Y := le_of_not_ge fun hle => hpos.ne' (hz _ hle)
    linarith [profile_sub_le D.hP.toIsProfile hw, hz a le_rfl]
  have ha := hperiod (leastPositive_actualPeriod D.hP D.ha) le_rfl hu
  refine ⟨by linarith, ?_⟩
  by_contra! h
  let δ := (P (1 / 9) - (L - a)) / 3
  have hδ : 0 < δ := by unfold δ; linarith
  have he : δ * 3 = P (1 / 9) - (L - a) := by unfold δ; ring
  have hb := profile_sub_le D.hP.toIsProfile hu.le
  have h₀ := hz a le_rfl
  have h₁ := profile_sub_le D.hP.toIsProfile (show a ≤ L + δ by linarith)
  have h₂ := profile_sub_le D.hP.toIsProfile (show 1 / 9 - δ ≤ 1 / 9 by linarith)
  obtain ⟨y, Y, hY, hY', hy, hlim⟩ := T3.exists_member_of_lt D.hP
    (by linarith : 0 ≤ L + δ) (by linarith : L + δ ≤ 1 / 9 - δ) (by linarith)
  exact (hperiod (y := y) (Y := Y) ⟨hy, hlim, by linarith⟩
    (by linarith) (by linarith)).not_gt (by linarith)

/-- Eight or nine copies suffice until the gap estimate takes over. -/
private theorem long_third_mid_short (D : LongThirdData U S P a s)
    (hl : 1 / 12 ≤ a) (hu : a ≤ 173 / 2000) :
    17 * a / 20 + P (s - 3 * a) < 1 / 12 := by
  have hs := D.hu
  have ht : 0 ≤ s - 3 * a := by linarith [D.hl]
  have hzero := profileZeroBelowScale U S P a D.hP.toIsProfile D.hP.scale
    (s - 3 * a - a) (by linarith)
  have h : ∃ k : ℕ, (k = 8 ∨ k = 9) ∧ k * (s - 3 * a) ≤ 1 + a ∧
      17 * a / 20 + a / k < 1 / 12 := by
    rcases le_total a (17 / 200) with h | h
    · exact ⟨8, by decide, by push_cast; linarith, by push_cast; linarith⟩
    · exact ⟨9, by decide, by push_cast; linarith, by push_cast; linarith⟩
  obtain ⟨k, hk, hb, hmargin⟩ := h
  by_contra! h
  have hw : a / k < windowMass P a (s - 3 * a) := by rw [windowMass, hzero]; linarith
  have hp := long_third_mid_power D (Or.inr hk) ht hb hw _ ht le_rfl
  rw [max_def] at hp
  split at hp <;> linarith

/-- The top three windows and a reversed pair force excess in the
fivefold projection. The resulting quarter bound on two nested
prefixes is incompatible with the plateau mass. -/
theorem long_third_mid (D : LongThirdData U S P a s) (hl : 1 / 12 ≤ a) (hu : a < 1 / 9)
    (hc : LongThirdCap U S P) (ht : 2 * windowMass P a s + windowMass P a (s - a) ≤ a) :
    False := by
  obtain ⟨ha, hgap⟩ := long_third_mid_gap D hu hc
  have hs := D.hu
  have h₃ : 0 ≤ s - 3 * a := by linarith [D.hl]
  have h₂ : 0 ≤ s - 2 * a := by linarith
  have hpair := hc (leastPositive_actualPeriod D.hP D.ha) (s - a) (s - 2 * a)
    (by linarith) h₂ (by linarith)
  have hmass : 2 * (1 / 12) ≤ 3 * a / 2 + P (s - 2 * a) + P (s - 3 * a) := by
    simp only [windowMass, show s - a - a = s - 2 * a by ring,
      show s - 2 * a - a = s - 3 * a by ring] at ht hpair
    linarith only [ht, hpair, D.hm]
  have hshort : 17 * a / 20 + P (s - 3 * a) < 1 / 12 := by
    rcases le_total a (173 / 2000) with h | h
    · exact long_third_mid_short D hl h
    rcases le_total (s - 3 * a) (1 / 9) with h' | h'
    · linarith [profile_monotone D.hP.toIsProfile h']
    · linarith [profile_sub_le D.hP.toIsProfile h']
  have hz : a / 5 < windowMass P a (s - 2 * a) := by
    rw [windowMass, show s - 2 * a - a = s - 3 * a by ring]
    linarith only [hmass, hshort]
  have hpower := long_third_mid_power (h := 5) D (Or.inl rfl) h₂
    (by push_cast; linarith) (by push_cast; exact hz)
  have hp := hpower _ h₂ le_rfl
  have hq := hpower _ h₃ (by linarith)
  rw [max_eq_right (by linarith)] at hp
  rw [max_def] at hq
  split at hq <;> linarith

end Erdos361.Reciprocal
