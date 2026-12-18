module

public import Erdos361.Exact.TenSideMidData
import Erdos361.Exact.TenSideMidLeftChecks
import Erdos361.Exact.TenSideMidMixed
import Erdos361.Exact.TenSideMidSeven
import Erdos361.Exact.TenSideMidSevenFourth
import all Erdos361.UpperBound.Rows.Row26.LeftShells
import Erdos361.UpperBound.Rows.T5b.PureSix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Short and mixed shells from 133/440 to 7/23 -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Shared Certificates Certificates.LevBranches

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {s a : ℝ}

private theorem ten_side_mid_left_short (D : TenSideMidRamp U S P a s)
    (hr : s ≤ 7 / 23) (ha : 1 / 25 ≤ a) (ha' : a ≤ 421 / 10000) : False := by
  have hl := D.hl
  have hP := D.hP
  have hd := D.hS.mono fun _ h => h.1
  have hex := D.hm
  have ha₀ : 0 ≤ a := by linarith
  have hcap : WindowPairCapUpTo P a s := fun u v hu _ hv _ => D.hp u v hu hv
  have h4 := ten_side_mid_seven_intermediate (t := s - 4 * a) D hr ha ha'
    (by linarith) (by linarith) (by linarith)
  have hscore := Row26.five_window_le hP hcap (by linarith) (by linarith) ha₀ (by linarith) h4
  have h := T5b.levScoreStrict (s := s)
    ten_side_mid_fiveWindow_checks.1 ten_side_mid_fiveWindow_checks.2
    (by norm_num [fiveWindow, NQ.val_ofFrac]) rfl hP hd
    (by norm_num [fiveWindow, NQ.val_ofFrac]; linarith)
    (by norm_num [fiveWindow, NQ.val_ofFrac]; linarith)
    (by norm_num [fiveWindow, NQ.val_ofFrac]; linarith)
    (by norm_num [fiveWindow, NQ.val_ofFrac]; linarith)
    (by simp [fiveWindow])
    (by norm_num [fiveWindow, Box.top, NQ.val_ofFrac, SQ.val_negate, SQ.val_ofNQ]; linarith)
    (fun _ => by
      norm_num [fiveWindow, Box.top, NQ.val_ofFrac, SQ.val_negate, SQ.val_ofNQ]
      linarith)
  have htop : LevBranches.fiveWindow.top s a = s - 5 * a := by
    norm_num [fiveWindow, Box.top, NQ.val_ofFrac, SQ.val_negate, SQ.val_ofNQ]
    ring
  rw [htop] at h
  norm_num [LevBranches.fiveWindow, NQ.val_ofFrac, SQ.val_negate, SQ.val_ofNQ] at h
  linarith

private theorem ten_side_mid_left_trim (D : TenSideMidRamp U S P a s)
    (hr : s ≤ 7 / 23) (ha : 421 / 10000 ≤ a) (ha' : a ≤ 1 / 23) : False := by
  have hl := D.hl
  have hP := D.hP
  have hd := D.hS.mono fun _ h => h.1
  have hex := D.hm
  have ha₀ : 0 ≤ a := by linarith
  have hcap : WindowPairCapUpTo P a s := fun u v hu _ hv _ => D.hp u v hu hv
  have h64 := ten_side_mid_mixed (t := s - 3 * a) (u := s - 4 * a) D hr (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith)
  have h7 := ten_side_mid_seven_fourth (t := s - 4 * a) D hr (by linarith)
    (by linarith) (by linarith) (by linarith)
  set δ := max 0 (s - 1 / 4 - 5 * a / 4)
  have hδ : 0 ≤ δ := le_max_left _ _
  have htrim : s - 1 / 4 - 5 * a / 4 ≤ δ := le_max_right _ _
  have hthree := reverseWindowsUpTo hP.toIsProfile ha₀ (by linarith) hcap (s - δ) 3
    (by linarith) (by linarith) (by norm_num; linarith)
  rw [sum_windowMass_range] at hthree
  norm_num at hthree
  have htop := profile_sub_le hP.toIsProfile (show s - δ ≤ s by linarith)
  have hrem := profile_monotone hP.toIsProfile (show s - δ - 3 * a ≤ s - 3 * a by linarith)
  unfold windowMass at h64 h7
  rw [show s - 3 * a - a = s - 4 * a by ring, show s - 4 * a - a = s - 5 * a by ring] at h64
  rw [show s - 4 * a - a = s - 5 * a by ring] at h7
  have hscore : P s ≤ 167 / 150 * a + δ + P (s - 5 * a) := by linarith
  rcases le_total (s - 1 / 4 - 5 * a / 4) 0 with hδ' | hδ'
  · rw [show δ = 0 from max_eq_left hδ'] at hscore
    have h := T5b.levScoreStrict (s := s)
      ten_side_mid_mixedShell_checks.1 ten_side_mid_mixedShell_checks.2
      (by norm_num [mixedShell, NQ.val_ofFrac]) rfl hP hd
      (by norm_num [mixedShell, NQ.val_ofFrac]; linarith)
      (by norm_num [mixedShell, NQ.val_ofFrac]; linarith)
      (by norm_num [mixedShell, NQ.val_ofFrac]; linarith)
      (by norm_num [mixedShell, NQ.val_ofFrac]; linarith)
      (by
        intro r hr b p
        simp only [mixedShell, List.mem_singleton] at hr
        subst r
        rw [row_holds]
        norm_num [SQ.val_negate, SQ.val_ofNQ, NQ.val_ofFrac, val_nat]
        linarith)
      (by norm_num [mixedShell, Box.top, NQ.val_ofFrac, SQ.val_negate, SQ.val_ofNQ]; linarith)
      (by simp [mixedShell])
    have hcut : LevBranches.mixedShell.top s a = s - 5 * a := by
      norm_num [mixedShell, Box.top, NQ.val_ofFrac, SQ.val_negate, SQ.val_ofNQ]
      ring
    rw [hcut] at h
    norm_num [LevBranches.mixedShell, NQ.val_ofFrac, SQ.val_negate, SQ.val_ofNQ] at h
    linarith
  · rw [show δ = s - 1 / 4 - 5 * a / 4 from max_eq_right hδ'] at hscore
    have h := T5b.levScoreStrict (s := s)
      ten_side_mid_mixedTrim_checks.1 ten_side_mid_mixedTrim_checks.2
      (by norm_num [mixedTrim, NQ.val_ofFrac]) rfl hP hd
      (by norm_num [mixedTrim, NQ.val_ofFrac]; linarith)
      (by norm_num [mixedTrim, NQ.val_ofFrac]; linarith)
      (by norm_num [mixedTrim, NQ.val_ofFrac]; linarith)
      (by norm_num [mixedTrim, NQ.val_ofFrac]; linarith)
      (by
        intro r hr b p
        simp only [mixedTrim, List.mem_singleton] at hr
        subst r
        rw [row_holds]
        norm_num [SQ.val_ofNQ, SQ.val_negate, NQ.val_ofFrac, val_nat]
        linarith)
      (by norm_num [mixedTrim, Box.top, NQ.val_ofFrac, SQ.val_negate, SQ.val_ofNQ]; linarith)
      (by simp [mixedTrim])
    have hcut : LevBranches.mixedTrim.top s a = s - 5 * a := by
      norm_num [mixedTrim, Box.top, NQ.val_ofFrac, SQ.val_negate, SQ.val_ofNQ]
      ring
    rw [hcut] at h
    norm_num [LevBranches.mixedTrim, NQ.val_ofFrac, SQ.val_negate, SQ.val_ofNQ] at h
    linarith

private theorem ten_side_mid_left_shell (D : TenSideMidRamp U S P a s)
    (hr : s ≤ 7 / 23) (ha : 1 / 23 ≤ a) (ha' : a ≤ 91 / 1650) : False := by
  have hl := D.hl
  have hP := D.hP
  have hd := D.hS.mono fun _ h => h.1
  have hex := D.hm
  have h420 : ∀ᶠ n : ℕ in U, 420 ∣ n ∧ 0 < leastPositive (S n) := D.hS.mono fun _ h =>
    ⟨(by decide : 420 ∣ 4620).trans h.1, h.2⟩
  have ha₀ : 0 ≤ a := by linarith
  have hcap : WindowPairCapUpTo P a s := fun u v hu _ hv _ => D.hp u v hu hv
  have hthree := reverseWindowsUpTo hP.toIsProfile ha₀ (by linarith) hcap s 3 le_rfl
    (by linarith) (by norm_num; linarith)
  rw [sum_windowMass_range] at hthree
  norm_num at hthree
  have hstep : s - 3 * a - a = s - 4 * a := by ring
  rcases le_total a (107 / 2000) with h | h
  · have h6 := T5b.pureSixGate (t := s - 3 * a) hP h420 (by linarith) (by linarith)
      (by have hm := profile_monotone hP.toIsProfile (show s ≤ 43 / 140 by linarith); linarith)
      (by linarith) (by linarith)
    unfold windowMass at h6
    rw [hstep] at h6
    have hlev := T5b.levScoreStrict (s := s)
      ten_side_mid_sixShell_checks.1 ten_side_mid_sixShell_checks.2
      (by norm_num [sixShell, NQ.val_ofFrac]) rfl hP hd
      (by norm_num [sixShell, NQ.val_ofFrac]; linarith)
      (by norm_num [sixShell, NQ.val_ofFrac]; linarith)
      (by norm_num [sixShell, NQ.val_ofFrac]; linarith)
      (by norm_num [sixShell, NQ.val_ofFrac]; linarith)
      (by simp [sixShell])
      (by norm_num [sixShell, Box.top, NQ.val_ofFrac, SQ.val_negate, SQ.val_ofNQ]; linarith)
      (by simp [sixShell])
    have hcut : LevBranches.sixShell.top s a = s - 4 * a := by
      norm_num [sixShell, Box.top, NQ.val_ofFrac, SQ.val_negate, SQ.val_ofNQ]
      ring
    rw [hcut] at hlev
    norm_num [LevBranches.sixShell, NQ.val_ofFrac, SQ.val_negate, SQ.val_ofNQ] at hlev
    linarith
  · have h7 := ten_side_mid_seven_shell (t := s - 3 * a) D hr h ha'
      (by linarith) (by linarith) (by linarith)
    unfold windowMass at h7
    rw [hstep] at h7
    have hlev := T5b.levScoreStrict (s := s)
      ten_side_mid_sevenShell_checks.1 ten_side_mid_sevenShell_checks.2
      (by norm_num [sevenShell, NQ.val_ofFrac]) rfl hP hd
      (by norm_num [sevenShell, NQ.val_ofFrac]; linarith)
      (by norm_num [sevenShell, NQ.val_ofFrac]; linarith)
      (by norm_num [sevenShell, NQ.val_ofFrac]; linarith)
      (by norm_num [sevenShell, NQ.val_ofFrac]; linarith)
      (by simp [sevenShell])
      (by norm_num [sevenShell, Box.top, NQ.val_ofFrac, SQ.val_negate, SQ.val_ofNQ]; linarith)
      (by simp [sevenShell])
    have hcut : LevBranches.sevenShell.top s a = s - 4 * a := by
      norm_num [sevenShell, Box.top, NQ.val_ofFrac, SQ.val_negate, SQ.val_ofNQ]
      ring
    rw [hcut] at hlev
    norm_num [LevBranches.sevenShell, NQ.val_ofFrac, SQ.val_negate, SQ.val_ofNQ] at hlev
    linarith

/-- The short and mixed shells on the left of seven twenty-thirds. -/
theorem ten_side_mid_left (D : TenSideMidRamp U S P a s)
    (hr : s ≤ 7 / 23) (ha : a ≤ 91 / 1650) : False := by
  rcases le_total a (421 / 10000) with h | h
  · exact ten_side_mid_left_short D hr D.ha.le h
  rcases le_total a (1 / 23) with h' | h'
  · exact ten_side_mid_left_trim D hr h h'
  exact ten_side_mid_left_shell D hr h' ha

end Erdos361.Reciprocal
