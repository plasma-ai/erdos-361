module

public import Erdos361.UpperBound.Rows.Row26.Gate
import Erdos361.Certificates.Row26Left.FiveWindow
import Erdos361.Certificates.Row26Left.MixedShell
import Erdos361.Certificates.Row26Left.MixedTrim
import Erdos361.Certificates.Row26Left.RectanglesTop
import Erdos361.Certificates.Row26Left.SevenShell
import Erdos361.Certificates.Row26Left.SixShell
import Erdos361.UpperBound.Rows.Row26.LeftSevenfold
import Erdos361.UpperBound.Rows.T5b.Lev
import Erdos361.UpperBound.Rows.T5b.MixedSix
import Erdos361.UpperBound.Rows.T5b.PureSix
import Erdos361.UpperBound.Rows.T5b.SevenFourth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Row 26: the shells through `91/1650` left of `7/23`

The four-window and three-window doubled shells leave a physical prefix of length `s - 5a` or
`s - 4a`. The sevenfold, mixed sixfold and pure sixfold caps bound the remaining windows.
Translated Lev alternatives pay for the prefix on each strip.
-/

@[expose] public section

open Filter

namespace Erdos361.Row26

open Shared Certificates Certificates.LevBranches

private theorem excess_at_right {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}
    (hP : StandingProfile U S P a) (hl : 133 / 440 ≤ s) (hr : s ≤ 7 / 23) (hex : bound s < P s) :
    3 / 55 < P (7 / 23) := by
  have := profile_monotone hP.toIsProfile hr
  unfold bound at hex
  linarith

private theorem five_window_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s β : ℝ} (hP : StandingProfile U S P a) (hcap : WindowPairCapUpTo P a s)
    (hs : 0 ≤ s) (hs' : 2 * s ≤ 1 + a) (ha : 0 ≤ a) (hbudget : 4 * s - 1 ≤ 7 * a)
    (h4 : windowMass P a (s - 4 * a) ≤ β * a) :
    P s ≤ (1 + β) * a + P (s - 5 * a) := by
  have hfour := reverseWindowsUpTo hP.toIsProfile ha hs hcap s 4 le_rfl hs'
    (by norm_num; linarith)
  rw [sum_windowMass_range] at hfour
  norm_num at hfour
  unfold windowMass at h4
  rw [show s - 4 * a - a = s - 5 * a by ring] at h4
  linarith

/-- The top of the rectangle range follows from the four-window doubled shell. -/
theorem rectanglesTop {s : ℝ} (hl : 133 / 440 ≤ s) (hr : s ≤ 7 / 23) :
    ScaledPrefixBound 4620 s (bound s) (39 / 1000) (1 / 25) := by
  refine scaledPrefixBound_of_profiles fun U S P a hP hclass ha₀ ha ha' hex => ?_
  have hd := hclass.mono fun _ h => h.1
  have hcap := movingDoubled hP hd (by linarith) hl hr hex
  have h4 := sevenWindowFourth (t := s - 4 * a) hP hclass (by linarith) ha' (excess_at_right hP hl hr hex)
    (by linarith) (by linarith) (by linarith)
  have hscore := five_window_le hP hcap (by linarith) (by linarith) ha₀ (by linarith) h4
  have h := T5b.levScore (s := s) rectanglesTop_extra rectanglesTop_steps
    (by norm_num [LevBranches.rectanglesTop, NQ.val_ofFrac]) rfl hP hd
    (by norm_num [LevBranches.rectanglesTop, NQ.val_ofFrac]; linarith)
    (by norm_num [LevBranches.rectanglesTop, NQ.val_ofFrac]; linarith)
    (by norm_num [LevBranches.rectanglesTop, NQ.val_ofFrac]; linarith)
    (by norm_num [LevBranches.rectanglesTop, NQ.val_ofFrac]; linarith)
    (by simp [LevBranches.rectanglesTop])
    (by norm_num [LevBranches.rectanglesTop, Box.top, NQ.val_ofFrac, SQ.val_negate, SQ.val_ofNQ]; linarith)
    (fun _ => by
      norm_num [LevBranches.rectanglesTop, Box.top, NQ.val_ofFrac, SQ.val_negate, SQ.val_ofNQ]
      linarith)
  have htop : LevBranches.rectanglesTop.top s a = s - 5 * a := by
    norm_num [LevBranches.rectanglesTop, LevBranches.Box.top, NQ.val_ofFrac, SQ.val_negate, SQ.val_ofNQ]
    ring
  rw [htop] at h
  norm_num [LevBranches.rectanglesTop, NQ.val_ofFrac, SQ.val_negate, SQ.val_ofNQ] at h
  unfold bound at hex
  linarith

/-- The first middle strip follows from the four-window doubled shell and the stronger sevenfold cap. -/
theorem intermediate {s : ℝ} (hl : 133 / 440 ≤ s) (hr : s ≤ 7 / 23) :
    ScaledPrefixBound 4620 s (bound s) (1 / 25) (421 / 10000) := by
  refine scaledPrefixBound_of_profiles fun U S P a hP hclass ha₀ ha ha' hex => ?_
  have hd := hclass.mono fun _ h => h.1
  have hcap := movingDoubled hP hd (by linarith) hl hr hex
  have h4 := sevenWindowIntermediate (t := s - 4 * a) hP hclass ha ha' (excess_at_right hP hl hr hex)
    (by linarith) (by linarith) (by linarith)
  have hscore := five_window_le hP hcap (by linarith) (by linarith) ha₀ (by linarith) h4
  have h := T5b.levScore (s := s) fiveWindow_extra fiveWindow_steps
    (by norm_num [fiveWindow, NQ.val_ofFrac]) rfl hP hd
    (by norm_num [fiveWindow, NQ.val_ofFrac]; linarith)
    (by norm_num [fiveWindow, NQ.val_ofFrac]; linarith)
    (by norm_num [fiveWindow, NQ.val_ofFrac]; linarith)
    (by norm_num [fiveWindow, NQ.val_ofFrac]; linarith)
    (by simp [fiveWindow])
    (by norm_num [fiveWindow, Box.top, NQ.val_ofFrac, SQ.val_negate, SQ.val_ofNQ]; linarith)
    (fun _ => by norm_num [fiveWindow, Box.top, NQ.val_ofFrac, SQ.val_negate, SQ.val_ofNQ]; linarith)
  have htop : LevBranches.fiveWindow.top s a = s - 5 * a := by
    norm_num [LevBranches.fiveWindow, LevBranches.Box.top, NQ.val_ofFrac, SQ.val_negate, SQ.val_ofNQ]
    ring
  rw [htop] at h
  norm_num [LevBranches.fiveWindow, NQ.val_ofFrac, SQ.val_negate, SQ.val_ofNQ] at h
  unfold bound at hex
  linarith

/-- The three-window doubled shell with the mixed sixfold cap, up to `1/23`. -/
theorem mixed {s : ℝ} (hl : 133 / 440 ≤ s) (hr : s ≤ 7 / 23) :
    ScaledPrefixBound 4620 s (bound s) (421 / 10000) (1 / 23) := by
  refine scaledPrefixBound_of_profiles fun U S P a hP hclass ha₀ ha ha' hex => ?_
  have hd := hclass.mono fun _ h => h.1
  have h420 : ∀ᶠ n : ℕ in U, 420 ∣ n ∧ 0 < leastPositive (S n) := hclass.mono fun _ h =>
    ⟨(by decide : 420 ∣ 4620).trans h.1, h.2⟩
  have hcap := movingDoubled hP hd (by linarith) hl hr hex
  have hex' := excess_at_right hP hl hr hex
  have h64 := T5b.mixedSixGate (t := s - 3 * a) (u := s - 4 * a) hP h420 (by linarith) hex'
    (by linarith) (by linarith) (by linarith) (by linarith)
  have h7 := T5b.sevenFourthGate (t := s - 4 * a) hP h420 (by linarith) (by linarith) hex'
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
  unfold bound at hex
  rcases le_total (s - 1 / 4 - 5 * a / 4) 0 with hδ' | hδ'
  · rw [show δ = 0 from max_eq_left hδ'] at hscore
    have h := T5b.levScore (s := s) mixedShell_extra mixedShell_steps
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
      norm_num [LevBranches.mixedShell, LevBranches.Box.top, NQ.val_ofFrac, SQ.val_negate, SQ.val_ofNQ]
      ring
    rw [hcut] at h
    norm_num [LevBranches.mixedShell, NQ.val_ofFrac, SQ.val_negate, SQ.val_ofNQ] at h
    linarith
  · rw [show δ = s - 1 / 4 - 5 * a / 4 from max_eq_right hδ'] at hscore
    have h := T5b.levScore (s := s) mixedTrim_extra mixedTrim_steps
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
      norm_num [LevBranches.mixedTrim, LevBranches.Box.top, NQ.val_ofFrac, SQ.val_negate, SQ.val_ofNQ]
      ring
    rw [hcut] at h
    norm_num [LevBranches.mixedTrim, NQ.val_ofFrac, SQ.val_negate, SQ.val_ofNQ] at h
    linarith

/-- The sixfold and sevenfold shells from `1/23` through `91/1650`. -/
theorem shell {s : ℝ} (hl : 133 / 440 ≤ s) (hr : s ≤ 7 / 23) :
    ScaledPrefixBound 4620 s (bound s) (1 / 23) (91 / 1650) := by
  refine scaledPrefixBound_of_profiles fun U S P a hP hclass ha₀ ha ha' hex => ?_
  have hd := hclass.mono fun _ h => h.1
  have h420 : ∀ᶠ n : ℕ in U, 420 ∣ n ∧ 0 < leastPositive (S n) := hclass.mono fun _ h =>
    ⟨(by decide : 420 ∣ 4620).trans h.1, h.2⟩
  have hcap := movingDoubled hP hd (by linarith) hl hr hex
  have hthree := reverseWindowsUpTo hP.toIsProfile ha₀ (by linarith) hcap s 3 le_rfl
    (by linarith) (by norm_num; linarith)
  rw [sum_windowMass_range] at hthree
  norm_num at hthree
  have hstep : s - 3 * a - a = s - 4 * a := by ring
  unfold bound at hex
  rcases le_total a (107 / 2000) with h | h
  · have h6 := T5b.pureSixGate (t := s - 3 * a) hP h420 (by linarith) (by linarith)
      (by have hm := profile_monotone hP.toIsProfile (show s ≤ 43 / 140 by linarith); linarith)
      (by linarith) (by linarith)
    unfold windowMass at h6
    rw [hstep] at h6
    have hlev := T5b.levScore (s := s) sixShell_extra sixShell_steps
      (by norm_num [sixShell, NQ.val_ofFrac]) rfl hP hd
      (by norm_num [sixShell, NQ.val_ofFrac]; linarith)
      (by norm_num [sixShell, NQ.val_ofFrac]; linarith)
      (by norm_num [sixShell, NQ.val_ofFrac]; linarith)
      (by norm_num [sixShell, NQ.val_ofFrac]; linarith)
      (by simp [sixShell])
      (by norm_num [sixShell, Box.top, NQ.val_ofFrac, SQ.val_negate, SQ.val_ofNQ]; linarith)
      (by simp [sixShell])
    have hcut : LevBranches.sixShell.top s a = s - 4 * a := by
      norm_num [LevBranches.sixShell, LevBranches.Box.top, NQ.val_ofFrac, SQ.val_negate, SQ.val_ofNQ]
      ring
    rw [hcut] at hlev
    norm_num [LevBranches.sixShell, NQ.val_ofFrac, SQ.val_negate, SQ.val_ofNQ] at hlev
    linarith
  · have h7 := sevenWindowShell (t := s - 3 * a) hP hclass h ha'
      (excess_at_right hP hl hr hex) (by linarith) (by linarith) (by linarith)
    unfold windowMass at h7
    rw [hstep] at h7
    have hlev := T5b.levScore (s := s) sevenShell_extra sevenShell_steps
      (by norm_num [sevenShell, NQ.val_ofFrac]) rfl hP hd
      (by norm_num [sevenShell, NQ.val_ofFrac]; linarith)
      (by norm_num [sevenShell, NQ.val_ofFrac]; linarith)
      (by norm_num [sevenShell, NQ.val_ofFrac]; linarith)
      (by norm_num [sevenShell, NQ.val_ofFrac]; linarith)
      (by simp [sevenShell])
      (by norm_num [sevenShell, Box.top, NQ.val_ofFrac, SQ.val_negate, SQ.val_ofNQ]; linarith)
      (by simp [sevenShell])
    have hcut : LevBranches.sevenShell.top s a = s - 4 * a := by
      norm_num [LevBranches.sevenShell, LevBranches.Box.top, NQ.val_ofFrac, SQ.val_negate, SQ.val_ofNQ]
      ring
    rw [hcut] at hlev
    norm_num [LevBranches.sevenShell, NQ.val_ofFrac, SQ.val_negate, SQ.val_ofNQ] at hlev
    linarith

end Erdos361.Row26
