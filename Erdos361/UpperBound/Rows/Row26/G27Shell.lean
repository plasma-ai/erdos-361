module

public import Erdos361.UpperBound.Rows.Row26.G27Terminal

import Erdos361.UpperBound.Rows.Row26.G27ShellData
import Erdos361.UpperBound.Rows.T5b.Lev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The order-thirteen shell and the diverging-order growth comparison

The common upper three-window bound leaves a fourth window and the prefix through
`s - 4a`. In the shell, the fourth window is capped by the sixfold or sevenfold gate. In
the diverging-order growth case it is paired after doubling. The remaining prefix is
bounded by the translated Lev branches. -/

@[expose] public section

open Filter

namespace Erdos361.G27

open Shared Certificates Certificates.LevBranches

private theorem six_shell_lev {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} (hP : StandingProfile U S P a) (hD : ∀ᶠ n in U, 4620 ∣ n)
    (hs₀ : 7 / 23 ≤ s) (hs₁ : s ≤ 11 / 36) (ha₀ : 1 / 23 ≤ a) (ha₁ : a ≤ 107 / 2000)
    (hbudget : 6 * (s - 3 * a) ≤ 1 + a) :
    (41 / 44) * a + P (s - 4 * a) ≤ Row26.bound s := by
  rcases lt_or_ge (6 * a) s with hstep | hstep
  · have h := T5b.levScore g27SixUnit_extra g27SixUnit_steps
      (by norm_num [g27SixUnit, NQ.val_ofFrac]) rfl hP hD
      (by simpa [g27SixUnit, NQ.val_ofFrac] using hs₀)
      (by simpa [g27SixUnit, NQ.val_ofFrac] using hs₁)
      (by simpa [g27SixUnit, NQ.val_ofFrac] using ha₀)
      (by simpa [g27SixUnit, NQ.val_ofFrac] using ha₁)
      (fun r hr _ _ => by
        simp only [g27SixUnit, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;>
          norm_num [row_holds, val_nat, SQ.val_negate, SQ.val_ofNQ, NQ.val_ofFrac] <;> linarith)
      (by norm_num [g27SixUnit, Box.top, SQ.val_negate, SQ.val_ofNQ, NQ.val_ofFrac]; linarith)
      (by
        intro _
        norm_num [g27SixUnit, Box.top, SQ.val_negate, SQ.val_ofNQ, NQ.val_ofFrac]
        linarith)
    have ht : g27SixUnit.top s a = s - 4 * a := by
      norm_num [g27SixUnit, Box.top, SQ.val_negate, SQ.val_ofNQ, NQ.val_ofFrac]
      ring
    rw [ht] at h
    norm_num [g27SixUnit, SQ.val_negate, SQ.val_ofNQ, NQ.val_ofFrac] at h
    unfold Row26.bound
    linarith
  · have h := T5b.levScore g27SixStepped_extra g27SixStepped_steps
      (by norm_num [g27SixStepped, NQ.val_ofFrac]) rfl hP hD
      (by simpa [g27SixStepped, NQ.val_ofFrac] using hs₀)
      (by simpa [g27SixStepped, NQ.val_ofFrac] using hs₁)
      (by simpa [g27SixStepped, NQ.val_ofFrac] using ha₀)
      (by simpa [g27SixStepped, NQ.val_ofFrac] using ha₁)
      (fun r hr _ _ => by
        simp only [g27SixStepped, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;>
          norm_num [row_holds, val_nat, SQ.val_negate, SQ.val_ofNQ, NQ.val_ofFrac] <;> linarith)
      (by norm_num [g27SixStepped, Box.top, SQ.val_negate, SQ.val_ofNQ, NQ.val_ofFrac]; linarith)
      (by simp [g27SixStepped])
    have ht : g27SixStepped.top s a = s - 4 * a := by
      norm_num [g27SixStepped, Box.top, SQ.val_negate, SQ.val_ofNQ, NQ.val_ofFrac]
      ring
    rw [ht] at h
    norm_num [g27SixStepped, SQ.val_negate, SQ.val_ofNQ, NQ.val_ofFrac] at h
    unfold Row26.bound
    linarith

private theorem seven_shell_lev {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} (hP : StandingProfile U S P a) (hD : ∀ᶠ n in U, 4620 ∣ n)
    (hs₀ : 7 / 23 ≤ s) (hs₁ : s ≤ 11 / 36) (ha₀ : 107 / 2000 ≤ a) (ha₁ : a ≤ 59 / 1050)
    (_hbudget : 7 * (s - 3 * a) ≤ 1 + a) :
    (91 / 100) * a + P (s - 4 * a) ≤ Row26.bound s := by
  rcases lt_or_ge (6 * a) s with hstep | hstep
  · have h := T5b.levScore g27SevenUnit_extra g27SevenUnit_steps
      (by norm_num [g27SevenUnit, NQ.val_ofFrac]) rfl hP hD
      (by simpa [g27SevenUnit, NQ.val_ofFrac] using hs₀)
      (by simpa [g27SevenUnit, NQ.val_ofFrac] using hs₁)
      (by simpa [g27SevenUnit, NQ.val_ofFrac] using ha₀)
      (by simpa [g27SevenUnit, NQ.val_ofFrac] using ha₁)
      (fun r hr _ _ => by
        simp only [g27SevenUnit, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;>
          norm_num [row_holds, val_nat, SQ.val_negate, SQ.val_ofNQ, NQ.val_ofFrac] <;> linarith)
      (by norm_num [g27SevenUnit, Box.top, SQ.val_negate, SQ.val_ofNQ, NQ.val_ofFrac]; linarith)
      (by
        intro _
        norm_num [g27SevenUnit, Box.top, SQ.val_negate, SQ.val_ofNQ, NQ.val_ofFrac]
        linarith)
    have ht : g27SevenUnit.top s a = s - 4 * a := by
      norm_num [g27SevenUnit, Box.top, SQ.val_negate, SQ.val_ofNQ, NQ.val_ofFrac]
      ring
    rw [ht] at h
    norm_num [g27SevenUnit, SQ.val_negate, SQ.val_ofNQ, NQ.val_ofFrac] at h
    unfold Row26.bound
    linarith
  · have h := T5b.levScore g27SevenStepped_extra g27SevenStepped_steps
      (by norm_num [g27SevenStepped, NQ.val_ofFrac]) rfl hP hD
      (by simpa [g27SevenStepped, NQ.val_ofFrac] using hs₀)
      (by simpa [g27SevenStepped, NQ.val_ofFrac] using hs₁)
      (by simpa [g27SevenStepped, NQ.val_ofFrac] using ha₀)
      (by simpa [g27SevenStepped, NQ.val_ofFrac] using ha₁)
      (fun r hr _ _ => by
        simp only [g27SevenStepped, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;>
          norm_num [row_holds, val_nat, SQ.val_negate, SQ.val_ofNQ, NQ.val_ofFrac] <;> linarith)
      (by norm_num [g27SevenStepped, Box.top, SQ.val_negate, SQ.val_ofNQ, NQ.val_ofFrac]; linarith)
      (by simp [g27SevenStepped])
    have ht : g27SevenStepped.top s a = s - 4 * a := by
      norm_num [g27SevenStepped, Box.top, SQ.val_negate, SQ.val_ofNQ, NQ.val_ofFrac]
      ring
    rw [ht] at h
    norm_num [g27SevenStepped, SQ.val_negate, SQ.val_ofNQ, NQ.val_ofFrac] at h
    unfold Row26.bound
    linarith

/-- The shorter four-window shell uses the sixfold estimate on the fourth window. -/
theorem thirteen_shell_six {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}
    (hP : StandingProfile U S P a) (hD : ∀ᶠ n in U, 4620 ∣ n) (hs₀ : 7 / 23 ≤ s)
    (hs₁ : s ≤ 11 / 36) (ha₀ : (4 * s - 1) / 5 ≤ a) (ha₁ : a ≤ 107 / 2000)
    (hpair : WindowPairCapUpTo P a s) (hsix : windowMass P a (s - 3 * a) ≤ (2 / 11) * a) :
    P s ≤ Row26.bound s := by
  have hthree := three_windows_le (by linarith) (by linarith) (by linarith) hpair
  have hlev := six_shell_lev hP hD hs₀ hs₁ (by linarith) ha₁ (by linarith)
  rw [windowMass, show s - 3 * a - a = s - 4 * a by ring] at hsix
  linarith

/-- The longer four-window shell uses the sevenfold estimate on the fourth window. -/
theorem thirteen_shell_seven {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}
    (hP : StandingProfile U S P a) (hD : ∀ᶠ n in U, 4620 ∣ n) (hs₀ : 7 / 23 ≤ s)
    (hs₁ : s ≤ 11 / 36) (ha₀ : (4 * s - 1) / 5 ≤ a) (ha₁ : 107 / 2000 ≤ a)
    (ha₂ : a ≤ 59 / 1050) (hpair : WindowPairCapUpTo P a s)
    (hseven : windowMass P a (s - 3 * a) ≤ (4 / 25) * a) : P s ≤ Row26.bound s := by
  have hthree := three_windows_le (by linarith) (by linarith) (by linarith only [ha₀]) hpair
  have hlev := seven_shell_lev hP hD hs₀ hs₁ ha₁ ha₂ (by linarith)
  rw [windowMass, show s - 3 * a - a = s - 4 * a by ring] at hseven
  linarith

private theorem growth_lev {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} (hP : StandingProfile U S P a) (hD : ∀ᶠ n in U, 4620 ∣ n)
    (hs₀ : 7 / 23 ≤ s) (hs₁ : s ≤ 11 / 36) (ha₀ : 59 / 1050 ≤ a) (ha₁ : a ≤ 623 / 10000) :
    7 * a / 8 + P (s - 4 * a) ≤ Row26.bound s := by
  have h := T5b.levScore g27Growth_extra g27Growth_steps
    (by norm_num [g27Growth, NQ.val_ofFrac]) rfl hP hD
    (by simpa [g27Growth, NQ.val_ofFrac] using hs₀)
    (by simpa [g27Growth, NQ.val_ofFrac] using hs₁)
    (by simpa [g27Growth, NQ.val_ofFrac] using ha₀)
    (by simpa [g27Growth, NQ.val_ofFrac] using ha₁)
    (by simp [g27Growth])
    (by norm_num [g27Growth, Box.top, SQ.val_negate, SQ.val_ofNQ, NQ.val_ofFrac]; linarith)
    (by simp [g27Growth])
  have ht : g27Growth.top s a = s - 4 * a := by
    norm_num [g27Growth, Box.top, SQ.val_negate, SQ.val_ofNQ, NQ.val_ofFrac]
    ring
  rw [ht] at h
  norm_num [g27Growth, SQ.val_negate, SQ.val_ofNQ, NQ.val_ofFrac] at h
  unfold Row26.bound
  linarith

/-- When doubling the fourth window grows by a factor of two, the order-thirteen growth
comparison follows from three paired rows and the translated Lev bound. -/
theorem thirteen_growth_diverging {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} (hP : StandingProfile U S P a) (hD : ∀ᶠ n in U, 4620 ∣ n) (hs₀ : 7 / 23 ≤ s)
    (hs₁ : s ≤ 11 / 36) (ha₀ : 59 / 1050 ≤ a) (ha₁ : a ≤ 631 / 10000)
    (hscore : a ≤ 8 * Row26.bound s / 7) (hpair : WindowPairCapUpTo P a s)
    (hgrow : 2 * windowMass P a (s - 3 * a) ≤ windowMass P a (2 * (s - 3 * a))) :
    P s ≤ Row26.bound s := by
  have h02 := hpair s (s - 2 * a) (by linarith) le_rfl (by linarith) (by linarith) (by linarith)
  have h11 := hpair (s - a) (s - a) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith)
  have h1w := hpair (s - a) (2 * (s - 3 * a)) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith)
  have hsum : P s ≤ 7 * a / 8 + P (s - 4 * a) := by
    simp only [windowMass] at h02 h11 hgrow
    rw [show s - 2 * a - a = s - 3 * a by ring] at h02
    rw [show s - a - a = s - 2 * a by ring] at h11
    rw [show s - 3 * a - a = s - 4 * a by ring] at hgrow
    unfold windowMass at h1w
    rw [show s - a - a = s - 2 * a by ring] at h1w
    linarith
  rcases le_total a (623 / 10000) with ha | ha
  · exact hsum.trans (growth_lev hP hD hs₀ hs₁ ha₀ ha)
  rw [profileZeroBelowScale U S P a hP.toIsProfile hP.scale (s - 4 * a) (by linarith)] at hsum
  linarith

end Erdos361.G27
