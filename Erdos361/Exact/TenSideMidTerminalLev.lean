module

public import Erdos361.UpperBound.Rows.Row26.Basic
import Erdos361.UpperBound.Rows.Row26.G27TerminalData
import Erdos361.UpperBound.Rows.T5b.Lev
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Translated Lev comparison on the terminal order-thirteen strip -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Certificates Certificates.LevBranches

/-- Reduce the score bound from 9/13 to 2/3 times the distance to 11/36.
The endpoint remains an equality case of the translated intervals. -/
private def terminalBox : Box :=
  { g27Terminal4620 with
    slope := SQ.negate (SQ.ofNQ (NQ.ofFrac 2 3))
    intercept := SQ.ofNQ (NQ.ofFrac 11 54) }

private theorem terminal_extra : terminalBox.extraOK = true := by decide +kernel

private theorem terminal_steps : ∀ d ∈ List.range' 1 15, terminalBox.stepOK d = true := by
  intro d hd
  obtain ⟨h1, h2⟩ := List.mem_range'_1.mp hd
  interval_cases d <;> decide +kernel

theorem ten_side_mid_terminal_lev {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (hP : StandingProfile U S P a) (hD : ∀ᶠ n in U, 4620 ∣ n)
    (hs₀ : 7 / 23 ≤ s) (hs₁ : s < 11 / 36) (ha₀ : 623 / 10000 ≤ a) (ha₁ : a ≤ 327 / 5000)
    (hclip : 36 * Row26.bound s ≤ 31 * a) :
    s - 1 / 4 + (1 / 6 - 1 / 4) * a + P (1 / 2 - s - 3 * a / 2) < Row26.bound s := by
  have h := T5b.levScore terminal_extra terminal_steps
    (by norm_num [terminalBox, g27Terminal4620, NQ.val_ofFrac]) rfl hP hD
    (by simpa [terminalBox, g27Terminal4620, NQ.val_ofFrac] using hs₀)
    (by simpa [terminalBox, g27Terminal4620, NQ.val_ofFrac] using hs₁.le)
    (by simpa [terminalBox, g27Terminal4620, NQ.val_ofFrac] using ha₀)
    (by simpa [terminalBox, g27Terminal4620, NQ.val_ofFrac] using ha₁)
    (fun r hr _ _ => by
      simp only [terminalBox, g27Terminal4620, List.mem_singleton] at hr
      subst r
      norm_num [row_holds, val_nat, SQ.val_negate, SQ.val_ofNQ, NQ.val_ofFrac]
      unfold Row26.bound at hclip
      linarith)
    (by
      norm_num [terminalBox, g27Terminal4620, Box.top, SQ.val_negate, SQ.val_ofNQ, NQ.val_ofFrac]
      linarith)
    (by simp [terminalBox, g27Terminal4620])
  have ht : terminalBox.top s a = 1 / 2 - s - 3 * a / 2 := by
    norm_num [terminalBox, g27Terminal4620, Box.top, SQ.val_negate, SQ.val_ofNQ, NQ.val_ofFrac]
    ring
  rw [ht] at h
  norm_num [terminalBox, g27Terminal4620, SQ.val_negate, SQ.val_ofNQ, NQ.val_ofFrac] at h
  unfold Row26.bound
  linarith

end Erdos361.Reciprocal
