module

public import Erdos361.UpperBound.Rows.Row21.Basic
import Erdos361.Exact.ElevenSideLevStrict
import Erdos361.UpperBound.Rows.Row26.G27TerminalData
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Strict translated Lev comparison for the order-eleven terminal strip -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Certificates Certificates.LevBranches

private theorem terminal_extra : g27Terminal420.strictBox.extraOK = true := by decide +kernel

private theorem terminal_steps :
    ∀ d ∈ List.range' 1 15, g27Terminal420.strictBox.stepOK d = true := by
  intro d hd
  obtain ⟨h1, h2⟩ := List.mem_range'_1.mp hd
  interval_cases d <;> decide +kernel

theorem eleven_side_terminal_lev {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}
    (hP : StandingProfile U S P a) (hD : ∀ᶠ n in U, 420 ∣ n)
    (hs₀ : 7 / 23 ≤ s) (hs₁ : s ≤ 43 / 140) (ha₀ : 63 / 1000 ≤ a) (ha₁ : a ≤ 327 / 5000)
    (hclip : 6 * s - 1 ≤ 13 * a) :
    s - 1 / 4 + (167 / 1000 - 1 / 4) * a + P (1 / 2 - s - 3 * a / 2) < Row21.bound s := by
  have h := T5b.levScoreStrict terminal_extra terminal_steps
    (by norm_num [g27Terminal420, NQ.val_ofFrac]) rfl hP hD
    (by simpa [g27Terminal420, NQ.val_ofFrac] using hs₀)
    (by simpa [g27Terminal420, NQ.val_ofFrac] using hs₁)
    (by simpa [g27Terminal420, NQ.val_ofFrac] using ha₀)
    (by simpa [g27Terminal420, NQ.val_ofFrac] using ha₁)
    (fun r hr _ _ => by
      simp only [g27Terminal420, List.mem_singleton] at hr
      subst r
      norm_num [row_holds, val_nat, SQ.val_negate, SQ.val_ofNQ, NQ.val_ofFrac]
      linarith)
    (by
      norm_num [g27Terminal420, Box.top, SQ.val_negate, SQ.val_ofNQ, NQ.val_ofFrac]
      linarith)
    (by simp [g27Terminal420])
  have ht : g27Terminal420.top s a = 1 / 2 - s - 3 * a / 2 := by
    norm_num [g27Terminal420, Box.top, SQ.val_negate, SQ.val_ofNQ, NQ.val_ofFrac]
    ring
  rw [ht] at h
  norm_num [g27Terminal420, SQ.val_negate, SQ.val_ofNQ, NQ.val_ofFrac] at h
  unfold Row21.bound
  linarith

end Erdos361.Reciprocal
