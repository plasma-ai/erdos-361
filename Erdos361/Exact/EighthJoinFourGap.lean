module

public import Erdos361.Exact.EighthJoinData
import Erdos361.Exact.EighthJoinFourCompare
import Erdos361.Exact.EighthJoinFourDense
import Erdos361.Exact.EighthJoinFourPower
import Erdos361.Exact.EighthJoinFourShell
import all Erdos361.Exact.SevenEndHighEquality
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Exclusion of periods between one eleventh and one tenth -/

@[expose] public section

namespace Erdos361.Reciprocal

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- At density greater than one half, the eleventh interval
lies entirely on one side of the target. -/
private theorem four_gap_bound (D : EighthJoinData U S P a) (ha : a < 1 / 11) (t : ℝ) :
    2 * P t ≤ t - a ∨ P t ≤ 1 / 11 - a ∨ 1 ≤ 11 * a + 2 * (t - a - P t) := by
  rcases le_or_gt (2 * P t) (t - a) with h | h
  · exact Or.inl h
  right
  rcases le_or_gt (P t) 0 with h' | h'
  · exact Or.inl (by linarith)
  exact (eighth_join_four_dense D h' h).1

set_option maxHeartbeats 600000 in
/-- First exclude the periods for which three full windows reach
below one tenth. Use the resulting gap in two more shell bounds. -/
theorem eighth_join_four_gap (D : EighthJoinData U S P a) (hl : 10 / 119 ≤ a)
    (hu : a ≤ 113 / 1250) (hc : LongThirdCap U S P)
    (hq : P (23 / 60 - 3 * a) ≤ a / 8) : P (1 / 10) ≤ P (1 / 11) := by
  have hl' : 1 / 12 ≤ a := by linarith
  have hu' : a < 1 / 11 := by linarith
  have hg := (eighth_join_four_gaps D hl' hu' hc).1
  have hx := hc (leastPositive_actualPeriod D.hP (by linarith))
  have hlarge : P (1 / 10) ≤ P (17 / 180) := by
    by_contra! h
    obtain ⟨y, Y, hY, hY', hy⟩ := open_period D.hP (by norm_num) (by norm_num) h
    have hY₀ : a ≤ Y := by linarith
    let t := min (23 / 60 - 2 * Y - a) (1 / 10)
    have ht : t ≤ 1 / 10 := min_le_right _ _
    have ht' : t ≤ 23 / 60 - 2 * Y - a := min_le_left _ _
    have hle : P (23 / 60 - 2 * Y - a) ≤ P t := by
      rcases min_choice (23 / 60 - 2 * Y - a) (1 / 10) with he | he
      · exact le_of_eq (congrArg P he.symm)
      · change t = _ at he
        rw [he]
        exact (profile_monotone D.hP.toIsProfile (by linarith)).trans hg
    have h₄ := eighth_join_four_shell D hl' (hc hy) hx le_rfl hY₀ hY'.le hy 0 3
    rw [show 23 / 60 - 3 * a = 23 / 60 - 2 * a - a by linarith] at hq
    refine eighth_join_four_compare hl hu hY.le hY' ht ht' hq
      (four_gap_bound D hu' (23 / 60 - 2 * Y - Y)) (four_gap_bound D hu' t) ?_ ?_ ?_ ?_ ?_
    · simpa using eighth_join_four_shell D hl' (hc hy) (hc hy) hY₀ le_rfl hY'.le hy 0 3
    · simpa using eighth_join_four_shell D hl' (hc hy) (hc hy) hY₀ le_rfl hY'.le hy 1 2
    · simpa using eighth_join_four_shell D hl' hx hx le_rfl le_rfl (by linarith) hy 2 1
    · simpa using eighth_join_four_shell D hl' hx hx le_rfl le_rfl (by linarith) hy 3 0
    · simpa using h₄.imp (fun h => h.trans hle) (fun h => h.trans hle)
  refine hlarge.trans ?_
  by_contra! h
  obtain ⟨y, Y, hY, hY', hy⟩ := open_period D.hP (by norm_num) (by norm_num) h
  have hY₀ : a ≤ Y := by linarith
  have hY₁ : Y ≤ 1 / 10 := by linarith
  have h₁ := eighth_join_four_shell D hl' (hc hy) (hc hy) hY₀ le_rfl hY₁ hy 1 2
  have h₂ := eighth_join_four_shell D hl' (hc hy) (hc hy) hY₀ le_rfl hY₁ hy 2 1
  push_cast at h₁ h₂
  have hle := (profile_monotone D.hP.toIsProfile
    (show 23 / 60 - 2 * Y - Y ≤ 1 / 9 by linarith)).trans (hg.trans hlarge)
  rcases four_gap_bound D hu' (17 / 180) with hp | hp | hp <;>
    rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;>
    linarith only [hl, hu, hY, hY', hp, h₁, h₂, hle]

end Erdos361.Reciprocal
