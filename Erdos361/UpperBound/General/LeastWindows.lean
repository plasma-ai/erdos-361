module

public import Erdos361.UpperBound.General.Windows
import Mathlib.Tactic.Linarith

/-! # Least-element windows

Below a cutoff `s` the windows of the least scale `a` have tops `t i = s - i a` and masses
`z i = P (t i) - P (t i - a)`. When `s ≤ 5 a` four windows exhaust the prefix, and when
`s ≤ 4 a` three do. Two applications of the pair cap at a period `Y` bound four reversed
windows by `Y`. -/

@[expose] public section

open Filter
open scoped BigOperators

namespace Erdos361

open Shared

/-- The top `s - i a` of the least window `i` below the cutoff `s`. -/
def leastWindowTop (s a : ℝ) (i : ℕ) : ℝ :=
  s - (i : ℝ) * a

/-- The mass of the least window `i` below the cutoff `s`. -/
def leastWindow (P : ℝ → ℝ) (s a : ℝ) (i : ℕ) : ℝ :=
  windowMass P a (leastWindowTop s a i)

variable {l : Filter ℕ} [l.NeBot] {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- For `s ≤ 5 a` the prefix at `s` is the sum of four least windows, and the last of them is
the whole prefix at its top. -/
theorem fourLeastWindows (hP : StandingProfile l S P a) {s : ℝ} (hs : s ≤ 5 * a) :
    P s = leastWindow P s a 0 + leastWindow P s a 1 + leastWindow P s a 2 +
        leastWindow P s a 3 ∧
      leastWindow P s a 3 = P (leastWindowTop s a 3) := by
  have hzero := profileZeroBelowScale l S P a hP.toIsProfile hP.scale
  refine ⟨?_, ?_⟩
  · rw [windowTelescoping hP s 4 (by push_cast; linarith)]
    simp [Finset.sum_range_succ, leastWindow, leastWindowTop]
  · rw [leastWindow, windowMass, hzero (leastWindowTop s a 3 - a)
      (by unfold leastWindowTop; push_cast; linarith), sub_zero]

/-- For `s ≤ 4 a` the fourth least window is empty, the third is the whole prefix at its top,
and the prefix at `s` is the sum of the first three. -/
theorem threeLeastWindows (hP : StandingProfile l S P a) (ha : 0 ≤ a) {s : ℝ}
    (hs : s ≤ 4 * a) :
    leastWindow P s a 3 = 0 ∧ leastWindow P s a 2 = P (leastWindowTop s a 2) ∧
      P s = leastWindow P s a 0 + leastWindow P s a 1 + leastWindow P s a 2 := by
  have hzero := profileZeroBelowScale l S P a hP.toIsProfile hP.scale
  refine ⟨?_, ?_, ?_⟩
  · rw [leastWindow, windowMass, hzero (leastWindowTop s a 3)
      (by unfold leastWindowTop; push_cast; linarith), hzero (leastWindowTop s a 3 - a)
      (by unfold leastWindowTop; push_cast; linarith), sub_zero]
  · rw [leastWindow, windowMass, hzero (leastWindowTop s a 2 - a)
      (by unfold leastWindowTop; push_cast; linarith), sub_zero]
  · rw [windowTelescoping hP s 3 (by push_cast; linarith)]
    simp [Finset.sum_range_succ, leastWindow, leastWindowTop]

/-- **The pair row.** The middle least windows carry at most half the scale when `2 a ≤ s` and
`4 s - 1 ≤ 7 a`. -/
theorem leastWindow_pair (hcap : WindowPairCap P a) (ha : 0 ≤ a) {s : ℝ} (hs : 2 * a ≤ s)
    (hbudget : 4 * s - 1 ≤ 7 * a) : leastWindow P s a 1 + leastWindow P s a 2 ≤ a / 2 := by
  unfold leastWindow leastWindowTop
  exact hcap _ _ (by push_cast; linarith) (by push_cast; linarith)
    (by push_cast; linarith)

/-- Four reversed windows of the period `Y` below `σ` hold at most `Y` when the prefix below
them vanishes. -/
theorem fourReversedWindows {Y : ℝ} (hcap : WindowPairCap P Y) (hY : 0 ≤ Y) {σ : ℝ}
    (hzero : P (σ - 4 * Y) = 0) (hσ : 3 * Y ≤ σ) (hbudget : 4 * σ ≤ 1 + 7 * Y) : P σ ≤ Y := by
  have hsum := sum_windowMass_range P Y σ 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_ofNat, Nat.cast_zero,
    Nat.cast_one, zero_mul, one_mul, sub_zero, zero_add, hzero] at hsum
  have h₀₃ := hcap σ (σ - 3 * Y) (by linarith) (by linarith) (by linarith)
  have h₁₂ := hcap (σ - Y) (σ - 2 * Y) (by linarith) (by linarith) (by linarith)
  linarith


/-- Under the pair cap at the least scale, four reversed windows below
`σ = min s ((1 + 7 a) / 4)` and the site bound above `σ` give `P s ≤ B` when `3 a ≤ s ≤ 5 a`,
`a ≤ 1/5`, `4 s - 1 - 4 B ≤ 3 a` and `a ≤ B`. -/
theorem profile_le_of_fourReversedWindows (hP : StandingProfile l S P a) (ha : 0 < a)
    (hcap : WindowPairCap P a) {s B : ℝ} (hs₅ : s ≤ 5 * a) (hs₃ : 3 * a ≤ s)
    (ha₅ : a ≤ 1 / 5) (hB₁ : (4 * s - 1 - 4 * B) / 3 ≤ a) (hB₂ : a ≤ B) : P s ≤ B := by
  set σ := min s ((1 + 7 * a) / 4) with hσ
  have hσs : σ ≤ s := min_le_left _ _
  have hσ₃ : 3 * a ≤ σ := le_min hs₃ (by linarith)
  have hσ₇ : 4 * σ ≤ 1 + 7 * a := by linarith [min_le_right s ((1 + 7 * a) / 4)]
  have hwin := fourReversedWindows hcap ha.le
    (profileZeroBelowScale l S P a hP.toIsProfile hP.scale _ (by linarith)) hσ₃ hσ₇
  have hsite := profile_sub_le hP.toIsProfile hσs
  rcases min_cases s ((1 + 7 * a) / 4) with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith [hσ.trans h]

end Erdos361
