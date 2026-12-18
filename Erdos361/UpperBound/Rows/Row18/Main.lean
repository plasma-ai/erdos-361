module

public import Erdos361.UpperBound.MiddleGluing
public import Erdos361.UpperBound.Shared.Scaled
import Erdos361.UpperBound.Rows.Row18.Fifth
import Erdos361.UpperBound.Rows.Row18.FirstGap
import Erdos361.UpperBound.Rows.Row18.FourWindows
import Erdos361.UpperBound.Rows.Row18.Left
import Erdos361.UpperBound.Rows.Row18.NearQuarter
import Erdos361.UpperBound.Rows.Row18.TerminalGap
import Erdos361.UpperBound.Rows.Row18.UpperFifths
import Erdos361.UpperBound.Rows.T3.Truncate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Row 18 of the middle upper-bound table

On multiples of 210 with `s ∈ [5/12, 4/9]`, every standing profile of positive scale `a` has
`P(s) ≤ s/4`. The scale ranges are the fifth `a ≤ s/5`, the lower four `a ≤ (2 - 3s)/7`, the four
windows `a ≤ s/4`, the near quarter `a ≤ 11s/40`, the first gap or the upper fifths up to
`E = (9s - 2)/14` (split at `s = 3/7`), and the large minima `a ≥ E`. Truncation
(`T3.scaledPrefixBound_of_pos`) extends the bound to scale zero, and `Row18.scaledPrefixBound_left`
supplies `[2/5, 5/12]`. -/

@[expose] public section

namespace Erdos361.Row18

/-- **Row 18 on `[5/12, 4/9]` along profiles.** On multiples of 210 with `s ∈ [5/12, 4/9]`, a
standing profile of positive scale has `P(s) ≤ s/4`. -/
theorem profile_le_right {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}
    (hP : StandingProfile U S P a) (h210 : ∀ᶠ n in U, 210 ∣ n) (hlo : 5 / 12 ≤ s)
    (hhi : s ≤ 4 / 9) (ha : 0 < a) : P s ≤ s / 4 := by
  rcases le_total a (s / 5) with h₁ | h₁
  · exact profile_le_fifth hP h210 (by linarith) hhi ha h₁
  rcases le_total a ((2 - 3 * s) / 7) with h₂ | h₂
  · exact profile_le_lowerFour hP h210 hlo hhi h₁ h₂
  rcases le_total a (s / 4) with h₃ | h₃
  · exact profile_le_fourWindows hP h210 hlo hhi h₂ h₃
  rcases le_total a (11 * s / 40) with h₄ | h₄
  · exact profile_le_nearQuarter hP h210 hlo hhi h₃ h₄
  rcases le_total a ((9 * s - 2) / 14) with h₅ | h₅
  · rcases le_total s (3 / 7) with hs | hs
    · exact profile_le_firstGap hP h210 hlo hs h₄ h₅
    · exact profile_le_upperFifths hP h210 hs hhi h₄ h₅
  · exact profile_le_large hP h210 hlo hhi h₅

/-- Row 18's bound holds on its full cutoff interval and at every eligible least scale. -/
theorem scaled_all {s : ℝ} (hs₀ : 2 / 5 ≤ s) (hs₁ : s ≤ 4 / 9) :
    ScaledPrefixBound 210 s (s / 4) 0 s := by
  rcases le_total s (5 / 12) with h | h
  · exact scaledPrefixBound_left hs₀ h
  · exact T3.scaledPrefixBound_of_pos (by linarith) fun _ _ _ _ hP hS ha _ hbad =>
      hbad.not_ge (profile_le_right hP (hS.mono fun _ hn => hn.1) h hs₁ ha)

end Erdos361.Row18

namespace Erdos361

/-- The quarter bound on multiples of 210 gives Row 18 of the middle upper-bound table. -/
theorem row18_holds : (⟨210, 2 / 5, 4 / 9, 1 / 4, 0⟩ : MiddleRow).Holds := by
  intro s hs₀ hs₁
  norm_num at hs₀ hs₁ ⊢
  have h := (Row18.scaled_all hs₀ hs₁).middleThreshold le_rfl le_rfl
    (by linarith) (by linarith) (by linarith)
  convert h using 1
  ring

end Erdos361
