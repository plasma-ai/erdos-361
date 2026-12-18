module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.Anchors.A5.Main
import Erdos361.UpperBound.Rows.Row6.FixedEdge
import Erdos361.UpperBound.Rows.Row6.QuarterBridge
import Erdos361.UpperBound.Rows.Row6.Side
import Erdos361.UpperBound.Rows.Row6.ThreeWindows
import Erdos361.UpperBound.Rows.Row6.W33
import Erdos361.UpperBound.Rows.T3.Truncate
import Erdos361.UpperBound.Shared.Scaled
import Mathlib.Tactic.Linarith

/-! # Row 6 from the scales below `16/147`

The built ranges cover `[16/147, 37/84]`: the quarter bridge on `[16/147, 37/336)`, three
windows on `[37/336, 227/1932]`, the fixed edge on `[227/1932, 17/140]`, the side on
`[17/140, 1/8)`, W33 on `[1/8, 17/133]` and anchor A5 above. The case split is made on
profiles, since the quarter bridge range is half-open, and truncation removes the scale `0`. -/

@[expose] public section

namespace Erdos361.Row6

/-- **Row 6 from its low scales.** A profile bound for least members of positive scale below
`16/147` gives the row bound for all scales up to `17/133`. -/
theorem scaled_of_low
    (hlow : ∀ (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a : ℝ),
      StandingProfile U S P a → (∀ᶠ n : ℕ in U, 4620 ∣ n) → 0 < a → a < 16 / 147 →
        P (37 / 84) ≤ 3 / 28) :
    ScaledPrefixBound 4620 (37 / 84) (3 / 28) 0 (17 / 133) := by
  refine (T3.scaledPrefixBound_of_pos (by norm_num) fun U S P a hP hS ha0 _ hex => ?_).mono
    le_rfl le_rfl (by norm_num)
  have hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n := hS.mono fun _ hn => hn.1
  have h420 : ∀ᶠ n : ℕ in U, 420 ∣ n := hclass.mono fun _ hn => (by norm_num : 420 ∣ 4620).trans hn
  have h : P (37 / 84) ≤ 3 / 28 := by
    rcases lt_or_ge a (16 / 147) with h₁ | h₁
    · exact hlow U S P a hP hclass ha0 h₁
    rcases lt_or_ge a (37 / 336) with h₂ | h₂
    · exact profile_le_quarterBridge hP hclass h₁ h₂
    rcases le_or_gt a (227 / 1932) with h₃ | h₃
    · exact profile_le_threeWindowsLow hP hclass h₂ h₃
    rcases le_or_gt a (17 / 140) with h₄ | h₄
    · exact profile_le_fixedEdge hP hclass h₃.le h₄
    rcases lt_or_ge a (1 / 8) with h₅ | h₅
    · exact profile_le_side hP hclass h₄.le h₅
    rcases le_or_gt a (17 / 133) with h₆ | h₆
    · exact profile_le_w33 hP h420 h₅ h₆
    · exact A5.profile_le hP h420 h₆.le
  linarith

end Erdos361.Row6
