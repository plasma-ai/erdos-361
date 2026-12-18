module

public import Erdos361.UpperBound.MiddleGluing
public import Erdos361.UpperBound.Shared.Statements
import Erdos361.UpperBound.Anchors.A2.Main
import Erdos361.UpperBound.Anchors.A3.Bound
import Erdos361.UpperBound.Shared.Scaled
import Mathlib.Tactic.NormNum

/-! # Combining the scale ranges of middle row 4

Row 4 is `P(23/60) ≤ 1/12` on multiples of `4620`. Its least scales split into five ranges:
the tiny range `[0, 1/285]`, the small range `[1/285, 1/24]`, anchor A2 on `[1/24, 1/10]`, the
large range `[1/10, 29/215]`, and anchor A3 from `29/215`. A2 and A3 are proved; the other
three ranges enter as hypotheses. -/

@[expose] public section

namespace Erdos361.Row4

/-- The five ranges cover every least scale up to the cutoff. -/
theorem scaledPrefixBound_of_ranges
    (htiny : ScaledPrefixBound 4620 (23 / 60) (1 / 12) 0 (1 / 285))
    (hsmall : ScaledPrefixBound 4620 (23 / 60) (1 / 12) (1 / 285) (1 / 24))
    (hlarge : ScaledPrefixBound 4620 (23 / 60) (1 / 12) (1 / 10) (29 / 215)) :
    ScaledPrefixBound 4620 (23 / 60) (1 / 12) 0 (23 / 60) := by
  apply ScaledPrefixBound.of_cover
  intro a ha hs
  rcases le_or_gt a (1 / 285) with h₁ | h₁
  · exact ⟨0, 1 / 285, ha, h₁, htiny⟩
  rcases le_or_gt a (1 / 24) with h₂ | h₂
  · exact ⟨1 / 285, 1 / 24, h₁.le, h₂, hsmall⟩
  rcases le_or_gt a (1 / 10) with h₃ | h₃
  · exact ⟨1 / 24, 1 / 10, h₂.le, h₃, A2.scaledPrefixBound.restrict (by norm_num)⟩
  rcases le_or_gt a (29 / 215) with h₄ | h₄
  · exact ⟨1 / 10, 29 / 215, h₃.le, h₄, hlarge⟩
  · refine ⟨29 / 215, 23 / 60, h₄.le, hs, ?_⟩
    exact ((A3.scaledPrefixBound (23 / 60) (23 / 60)).restrict (by norm_num)).mono
      (by norm_num) le_rfl le_rfl

/-- **Middle row 4** from its tiny, small and large ranges. -/
theorem holds_of_ranges
    (htiny : ScaledPrefixBound 4620 (23 / 60) (1 / 12) 0 (1 / 285))
    (hsmall : ScaledPrefixBound 4620 (23 / 60) (1 / 12) (1 / 285) (1 / 24))
    (hlarge : ScaledPrefixBound 4620 (23 / 60) (1 / 12) (1 / 10) (29 / 215)) :
    (⟨4620, 23 / 60, 23 / 60, 0, 1 / 12⟩ : MiddleRow).Holds := by
  apply (middleRow_point_iff _ _ _).mpr
  have hbound := (scaledPrefixBound_of_ranges htiny hsmall hlarge).middleThreshold le_rfl le_rfl
    (by norm_num) (by norm_num) (by norm_num)
  simpa using hbound

end Erdos361.Row4
