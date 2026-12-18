module

public import Erdos361.UpperBound.Rows.Row0.Cover
import Erdos361.UpperBound.Anchors.Trim
import Mathlib.Tactic.NormNum

/-! # Row 0 outside its central scale range

`OuterInputs` collects the bounds on either side of `[11/1000, 2/45]`. The small-scale
family covers `[0, 11/1000]`, G38 and FixedLarge cover `[2/45, 1/10]`, and Trim (anchor A13)
covers the rest on all multiples of six. -/

@[expose] public section

namespace Erdos361.Row0Ranges

/-- The row-0 scale bound at cutoff `7/30` with value `1/30` on `[aLo, aHi]`. -/
abbrev Range (aLo aHi : ℝ) : Prop := ScaledPrefixBound 60060 (7 / 30) (1 / 30) aLo aHi

/-- The bounds on the exterior ranges up to `1/10`. -/
structure OuterInputs : Prop where
  /-- Padding scales. -/
  padding : Range 0 (1 / 250)
  /-- The natural rows. -/
  natural : Range (1 / 250) (7 / 1000)
  /-- The half-bin mesh. -/
  smallMiddle : Range (7 / 1000) (177 / 20000)
  /-- The top of the small-scale family. -/
  smallUpper : Range (177 / 20000) (11 / 1000)
  /-- Ordinary Kneser with physical donors. -/
  g38 : Range (2 / 45) (14091 / 250000)
  /-- The first FixedLarge cells. -/
  fixedLarge : Range (14091 / 250000) (1 / 16)
  /-- The FixedLarge middle cells. -/
  fixedMiddle : Range (1 / 16) (19 / 240)
  /-- The sevenfold quotient bound. -/
  sevenRank : Range (19 / 240) (1 / 12)
  /-- Growing order from a four-full word. -/
  fixedUpper : Range (1 / 12) (1 / 10)

/-- The small-scale family covers every scale up to `11/1000`. -/
theorem left_scaled (h : OuterInputs) : Range 0 (11 / 1000) := by
  apply ScaledPrefixBound.of_cover
  intro a ha₀ ha₁
  rcases le_or_gt a (1 / 250) with h₁ | h₁
  · exact ⟨_, _, ha₀, h₁, h.padding⟩
  rcases le_or_gt a (7 / 1000) with h₂ | h₂
  · exact ⟨_, _, h₁.le, h₂, h.natural⟩
  rcases le_or_gt a (177 / 20000) with h₃ | h₃
  · exact ⟨_, _, h₂.le, h₃, h.smallMiddle⟩
  · exact ⟨_, _, h₃.le, ha₁, h.smallUpper⟩

/-- G38, FixedLarge and Trim cover every scale from `2/45` to the cutoff. -/
theorem right_scaled (h : OuterInputs) : Range (2 / 45) (7 / 30) := by
  apply ScaledPrefixBound.of_cover
  intro a ha₀ ha₁
  rcases le_or_gt a (14091 / 250000) with h₁ | h₁
  · exact ⟨_, _, ha₀, h₁, h.g38⟩
  rcases le_or_gt a (1 / 16) with h₂ | h₂
  · exact ⟨_, _, h₁.le, h₂, h.fixedLarge⟩
  rcases le_or_gt a (19 / 240) with h₃ | h₃
  · exact ⟨_, _, h₂.le, h₃, h.fixedMiddle⟩
  rcases le_or_gt a (1 / 12) with h₄ | h₄
  · exact ⟨_, _, h₃.le, h₄, h.sevenRank⟩
  rcases le_or_gt a (1 / 10) with h₅ | h₅
  · exact ⟨_, _, h₄.le, h₅, h.fixedUpper⟩
  · exact ⟨_, _, h₅.le, ha₁, (Anchors.trim (7 / 30)).restrict (by norm_num)⟩

/-- **Row 0.** The central range and the outer ranges give the point row at `7/30`. -/
theorem holds (hcentral : Range (11 / 1000) (2 / 45)) (h : OuterInputs) :
    (⟨60060, 7 / 30, 7 / 30, 0, 1 / 30⟩ : MiddleRow).Holds :=
  Row0.holds_of_scale_ranges (left_scaled h) hcentral (right_scaled h)

end Erdos361.Row0Ranges
