module

public import Erdos361.UpperBound.Rows.Row0Ranges.G38Cover
public import Erdos361.UpperBound.Rows.Row0Ranges.Main
public import Erdos361.UpperBound.Rows.Row0Ranges.FixedLargeLower
public import Erdos361.UpperBound.Rows.Row0Ranges.FixedLargeUpper
public import Erdos361.UpperBound.Rows.Row0Ranges.FixedMiddleFinal
import Erdos361.UpperBound.Rows.Row0.OrdinaryJoin
import Erdos361.UpperBound.Rows.Row0.OrdinaryLower
import Erdos361.UpperBound.Rows.Row0.OrdinaryMiddle

/-! # Row 0 from the central and exterior scale ranges -/

@[expose] public section

open Filter

namespace Erdos361.Row0

open Row0Ranges (Range)

/-- Four ordinary ranges cover every central scale. -/
theorem central_scaled_of_open_ranges
    (hlower : Range (11 / 1000) (1 / 42))
    (hmiddle : Range (27 / 1000) (1 / 24)) :
    Range (11 / 1000) (2 / 45) := by
  apply ScaledPrefixBound.of_cover
  intro a ha₀ ha₁
  rcases le_or_gt a (1 / 42) with h₁ | h₁
  · exact ⟨_, _, ha₀, h₁, hlower⟩
  rcases le_or_gt a (27 / 1000) with h₂ | h₂
  · exact ⟨_, _, h₁.le, h₂, ordinaryBridge⟩
  rcases le_or_gt a (1 / 24) with h₃ | h₃
  · exact ⟨_, _, h₂.le, h₃, hmiddle⟩
  · exact ⟨_, _, h₃.le, ha₁, ordinaryUpper⟩

/-- The ordinary lower and middle ranges together with the upper exterior give the point row. -/
theorem holds_of_open_ranges
    (hlower : Range (11 / 1000) (1 / 42))
    (hmiddle : Range (27 / 1000) (1 / 24)) (houter : Row0Ranges.OpenInputs) :
    (⟨60060, 7 / 30, 7 / 30, 0, 1 / 30⟩ : MiddleRow).Holds :=
  Row0Ranges.holds_of_central (central_scaled_of_open_ranges hlower hmiddle) houter

/-- The ordinary cells close the central scales. -/
theorem central_scaled : Range (11 / 1000) (2 / 45) :=
  central_scaled_of_open_ranges ordinaryLower ordinaryMiddle

/-- The central bound reduces the point row to three upper exterior ranges. -/
theorem holds_of_exterior (h : Row0Ranges.OpenInputs) :
    (⟨60060, 7 / 30, 7 / 30, 0, 1 / 30⟩ : MiddleRow).Holds :=
  Row0Ranges.holds_of_central central_scaled h

/-- The exterior ranges together with the typed middle cells give the point row. -/
theorem holds_of_exterior_cases (g38 : Range (2 / 45) (14091 / 250000))
    (fixedLarge : Range (14091 / 250000) (1 / 16)) (middle : Row0Ranges.FixedMiddleRemainder) :
    (⟨60060, 7 / 30, 7 / 30, 0, 1 / 30⟩ : MiddleRow).Holds :=
  holds_of_exterior ⟨g38, fixedLarge, Row0Ranges.fixedMiddle_of_remainder middle⟩

/-- With the middle bound, it suffices to cover the two adjacent ranges below one sixteenth. -/
theorem holds_of_upper_ranges (g38 : Range (2 / 45) (14091 / 250000))
    (fixedLarge : Range (14091 / 250000) (1 / 16)) :
    (⟨60060, 7 / 30, 7 / 30, 0, 1 / 30⟩ : MiddleRow).Holds :=
  holds_of_exterior ⟨g38, fixedLarge, Row0Ranges.fixedMiddle_scaled⟩

/-- Combining G38 and the four-window bound with the three-window bound gives the point row. -/
theorem holds_of_two_exterior (g38 : Range (2 / 45) (14091 / 250000))
    (fixedLarge : Range (14091 / 250000) (7 / 120)) :
    (⟨60060, 7 / 30, 7 / 30, 0, 1 / 30⟩ : MiddleRow).Holds := by
  apply holds_of_upper_ranges g38
  apply ScaledPrefixBound.of_cover
  intro a hlo hhi
  rcases le_or_gt a (7 / 120) with h | h
  · exact ⟨_, _, hlo, h, fixedLarge⟩
  · exact ⟨_, _, h.le, hhi, Row0Ranges.fixedLarge_three_windows_scaled⟩

/-- The upper exterior from 7/125 is covered by the four-window donor cells. -/
theorem holds_of_g38 (g38 : Range (2 / 45) (7 / 125)) :
    (⟨60060, 7 / 30, 7 / 30, 0, 1 / 30⟩ : MiddleRow).Holds := by
  apply holds_of_two_exterior
  · apply ScaledPrefixBound.of_cover
    intro a hlo hhi
    rcases le_or_gt a (7 / 125) with h | h
    · exact ⟨_, _, hlo, h, g38⟩
    · exact ⟨_, _, h.le, by linarith, Row0Ranges.fixedLarge_four_windows_scaled⟩
  · exact Row0Ranges.fixedLarge_four_windows_scaled.mono le_rfl (by norm_num) le_rfl

/-- Row zero holds on all multiples of 60060 at the fixed cutoff 7/30. -/
theorem holds : (⟨60060, 7 / 30, 7 / 30, 0, 1 / 30⟩ : MiddleRow).Holds :=
  holds_of_g38 Row0Ranges.g38_scaled

end Erdos361.Row0
