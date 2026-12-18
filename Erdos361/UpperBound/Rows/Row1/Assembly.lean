module

public import Erdos361.UpperBound.MiddleGluing
public import Erdos361.UpperBound.Shared.Scaled
public import Erdos361.UpperBound.Rows.Row1.MiddleReplay
import Erdos361.UpperBound.Rows.Row1.Donor
import Erdos361.UpperBound.Rows.Row1.FourWindows
import Erdos361.UpperBound.Rows.Row1.Large
import Erdos361.UpperBound.Rows.Row1.LargeMinima
import Erdos361.UpperBound.Rows.Row1.RampDonor
import Erdos361.UpperBound.Rows.Row1.QuarterPairReplay
import Erdos361.UpperBound.Rows.Row1.MiddleWindows
import Erdos361.UpperBound.Rows.Row1.TwoDonors
import Erdos361.UpperBound.Rows.Row1.Vanishing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Combining the scale ranges for middle row 1 -/

@[expose] public section

namespace Erdos361.Row1

/-- The four terminal ranges cover scales from `67/770` through the cutoff. -/
theorem scaled_high : ScaledPrefixBound 420 (79 / 280) (1 / 20) (67 / 770) (79 / 280) := by
  apply ScaledPrefixBound.of_cover
  intro a hlo hhi
  rcases le_or_gt a (22 / 245) with h | h
  · exact ⟨67 / 770, 22 / 245, hlo, h, scaled_donor_extended⟩
  rcases le_or_gt a (1 / 10) with h' | h'
  · exact ⟨22 / 245, 1 / 10, h.le, h', scaled_large⟩
  rcases le_or_gt a (4 / 35) with h'' | h''
  · exact ⟨1 / 10, 4 / 35, h'.le, h'', scaled_twoDonors⟩
  · exact ⟨4 / 35, 79 / 280, h''.le, hhi, scaled_largeMinima⟩

/-- The step-three receiver comparison extends the upper assembly. -/
theorem scaled_high_receivers : ScaledPrefixBound 420 (79 / 280) (1 / 20) (33 / 400) (79 / 280) := by
  apply ScaledPrefixBound.of_cover
  intro a hlo hhi
  rcases le_or_gt a (22 / 245) with h | h
  · exact ⟨33 / 400, 22 / 245, hlo, h, scaled_donor_receivers⟩
  · exact ⟨67 / 770, 79 / 280, by linarith, hhi, scaled_high⟩

/-- The bound through `33/400` together with the upper ranges gives the point bound at `79/280`. -/
theorem holds_of_low_receivers (hlow : ScaledPrefixBound 420 (79 / 280) (1 / 20) 0 (33 / 400)) :
    (⟨420, 79 / 280, 79 / 280, 0, 1 / 20⟩ : MiddleRow).Holds := by
  have hscaled : ScaledPrefixBound 420 (79 / 280) (1 / 20) 0 (79 / 280) := by
    apply ScaledPrefixBound.of_cover
    intro a h0 hhi
    rcases le_or_gt a (33 / 400) with h | h
    · exact ⟨0, 33 / 400, h0, h, hlow⟩
    · exact ⟨33 / 400, 79 / 280, h.le, hhi, scaled_high_receivers⟩
  apply (middleRow_point_iff _ _ _).mpr
  simpa using hscaled.middleThreshold le_rfl le_rfl (by norm_num) (by norm_num) (by norm_num)

/-- The vanishing and upper ranges leave only the middle scales for the point bound. -/
theorem holds_of_middle (hmiddle : ScaledPrefixBound 420 (79 / 280) (1 / 20) (1 / 168) (33 / 400)) :
    (⟨420, 79 / 280, 79 / 280, 0, 1 / 20⟩ : MiddleRow).Holds := by
  apply holds_of_low_receivers
  apply ScaledPrefixBound.of_cover
  intro a h0 hhi
  rcases le_or_gt a (1 / 168) with h | h
  · exact ⟨0, 1 / 168, h0, h, scaled_vanishing⟩
  · exact ⟨1 / 168, 33 / 400, h.le, hhi, hmiddle⟩

/-- The middle bound reduces to the interval `[31/5040, 59/1000]`. -/
theorem holds_of_small_middle (hsmall : ScaledPrefixBound 420 (79 / 280) (1 / 20) (31 / 5040) (59 / 1000)) :
    (⟨420, 79 / 280, 79 / 280, 0, 1 / 20⟩ : MiddleRow).Holds := by
  apply holds_of_middle
  apply ScaledPrefixBound.of_cover
  intro a hlo hhi
  rcases le_or_gt a (31 / 5040) with hext | hext
  · exact ⟨1 / 168, 31 / 5040, hlo, hext, scaled_vanishing_extension⟩
  rcases le_or_gt a (59 / 1000) with h | h
  · exact ⟨31 / 5040, 59 / 1000, hext.le, h, hsmall⟩
  rcases le_or_gt a (9 / 140) with h' | h'
  · exact ⟨59 / 1000, 9 / 140, h.le, h', scaled_four_windows⟩
  · exact ⟨9 / 140, 33 / 400, h'.le, hhi, scaled_ramp_donor⟩

/-- The two phase caps and the middle bound give the point bound. -/
theorem holds_of_phase_caps (hquarter : QuarterPairPhaseCap) (htriple : TopTriplePhaseCap)
    (hmiddle : ScaledPrefixBound 420 (79 / 280) (1 / 20) shortEnd (59 / 1000)) :
    (⟨420, 79 / 280, 79 / 280, 0, 1 / 20⟩ : MiddleRow).Holds := by
  apply holds_of_small_middle
  apply ScaledPrefixBound.of_cover
  intro a hlo hhi
  rcases le_or_gt a earlyEnd with he | he
  · exact ⟨31 / 5040, earlyEnd, hlo, he, scaled_early_of_quarter_cap hquarter⟩
  rcases le_or_gt a shortEnd with hs | hs
  · exact ⟨earlyEnd, shortEnd, he.le, hs, scaled_short_of_phase_caps hquarter htriple⟩
  · exact ⟨shortEnd, 59 / 1000, hs.le, hhi, hmiddle⟩

/-- The selected physical rows supply the middle bound. -/
theorem holds_of_selected_rows (hquarter : QuarterPairPhaseCap) (htriple : TopTriplePhaseCap)
    (hmiddle : SelectedMiddleRows) :
    (⟨420, 79 / 280, 79 / 280, 0, 1 / 20⟩ : MiddleRow).Holds :=
  holds_of_phase_caps hquarter htriple (scaled_middle_of_selected_rows hmiddle)

/-- Apply the top triple cap to reduce to the quarter-pair cap and the selected rows. -/
theorem holds_of_quarter_and_selected_rows (hquarter : QuarterPairPhaseCap)
    (hmiddle : SelectedMiddleRows) :
    (⟨420, 79 / 280, 79 / 280, 0, 1 / 20⟩ : MiddleRow).Holds :=
  holds_of_selected_rows hquarter topTriplePhaseCap hmiddle

/-- Row 1 holds across the complete scale range. -/
theorem holds : (⟨420, 79 / 280, 79 / 280, 0, 1 / 20⟩ : MiddleRow).Holds :=
  holds_of_quarter_and_selected_rows quarterPairPhaseCap (selectedMiddleRows quarterPairPhaseCap)

/-- A lower bound through the period exclusion crossover also suffices. -/
theorem holds_of_low (hlow : ScaledPrefixBound 420 (79 / 280) (1 / 20) 0 (67 / 770)) :
    (⟨420, 79 / 280, 79 / 280, 0, 1 / 20⟩ : MiddleRow).Holds :=
  holds_of_low_receivers (hlow.mono le_rfl le_rfl (by norm_num))

end Erdos361.Row1
