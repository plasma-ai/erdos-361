module

public import Erdos361.UpperBound.MiddleGluing
public import Erdos361.UpperBound.MiddleNecessity
public import Erdos361.UpperBound.MiddleTwelve
import Mathlib.Tactic.Linarith

/-! # Equivalence of the middle profile and its finite list of upper bounds -/

@[expose] public section

namespace Erdos361

/-- The table formula implies each of the seven point and twenty affine bounds. -/
theorem middleRows_of_middleLeadingTerm (h : MiddleLeadingTerm) {r : MiddleRow}
    (hr : r ∈ middleRows) : r.Holds := by
  intro s hl hu ε he
  have hends := middleRows_endpoints hr
  have hlo : (1/5 : ℝ) ≤ r.lo := by
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hends.1
  have hhi : (r.hi : ℝ) ≤ 1/2 := by
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hends.2.2
  have hscore : middleCoefficient r.divisor s ≤ r.slope * s + r.bias := by
    apply middleCoefficient_le_of_scores
    exact fun d hd hav => middle_row_score_le hr hl hu hd hav
  obtain ⟨N, hN⟩ := h s (hlo.trans hl) (hu.trans hhi) ε he
  refine ⟨N, fun n hn hdvd => ?_⟩
  have htable := (middleCoefficient_antitone_dvd hdvd s).trans hscore
  have hbound := (abs_le.mp (hN n hn)).2
  linarith

theorem middleLeadingTerm_iff_rows : MiddleLeadingTerm ↔ ∀ r ∈ middleRows, r.Holds :=
  ⟨fun h _ hr => middleRows_of_middleLeadingTerm h hr, middleLeadingTerm_of_rows⟩

theorem middleLeadingTerm_iff_additionalRows :
    MiddleLeadingTerm ↔ ∀ r ∈ middleAdditionalRows, r.Holds := by
  constructor
  · intro h r hr
    exact middleRows_of_middleLeadingTerm h (List.mem_filter.mp hr).1
  · exact middleLeadingTerm_of_additionalRows

/-- The additional affine row proved by the sharp submonoid conductor estimate. -/
def middleTwelveRow : MiddleRow := ⟨12, 1/4, 1/3, 2/5, -1/20⟩

theorem middleTwelveRow_holds : middleTwelveRow.Holds := by
  intro s hl hu
  norm_num [middleTwelveRow] at hl hu ⊢
  have h := middleThreshold_twelve_affine hl hu
  convert h using 1
  ring

/-- The finite list after removing four inverse estimates and the sharp affine twelve estimate. -/
def middleRowsAfterFive : List MiddleRow := middleAdditionalRows.filter (· ≠ middleTwelveRow)

theorem middleRowsAfterFive_length : middleRowsAfterFive.length = 22 := by decide +kernel

/-- Twenty-two upper estimates are jointly equivalent to the full thirteen-score middle law. -/
theorem middleLeadingTerm_iff_rowsAfterFive :
    MiddleLeadingTerm ↔ ∀ r ∈ middleRowsAfterFive, r.Holds := by
  rw [middleLeadingTerm_iff_additionalRows]
  constructor
  · intro h r hr
    exact h _ (List.mem_filter.mp hr).1
  · intro h r hr
    by_cases ht : r = middleTwelveRow
    · exact ht ▸ middleTwelveRow_holds
    · exact h _ (List.mem_filter.mpr ⟨hr, by simpa using ht⟩)

end Erdos361
