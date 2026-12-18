module

public import Erdos361.Certificates.LowBandsResidual.Band6PairCells
public import Erdos361.UpperBound.Outer.LowBands.Band6PositiveCover
public import Erdos361.UpperBound.Outer.LowBands.Band6FixedDonorCover
import Mathlib.Tactic.NormNum

/-! # Reduction of the band-six positive scales to the diverging donor cases -/

@[expose] public section

namespace Erdos361

open Certificates Certificates.LowBandsResidual
open Certificates.BandsScalar (real le_real)

private def band6RemainingCovered (fixed : Bool) (cell : NQ × NQ) : Bool :=
  band6DonorCells.any (fun c => c.lo.le cell.1 && cell.2.le c.hi) ||
    (band6PairCells fixed).any (fun c => c.cell.lo.le cell.1 &&
      (cell.2.le c.cell.hi || (band6PairCells fixed).any (fun e =>
        e.cell.lo.le c.cell.hi && cell.2.le e.cell.hi)))

set_option maxRecDepth 10000 in
private theorem band6RemainingCovered_checked (fixed : Bool) :
    band6RemainingIntervals.all (band6RemainingCovered fixed) = true := by
  cases fixed <;> decide +kernel

/-- Each remaining source interval lies in one donor interval or in one
or two verified pair intervals for the selected top branch. -/
theorem band6_remainingScale_cases {cell : NQ × NQ} (hc : cell ∈ band6RemainingIntervals)
    (fixed : Bool) {a : ℝ} (hlo : real cell.1 < a) (hhi : a ≤ real cell.2) :
    (∃ c ∈ band6DonorCells, real c.lo < a ∧ a ≤ real c.hi) ∨
      (∃ c ∈ band6PairCells fixed, real c.cell.lo < a ∧ a ≤ real c.cell.hi) := by
  have h := List.all_eq_true.mp (band6RemainingCovered_checked fixed) cell hc
  simp only [band6RemainingCovered, Bool.or_eq_true] at h
  rcases h with hdonor | hpair
  · obtain ⟨c, hc, h⟩ := List.any_eq_true.mp hdonor
    simp only [Bool.and_eq_true] at h
    exact Or.inl ⟨c, hc, (le_real h.1).trans_lt hlo, hhi.trans (le_real h.2)⟩
  · obtain ⟨c, hc, h⟩ := List.any_eq_true.mp hpair
    simp only [Bool.and_eq_true, Bool.or_eq_true] at h
    refine Or.inr ?_
    rcases le_or_gt a (real c.cell.hi) with ha | ha
    · exact ⟨c, hc, (le_real h.1).trans_lt hlo, ha⟩
    · rcases h.2 with hlast | hnext
      · exact False.elim (ha.not_ge (hhi.trans (le_real hlast)))
      · obtain ⟨e, he, h⟩ := List.any_eq_true.mp hnext
        simp only [Bool.and_eq_true] at h
        exact ⟨e, he, (le_real h.1).trans_lt ha, hhi.trans (le_real h.2)⟩

/-- The only positive-scale cases beyond the checked row covers are the two
donor intervals with a diverging top quotient. -/
theorem band6_positive_rows_le_of_donor {a : ℝ} {D : ℕ} {mass : ℕ → ℝ} {fixed : Bool}
    (ha : 9 / 7168 < a) (ha' : a ≤ 1 / 10) (hnonneg : ∀ i, 0 ≤ mass i)
    (hm : ScalarRowModel 6 a residualSmall6 residualLarge6 (real (band6TopCap fixed))
      (real (band6StripCap fixed)) mass)
    (hterminal : ScalarTerminalMixedRows 6 420 32 D a mass)
    (hmixed : ScalarMixedRows 6 420 32 a mass)
    (hdonor : fixed = false → ∀ c ∈ band6DonorCells, real c.lo < a → a ≤ real c.hi →
      ∑ j ∈ Finset.range ⌊bandJoin 6 / a⌋₊, mass j ≤ 1 / 56) :
    ∑ j ∈ Finset.range ⌊bandJoin 6 / a⌋₊, mass j ≤ 1 / 56 := by
  have ha0 : 0 < a := (by norm_num : (0 : ℝ) < 9 / 7168).trans ha
  refine band6_positive_rows_le ha ha' hnonneg hm hterminal ?_
  intro cell hc hlo hhi
  rcases band6_remainingScale_cases hc fixed hlo hhi with ⟨c, hc, hlo, hhi⟩ | ⟨c, hc, hlo, hhi⟩
  · cases fixed
    · exact hdonor rfl c hc hlo hhi
    · exact band6_fixed_donor_rows_le hc ha0 hlo hhi hm
  · have h := band6PairCells_cover fixed hc ha0 hlo hhi hnonneg hm hmixed
    norm_num [bandBaseline] at h
    exact h

end Erdos361
