module

public import Erdos361.Exact.OuterLowResidualSixChecks
import all Erdos361.UpperBound.Outer.LowBands.Band6TerminalCover
import Erdos361.Certificates.BandsCoupled.CellSound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # A uniform strict bound on the plain and terminal intervals of band six -/

@[expose] public section

namespace Erdos361.Reciprocal

open Certificates Certificates.LowBandsResidual
open Certificates.BandsScalar (real le_real)
open Certificates.BandsCoupled (lt_real real_add real_nsmul real_tsub)

namespace SixCells

private theorem plain_le {c : Band6TerminalCell} {fixed : Bool} {a : ℝ} {mass : ℕ → ℝ}
    (hc : c.check = true) (hs : (band6FrozenRowSum c fixed).le budget = true)
    (ha : 0 < a) (hlo : real c.lo < a) (hhi : a ≤ real c.hi)
    (hm : ScalarRowModel 6 a residualSmall6 residualLarge6 (real (band6TopCap fixed))
      (real (band6StripCap fixed)) mass) :
    ∑ i ∈ Finset.range ⌊bandJoin 6 / a⌋₊, mass i ≤ 1 / 56 - 1 / 1000000000 := by
  rw [band6Terminal_floor hc ha hlo hhi, ← real_budget]
  have hrow (i : ℕ) (hi : i < c.rows) := band6_frozen_row_le hc ha hlo hhi hm hi
  exact (band6FrozenRowSum_sound hrow).trans (le_real hs)

private theorem terminal_le {c : Band6TerminalCell} {fixed : Bool}
    {b : Band6TerminalBranch} {a : ℝ} {D : ℕ} {mass : ℕ → ℝ}
    (hc : c.check = true) (hs : strictCheck fixed c b = true)
    (ha : 0 < a) (hlo : real c.lo < a) (hhi : a ≤ real c.hi)
    (hnonneg : ∀ i, 0 ≤ mass i)
    (hm : ScalarRowModel 6 a residualSmall6 residualLarge6 (real (band6TopCap fixed))
      (real (band6StripCap fixed)) mass)
    (hmodel : ScalarTerminalMixedRows 6 420 32 D a mass) :
    ∑ j ∈ Finset.range ⌊bandJoin 6 / a⌋₊, mass j ≤ 1 / 56 - 1 / 1000000000 := by
  cases b with
  | plain _ => exact plain_le hc hs ha hlo hhi hm
  | donor => contradiction
  | word i r h _ _ _ large small =>
    have hfloor := band6Terminal_floor hc ha hlo hhi
    simp only [strictCheck, Bool.and_eq_true, Nat.blt_eq] at hs
    obtain ⟨⟨⟨hi, hword⟩, hcost⟩, hclose⟩ := hs
    have ⟨hr, hh, hw⟩ : 0 < r ∧ 0 < h ∧ 0 < real c.width := by
      simp only [terminalWordOK, Bool.and_eq_true] at hclose
      exact ⟨(positive_coefficient hclose.1.1).1, (positive_coefficient hclose.1.2).1,
        (positive_coefficient hclose.1.2).2⟩
    have hcheck := lt_real hword
    simp only [real_add, real_nsmul, real_tsub, real_band6_join] at hcheck
    rw [show real (NQ.ofNat 1) = 1 by norm_num [real, NQ.val_ofNat]] at hcheck
    have hheight (j : ℕ) : bandJoin 6 - j * a ≤ max (bandJoin 6 - j * real c.lo) 0 :=
      (sub_le_sub_left (mul_le_mul_of_nonneg_left hlo.le (by positivity)) _).trans (le_max_left _ _)
    have hbudget :
        (r : ℝ) * (bandJoin 6 - i * a) + h * (bandJoin 6 - (c.rows - 1 : ℕ) * a) < 1 + a :=
      ((add_le_add (mul_le_mul_of_nonneg_left (hheight i) (by positivity))
        (mul_le_mul_of_nonneg_left (hheight (c.rows - 1)) (by positivity))).trans_lt hcheck).trans_le
          (by linarith only [hlo])
    have hwidth : bandJoin 6 - ⌊bandJoin 6 / a⌋₊ * a ≤ real c.width := by
      rw [hfloor, Band6TerminalCell.width, real_tsub, real_band6_join, real_nsmul]
      exact hheight c.rows
    have hi' : i < ⌊bandJoin 6 / a⌋₊ - 1 := by rw [hfloor]; omega
    have hbudgets := hmodel.word_le_frozen (i := i) (r := r) (u := h)
      ha hhi hw hwidth hi' hr hh (by rwa [hfloor]) (fun d j j' hd _ hdm hj hj' hrank => by
        have hd₂ : 2 ≤ d := by
          by_contra! hn
          have h1 : d = 1 := by omega
          exact hdm (h1.symm ▸ one_dvd 420)
        exact terminalCostsOK_sound hcost (by decide) hr hh hd₂ hdm hj hj'
          (by simpa only [terminalEvenSaving_eq] using hrank))
    have hrow (j : ℕ) (hj : j < c.rows) := band6_frozen_row_le hc ha hlo hhi hm hj
    have hcell := terminalWordOK_sound hclose (hnonneg i) (hnonneg (c.rows - 1))
      (hrow i (by omega)) (hrow (c.rows - 1) (by omega))
      (band6FrozenOtherSum_sound (earlier := i) hrow)
      (by simpa only [hfloor, mul_div_assoc, mul_assoc] using hbudgets)
    have hlast : c.rows - 1 ∈ Finset.range c.rows := Finset.mem_range.mpr (by omega)
    have herase : (Finset.range c.rows).erase (c.rows - 1) = Finset.range (c.rows - 1) := by
      ext j
      simp only [Finset.mem_erase, Finset.mem_range]
      omega
    have hie : i ∈ Finset.range (c.rows - 1) := Finset.mem_range.mpr (by omega)
    have hsum₁ := (Finset.range c.rows).sum_erase_add mass hlast
    have hsum₂ := (Finset.range (c.rows - 1)).sum_erase_add mass hie
    rw [herase] at hsum₁
    rw [hfloor, ← real_budget]
    linarith only [hcell, hsum₁, hsum₂]

end SixCells

/-- The fixed top closes both donor intervals using just the ordinary row caps. -/
theorem outer_low_six_fixed_donor {c : Band6TerminalCell} (hc : c ∈ band6DonorCells)
    {a : ℝ} {mass : ℕ → ℝ} (ha : 0 < a) (hlo : real c.lo < a) (hhi : a ≤ real c.hi)
    (hm : ScalarRowModel 6 a residualSmall6 residualLarge6 (real (band6TopCap true))
      (real (band6StripCap true)) mass) :
    ∑ i ∈ Finset.range ⌊bandJoin 6 / a⌋₊, mass i ≤ 1 / 56 - 1 / 1000000000 := by
  have hok := List.all_eq_true.mp SixCells.donor_ok c hc
  simp only [Bool.and_eq_true] at hok
  exact SixCells.plain_le hok.1 hok.2 ha hlo hhi hm

/-- The positive partition leaves only the separate pair and donor intervals. -/
theorem outer_low_six_positive {a : ℝ} {D : ℕ} {mass : ℕ → ℝ} {fixed : Bool}
    (ha : 9 / 7168 < a) (ha' : a ≤ 1 / 10) (hnonneg : ∀ i, 0 ≤ mass i)
    (hm : ScalarRowModel 6 a residualSmall6 residualLarge6 (real (band6TopCap fixed))
      (real (band6StripCap fixed)) mass)
    (hmodel : ScalarTerminalMixedRows 6 420 32 D a mass)
    (hremaining : ∀ c ∈ band6RemainingIntervals, real c.1 < a → a ≤ real c.2 →
      ∑ j ∈ Finset.range ⌊bandJoin 6 / a⌋₊, mass j ≤ 1 / 56 - 1 / 1000000000) :
    ∑ j ∈ Finset.range ⌊bandJoin 6 / a⌋₊, mass j ≤ 1 / 56 - 1 / 1000000000 := by
  have ha0 : 0 < a := (by norm_num : (0 : ℝ) < 9 / 7168).trans ha
  rcases band6_positiveScale_cases ha ha' with ⟨c, hc, hlo, hhi⟩ | ⟨c, hc, hlo, hhi⟩ |
    ⟨c, hc, hlo, hhi⟩
  · exact SixCells.plain_le (band6PlainCells_geometry hc) (SixCells.plain_check hc fixed)
      ha0 hlo hhi hm
  · obtain ⟨d, hd, hdl, hdh, hcheck⟩ := SixCells.terminal_cover hc fixed hlo hhi
    exact SixCells.terminal_le hd hcheck ha0 hdl hdh hnonneg hm hmodel
  exact hremaining c hc hlo hhi

end Erdos361.Reciprocal
