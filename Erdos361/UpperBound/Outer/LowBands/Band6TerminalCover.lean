module

public import Erdos361.Certificates.LowBandsResidual.Band6TerminalData
public import Erdos361.UpperBound.Outer.LowBands.TerminalMixedRows
import Erdos361.Certificates.BandsCoupled.CellSound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Applying the band-six terminal certificates to the physical row model -/

@[expose] public section

namespace Erdos361

open Certificates Certificates.LowBandsResidual
open Certificates.BandsScalar (real le_real)
open Certificates.BandsCoupled (lt_real real_add real_divNat real_nsmul real_tsub)

private theorem real_band6_join : real (NQ.ofFrac 9 56) = bandJoin 6 := by
  norm_num [real, NQ.val_ofFrac, bandJoin, bandBaseline]

private theorem positive_coefficient {k : ℕ} {q : NQ}
    (h : (NQ.ofNat 0).lt ((NQ.ofNat k).div q) = true) : 0 < k ∧ 0 < real q := by
  have hpos : (0 : ℝ) < (k : ℝ) / real q := by
    simpa only [real, NQ.val_ofNat, NQ.val_div, Rat.cast_div, Rat.cast_natCast, Rat.cast_zero,
      Nat.cast_zero] using
      lt_real h
  rcases div_pos_iff.mp hpos with hpos | hneg
  · exact ⟨Nat.cast_pos.mp hpos.1, hpos.2⟩
  · exact ((Nat.cast_nonneg k).not_gt hneg.1).elim

/-- The row count of a checked cell agrees with the physical row count on
its left-open, right-closed interval. -/
theorem band6Terminal_floor {c : Band6TerminalCell} (hc : c.check = true)
    {a : ℝ} (ha : 0 < a) (hlo : real c.lo < a) (hhi : a ≤ real c.hi) :
    ⌊bandJoin 6 / a⌋₊ = c.rows := by
  simp only [Band6TerminalCell.check, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨_, hlow⟩, hhigh⟩, _⟩, _⟩ := hc
  have hlowR := le_real hlow
  rw [real_divNat, real_band6_join] at hlowR
  have hhighR := le_real hhigh
  rw [real_nsmul, real_band6_join] at hhighR
  rw [Nat.floor_eq_iff (by unfold bandJoin bandBaseline; positivity)]
  refine ⟨(le_div_iff₀ ha).mpr ((mul_le_mul_of_nonneg_left hhi (by positivity)).trans hhighR),
    (div_lt_iff₀ ha).mpr ?_⟩
  have h := (div_lt_iff₀ (by positivity)).mp (hlowR.trans_lt hlo)
  push_cast at h
  linarith only [h, mul_comm a ((c.rows : ℝ) + 1)]

/-- On a terminal word leaf, the physical model supplies the word budget
alternatives. The hypotheses on the individual masses are the frozen box caps
of the selected branch. -/
theorem band6Terminal_word_sum_le {c : Band6TerminalCell} (hc : c ∈ band6TerminalCells)
    {i r h D : ℕ} {rest L R large small : NQ}
    (hbranch : let word := Band6TerminalBranch.word i r h rest L R large small
      word = c.diverging ∨ word = c.fixed)
    {a : ℝ} {mass : ℕ → ℝ} (ha : 0 < a) (hlo : real c.lo < a) (hhi : a ≤ real c.hi)
    (hmodel : ScalarTerminalMixedRows 6 420 32 D a mass)
    (hnonneg : ∀ j, 0 ≤ mass j)
    (hX : mass i ≤ real L) (hY : mass (c.rows - 1) ≤ real R)
    (hrest : ∑ j ∈ ((Finset.range c.rows).erase (c.rows - 1)).erase i, mass j ≤ real rest) :
    ∑ j ∈ Finset.range ⌊bandJoin 6 / a⌋₊, mass j ≤ 1 / 56 := by
  have hfloor := band6Terminal_floor (List.all_eq_true.mp band6TerminalCells_checked.2 c hc) ha hlo hhi
  have hok := band6TerminalCells_branch_checked hc hbranch
  simp only [Band6TerminalBranch.check, Bool.and_eq_true, Nat.blt_eq] at hok
  obtain ⟨⟨⟨hi, hword⟩, hcost⟩, hclose⟩ := hok
  simp only [terminalWordOK, Bool.and_eq_true] at hclose
  have hr := (positive_coefficient hclose.1.1).1
  obtain ⟨hh, hw⟩ := positive_coefficient hclose.1.2
  have hcheck := lt_real hword
  simp only [real_add, real_nsmul, real_tsub, real_band6_join] at hcheck
  rw [show real (NQ.ofNat 1) = 1 by norm_num [real, NQ.val_ofNat]] at hcheck
  have hheight (j : ℕ) : bandJoin 6 - j * a ≤ max (bandJoin 6 - j * real c.lo) 0 :=
    (sub_le_sub_left (mul_le_mul_of_nonneg_left hlo.le (by positivity)) _).trans (le_max_left _ _)
  have hbudget : (r : ℝ) * (bandJoin 6 - i * a) + h * (bandJoin 6 - (c.rows - 1 : ℕ) * a) < 1 + a :=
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
  have hcell := band6TerminalCells_mass_le hc hbranch
    ⟨hnonneg i, hnonneg (c.rows - 1), hX, hY, hrest,
      by simpa only [hfloor, mul_div_assoc, mul_assoc] using hbudgets⟩
  have hlast : c.rows - 1 ∈ Finset.range c.rows := Finset.mem_range.mpr (by omega)
  have hie : i ∈ (Finset.range c.rows).erase (c.rows - 1) :=
    Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
  have hsum₁ := (Finset.range c.rows).sum_erase_add mass hlast
  have hsum₂ := ((Finset.range c.rows).erase (c.rows - 1)).sum_erase_add mass hie
  norm_num [real, NQ.val_ofFrac] at hcell
  rw [hfloor]
  linarith only [hcell, hsum₁, hsum₂]

end Erdos361
