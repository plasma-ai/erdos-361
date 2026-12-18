module

public import Erdos361.Exact.OuterLowResidualEightCell
import Erdos361.Exact.OuterLowResidualEightTerminal
import all Erdos361.Certificates.LowBandsResidual.CellSound
import Erdos361.Certificates.BandsScalar.StairSound
import Erdos361.Certificates.BandsCoupled.CellSound
import Mathlib.Tactic.Linarith

/-! # A uniform gap for both residual branches of band eight -/

@[expose] public section

namespace Erdos361.Reciprocal

open Certificates Certificates.BandsScalar Certificates.LowBandsResidual
open Certificates.BandsCoupled (halfBound)

private def eightBase : NQ := (baseline 8).tsub ⟨1, 999999999999⟩

private theorem eightBase_real : real eightBase = bandBaseline 8 - 1 / 10^12 := by
  rw [eightBase, real, NQ.val_tsub, ← real_baseline]
  norm_num [real, baseline, NQ.val, NQ.ofFrac, NQ.den]

/-- The only remaining alternative lies in the two-row interval where
the reflected strip bound is available. -/
private def eightCheck (b : Branch) (c : WordCell) : Bool :=
  closesLE (top 8) eightBase b.cap b.strip (wordCoeff profile8 b.cap c.cell c.word) c.cell ||
    ((NQ.ofFrac 57 1000).le c.cell.lo && c.cell.hi.le (NQ.ofFrac 11 180) &&
      b.cap.le (NQ.ofFrac 1 8))

private theorem eight_rows {b : Branch} {cells : List WordCell} {a : ℝ} {mass : ℕ → ℝ}
    (ha : 0 < a) (ha' : a ≤ real b.trim)
    (hok : wordBranchOK 2520 (halfBound 16) profile8 b cells = true)
    (hinit : (b.integral.add (b.start.mul b.variation)).lt eightBase = true)
    (hc : cells.all (eightCheck b) = true)
    (hnn : ∀ i, 0 ≤ mass i)
    (hm : ScalarRowModel 8 a residualSmall8 residualLarge8 (real b.cap) (real b.strip) mass)
    (hmix : ScalarMixedRows 8 2520 30 a mass)
    (hr : 59 / 1000 ≤ a → a ≤ 11 / 180 → mass 1 ≤ 1 / 16 - a) :
    ∑ i ∈ Finset.range ⌊bandJoin 8 / a⌋₊, mass i ≤ bandBaseline 8 - 1 / 10^12 := by
  simp only [wordBranchOK, Bool.and_eq_true] at hok
  obtain ⟨⟨-, htr⟩, hchain⟩ := hok
  have htrace : BranchTrace 8 b residualSmall8 residualLarge8 := traceOK_sound profile8_ok htr
  rcases le_or_gt a (real b.start) with hsmall | hlarge
  · obtain ⟨bottom, steps, hb, hsteps, hI, hV, hdom⟩ := htrace.staircase
    have hstair := sum_scalarRows_le_stair ha hb htrace.largeFloor hm steps hsteps
      (hdom a ha hsmall)
    have hV₀ : 0 ≤ real b.variation := BandsCoupled.real_nonneg _
    rw [stair_sum_shift, ← add_assoc, hI, hV] at hstair
    have h := real_lt_of_lt hinit
    rw [BandsCoupled.real_add, BandsCoupled.real_mul, eightBase_real] at h
    exact hstair.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_right hsmall hV₀)).trans h.le)
  obtain ⟨c, hmem, hlo, hhi, hcell⟩ := wordChainOK_cover hchain hlarge ha'
  have h := List.all_eq_true.mp hc c hmem
  simp only [eightCheck, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with hclose | ⟨⟨hl, hu⟩, hcap⟩
  · rw [← eightBase_real]
    exact outer_low_word_cell (q := 16) profile8_ok (by decide) hcell hclose ha hlo hhi hnn hm hmix
  · refine outer_low_eight_terminal (le_trans ?_ hlo.le) (hhi.trans ?_) ?_ hm hr
    · simpa [real, NQ.val, NQ.ofFrac, NQ.den] using le_real hl
    · simpa [real, NQ.val, NQ.ofFrac, NQ.den] using le_real hu
    · simpa [real, NQ.val, NQ.ofFrac, NQ.den] using le_real hcap

theorem outer_low_eight_cover {a : ℝ} {mass : ℕ → ℝ} (ha : 0 < a) (ha' : a ≤ 7 / 90)
    (hnn : ∀ i, 0 ≤ mass i)
    (hm : ScalarRowModel 8 a residualSmall8 residualLarge8 (1 / 8) 1 mass ∨
      ScalarRowModel 8 a residualSmall8 residualLarge8 (7 / 50) (7 / 50) mass)
    (hmix : ScalarMixedRows 8 2520 30 a mass)
    (hr : 59 / 1000 ≤ a → a ≤ 11 / 180 → mass 1 ≤ 1 / 16 - a) :
    ∑ i ∈ Finset.range ⌊bandJoin 8 / a⌋₊, mass i ≤ bandBaseline 8 - 1 / 10^12 := by
  rcases hm with hm | hm
  · refine eight_rows ha ?_ diverging8_ok (by decide +kernel) (by decide +kernel)
      hnn ?_ hmix hr
    · rw [show diverging8.trim = ⟨7, 89⟩ from rfl]
      simpa [real, NQ.val, NQ.den] using ha'
    · rw [show diverging8.cap = ⟨1, 7⟩ from rfl, show diverging8.strip = ⟨1, 0⟩ from rfl]
      simpa [real, NQ.val, NQ.den] using hm
  · refine eight_rows ha ?_ fixedTop8_ok (by decide +kernel) (by decide +kernel)
      hnn ?_ hmix hr
    · rw [show fixedTop8.trim = ⟨7, 89⟩ from rfl]
      simpa [real, NQ.val, NQ.den] using ha'
    · rw [real_fixedTop8_cap, show fixedTop8.strip = fixedTop8.cap from rfl, real_fixedTop8_cap]
      exact hm

end Erdos361.Reciprocal
