module

public import Erdos361.UpperBound.Outer.LowBands.Band9Residual
import all Erdos361.Certificates.BandsScalar.Cover
import Erdos361.Certificates.BandsScalar.StairSound
import Mathlib.Tactic.Linarith

/-! # A uniform gap for both residual branches of band nine -/

@[expose] public section

namespace Erdos361.Reciprocal

open Certificates Certificates.BandsScalar Certificates.LowBandsResidual

private def nineBase : NQ := (baseline 9).tsub ⟨1, 999999999999⟩

private theorem nineBase_real : real nineBase = bandBaseline 9 - 1 / 10^12 := by
  rw [nineBase, real, NQ.val_tsub, ← real_baseline]
  norm_num [real, baseline, NQ.val, NQ.ofFrac, NQ.den]

/-- Keep the recorded profile, staircase and choices of terminal caps.
The endpoint tests still pass with the smaller bound. -/
private theorem nine_rows {b : Branch} {a : ℝ} {mass : ℕ → ℝ}
    (ha : 0 < a) (ha' : a ≤ real b.trim)
    (hinit : (b.integral.add (b.start.mul b.variation)).lt nineBase = true)
    (hc : chainOK (top 9) nineBase b.cap b.strip b.trim b.start b.cells = true)
    (ht : traceOK profile b = true)
    (hm : ScalarRowModel 9 a residualSmall residualLarge (real b.cap) (real b.strip) mass) :
    ∑ i ∈ Finset.range ⌊bandJoin 9 / a⌋₊, mass i ≤ bandBaseline 9 - 1 / 10^12 := by
  rw [← nineBase_real]
  have htrace : BranchTrace 9 b residualSmall residualLarge := traceOK_sound profile_ok ht
  rcases le_or_gt a (real b.start) with hsmall | hlarge
  · obtain ⟨bottom, steps, hb, hsteps, hI, hV, hdom⟩ := htrace.staircase
    have hstair := sum_scalarRows_le_stair ha hb htrace.largeFloor hm steps hsteps
      (hdom a ha hsmall)
    have hV₀ : 0 ≤ real b.variation := by
      unfold real
      exact_mod_cast b.variation.val_nonneg
    rw [stair_values, ← add_assoc, hI, hV] at hstair
    have h : real b.integral + real b.start * real b.variation < real nineBase := by
      unfold real
      have h' := (NQ.lt_iff _ _).mp hinit
      rw [NQ.val_add, NQ.val_mul] at h'
      exact_mod_cast h'
    exact hstair.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_right hsmall hV₀)).trans h.le)
  · obtain ⟨c, hmem, hlo, hhi, hok⟩ := chainOK_cover hc hlarge ha'
    have hfloor := floor_eq_of_cell hok hlo ha hhi
    rw [real_top] at hfloor
    obtain ⟨hcount, -, -, -, hclose⟩ := cellOK_sound hok
    have hM : 0 < ⌊bandJoin 9 / a⌋₊ := hfloor ▸ hcount
    obtain ⟨hcoef, hp, hq, hr⟩ := htrace.cells c hmem
    have hl₀ : 0 ≤ real c.lo := by
      unfold real
      exact_mod_cast c.lo.val_nonneg
    refine le_of_lt (sum_scalarRows_lt_of_cell (by norm_num) hl₀ ha hlo.le hhi
      htrace.smallAntitone htrace.largeAntitone hm hM ?_)
    dsimp only
    rw [hfloor, hcoef, ← map_real_terminalCaps b.cap b.strip c.small c.large c.tail
      _ _ _ hp hq hr]
    rwa [real_top] at hclose

theorem outer_low_nine_cover {a : ℝ} {mass : ℕ → ℝ} (ha : 0 < a) (ha' : a ≤ 7 / 110)
    (hm : ScalarRowModel 9 a residualSmall residualLarge (1 / 9) 1 mass ∨
      ScalarRowModel 9 a residualSmall residualLarge (6 / 47) (6 / 47) mass) :
    ∑ i ∈ Finset.range ⌊bandJoin 9 / a⌋₊, mass i ≤ bandBaseline 9 - 1 / 10^12 := by
  rcases hm with hm | hm
  · refine nine_rows (b := diverging) ha ?_ (by decide +kernel) (by decide +kernel)
      diverging_ok.2 ?_
    · rw [show diverging.trim = ⟨7, 109⟩ from rfl]
      simpa [real, NQ.val, NQ.den] using ha'
    · rw [show diverging.cap = ⟨1, 8⟩ from rfl, show diverging.strip = ⟨1, 0⟩ from rfl]
      simpa [real, NQ.val, NQ.den] using hm
  · refine nine_rows (b := fixedTop) ha ?_ (by decide +kernel) (by decide +kernel)
      fixedTop_ok.2 ?_
    · rw [show fixedTop.trim = ⟨7, 109⟩ from rfl]
      simpa [real, NQ.val, NQ.den] using ha'
    · rw [real_fixedTop_cap, show fixedTop.strip = fixedTop.cap from rfl, real_fixedTop_cap]
      exact hm

end Erdos361.Reciprocal
