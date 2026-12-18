module

public import Erdos361.Certificates.LowBandsResidual.Band6TinyCover
public import Erdos361.Certificates.LowBandsResidual.Main7
import all Erdos361.Certificates.BandsScalar.Cover
import Erdos361.Certificates.BandsScalar.StairSound
import Mathlib.Tactic.NormNum

/-! # Uniform gaps on the initial staircases of bands six and seven -/

@[expose] public section

namespace Erdos361.Reciprocal

open Certificates Certificates.BandsScalar Certificates.LowBandsResidual

/-- Freeze the variation cost at the largest scale on the initial interval. -/
private theorem initial_staircase_bound {k : ℕ} {b : Branch} {P L : ℕ → ℝ}
    {a : ℝ} {mass : ℕ → ℝ} (ha : 0 < a) (hb : a ≤ real b.start)
    (ht : BranchTrace k b P L)
    (hm : ScalarRowModel k a P L (real b.cap) (real b.strip) mass) :
    ∑ i ∈ Finset.range ⌊bandJoin k / a⌋₊, mass i ≤
      real b.integral + real b.start * real b.variation := by
  obtain ⟨bottom, steps, hbot, hsteps, hI, hV, hdom⟩ := ht.staircase
  have h := sum_scalarRows_le_stair ha hbot ht.largeFloor hm steps hsteps (hdom a ha hb)
  rw [stair_values, ← add_assoc, hI, hV] at h
  have hv : 0 ≤ real b.variation := by
    unfold real
    exact_mod_cast b.variation.val_nonneg
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hb hv))

/-- The two band-six top alternatives have a common gap through the first cell. -/
theorem outer_low_six_tiny (fixed : Bool) {a : ℝ} {mass : ℕ → ℝ} (ha : 0 < a)
    (ha' : a ≤ 9 / 7168) (hmodel : ScalarRowModel 6 a residualSmall6 residualLarge6
      (real (band6TopCap fixed)) (real (band6StripCap fixed)) mass) :
    ∑ i ∈ Finset.range ⌊bandJoin 6 / a⌋₊, mass i ≤ 1 / 56 - 1 / 1000000000 := by
  have hs : real (band6TinyBranch fixed).start = 9 / 7168 := by
    norm_num [band6TinyBranch, real, NQ.ofFrac, NQ.val, NQ.den]
  have ht := traceOK_sound profile6_ok (band6TinyBranch_checked fixed).2
  refine (initial_staircase_bound ha (hs ▸ ha') ht hmodel).trans ?_
  cases fixed <;> norm_num [band6TinyBranch, real, NQ.ofFrac, NQ.val, NQ.den]

/-- Either band-seven staircase admits a uniform strict margin at its own start. -/
theorem outer_low_seven_tiny (fixed : Bool) {a : ℝ} {mass : ℕ → ℝ}
    (ha : 0 < a) (hb : a ≤ real (if fixed then fixedTop7 else diverging7).start)
    (hm : ScalarRowModel 7 a residualSmall7 residualLarge7
      (if fixed then 7 / 44 else 1 / 7) (if fixed then 7 / 44 else 1) mass) :
    (∑ i ∈ Finset.range ⌊bandJoin 7 / a⌋₊, mass i) ≤ 1 / 72 - 1 / 1000000000 := by
  let b := if fixed then fixedTop7 else diverging7
  have htr : traceOK profile7 b = true := by
    cases fixed
    · have h := diverging7_ok
      simp only [wordBranchOK, Bool.and_eq_true] at h
      exact h.1.2
    · have h := fixedTop7_ok
      simp only [wordBranchOK, Bool.and_eq_true] at h
      exact h.1.2
  have hcap : real b.cap = if fixed then 7 / 44 else 1 / 7 := by
    cases fixed <;> norm_num [b, fixedTop7, diverging7, real, NQ.val, NQ.den]
  have hstrip : real b.strip = if fixed then 7 / 44 else 1 := by
    cases fixed <;> norm_num [b, fixedTop7, diverging7, real, NQ.val, NQ.den]
  rw [← hcap, ← hstrip] at hm
  refine (initial_staircase_bound ha hb (traceOK_sound profile7_ok htr) hm).trans ?_
  cases fixed <;> norm_num [b, fixedTop7, diverging7, real, NQ.val, NQ.den]

end Erdos361.Reciprocal
