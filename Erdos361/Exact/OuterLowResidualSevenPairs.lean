module

public import Erdos361.Certificates.LowBandsResidual.Main7
import Erdos361.Exact.OuterLowResidualSixPairs
import Erdos361.Certificates.BandsCoupled.CellSound
import Erdos361.Certificates.BandsScalar.ProfileSound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Pair cells at the seventh join

The last cell for a diverging top order can reach the baseline at
`7/108`. Its two rows have a combined bound proportional to the
spacing, so every smaller spacing gives a strict improvement.
-/

@[expose] public section

namespace Erdos361.Reciprocal

open Certificates Certificates.LowBandsResidual Certificates.BandsScalar

private def sevenPairBudget : NQ := (NQ.ofFrac 1 72).tsub (NQ.ofFrac 1 1000000000)

set_option maxHeartbeats 0 in
private theorem seven_pair_checks :
    fixedCells7.all (outerLowPairCheck sevenPairBudget profile7 fixedTop7) = true ∧
    divergingCells7.all (fun c => outerLowPairCheck sevenPairBudget profile7 diverging7 c ||
      (NQ.ofFrac 63 1000).le c.cell.lo) = true := by
  decide +kernel

/-- On the last diverging cell the row at arity fourteen contributes at most `a/14`. -/
private theorem seven_pair_last {a : ℝ} {mass : ℕ → ℝ} (ha : 63 / 1000 < a) (hb : a ≤ 7 / 108)
    (hm : ScalarRowModel 7 a residualSmall7 residualLarge7 (1 / 7) 1 mass) :
    (∑ i ∈ Finset.range ⌊bandJoin 7 / a⌋₊, mass i) ≤ 3 * a / 14 := by
  have hj : bandJoin 7 = 5 / 36 := by norm_num [bandJoin, bandBaseline]
  have ha₀ : 0 < a := by linarith
  have hM : ⌊bandJoin 7 / a⌋₊ = 2 := by
    rw [Nat.floor_eq_iff (by rw [hj]; positivity), le_div_iff₀ ha₀, div_lt_iff₀ ha₀]
    norm_num
    constructor <;> linarith
  have ht : 0 < bandJoin 7 - a := by linarith
  have harity : scalarArity a (bandJoin 7 - a) = 14 := by
    have hlo : 14 < ⌈(1 + a) / (bandJoin 7 - a)⌉₊ := by
      apply Nat.lt_ceil.mpr
      rw [lt_div_iff₀ ht]
      norm_num
      linarith
    have hhi : ⌈(1 + a) / (bandJoin 7 - a)⌉₊ ≤ 15 := by
      apply Nat.ceil_le.mpr
      rw [div_le_iff₀ ht]
      norm_num
      linarith
    unfold scalarArity
    omega
  have hsmall : residualSmall7 14 = 2 / 17 := by
    change real (⟨2, 16⟩ : NQ) = _
    norm_num [real, NQ.val, NQ.den]
  have hlarge : residualLarge7 14 = 3 / 32 := by
    change real (⟨3, 31⟩ : NQ) = _
    norm_num [real, NQ.val, NQ.den]
  dsimp only [ScalarRowModel] at hm
  rw [hM] at hm ⊢
  have hfirst : mass 0 ≤ a * (1 / 7) :=
    (hm.1 0 (by decide)).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) ha₀.le)
  have hlast : mass 1 ≤ a / 14 := by
    have hs := hm.2 (by decide)
    norm_num only [Nat.reduceSub, Nat.cast_ofNat, Nat.cast_one, one_mul] at hs
    rw [harity, scalarLast, hsmall, hlarge] at hs
    refine hs.trans ((min_le_left _ _).trans ((min_le_right _ _).trans ?_))
    refine max_le ((min_le_left _ _).trans ?_) (max_le ?_ ?_)
    · linarith
    · linarith
    · norm_num
  norm_num [Finset.sum_range_succ]
  linarith

/-- The two branches have a uniform gap except for the final diverging cell. -/
theorem outer_low_seven_pairs (fixed : Bool) {a : ℝ} {mass : ℕ → ℝ}
    (ha : real (if fixed then fixedTop7 else diverging7).start < a)
    (hb : a ≤ if fixed then 1 / 12 else 7 / 108) (hnn : ∀ i, 0 ≤ mass i)
    (hm : ScalarRowModel 7 a residualSmall7 residualLarge7 (if fixed then 7 / 44 else 1 / 7)
      (if fixed then 7 / 44 else 1) mass)
    (hmix : ScalarMixedRows 7 840 30 a mass) :
    (∑ i ∈ Finset.range ⌊bandJoin 7 / a⌋₊, mass i) ≤ 1 / 72 - 1 / 1000000000 ∨
      (fixed = false ∧ (∑ i ∈ Finset.range ⌊bandJoin 7 / a⌋₊, mass i) ≤ 3 * a / 14) := by
  have hbudget : real sevenPairBudget = 1 / 72 - 1 / 1000000000 := by
    norm_num [sevenPairBudget, real, NQ.val_tsub, NQ.val_ofFrac]
  rw [← hbudget]
  have ha₀ : 0 < a := (BandsCoupled.real_nonneg _).trans_lt ha
  cases fixed
  · change a ≤ 7 / 108 at hb
    change ScalarRowModel 7 a residualSmall7 residualLarge7 (1 / 7) 1 mass at hm
    have htrim : real diverging7.trim = 7 / 108 := by
      change real (⟨7, 107⟩ : NQ) = _
      norm_num [real, NQ.val, NQ.den]
    have hchain := diverging7_ok
    simp only [wordBranchOK, Bool.and_eq_true] at hchain
    obtain ⟨c, hc, hlo, hhi, hok⟩ := wordChainOK_cover hchain.2 ha (hb.trans_eq htrim.symm)
    have h := List.all_eq_true.mp seven_pair_checks.2 c hc
    simp only [Bool.or_eq_true] at h
    rcases h with h | h
    · have hcap : real diverging7.cap = 1 / 7 := by
        change real (⟨1, 6⟩ : NQ) = _
        norm_num [real, NQ.val, NQ.den]
      have hstrip : real diverging7.strip = 1 := by
        change real (⟨1, 0⟩ : NQ) = _
        norm_num [real, NQ.val, NQ.den]
      rw [← hcap, ← hstrip] at hm
      exact Or.inl (outer_low_pair (q := 16) profile7_ok (by decide) hok h ha₀ hlo hhi hnn hm hmix)
    · have h₀ := (le_real h).trans_lt hlo
      rw [show real (NQ.ofFrac 63 1000) = 63 / 1000 by norm_num [real, NQ.val_ofFrac]] at h₀
      exact Or.inr ⟨rfl, seven_pair_last h₀ hb hm⟩
  · change a ≤ 1 / 12 at hb
    have htrim : real fixedTop7.trim = 1 / 12 := by
      change real (⟨1, 11⟩ : NQ) = _
      norm_num [real, NQ.val, NQ.den]
    have hstrip : real fixedTop7.strip = 7 / 44 := by
      change real (⟨7, 43⟩ : NQ) = _
      norm_num [real, NQ.val, NQ.den]
    have hchain := fixedTop7_ok
    simp only [wordBranchOK, Bool.and_eq_true] at hchain
    obtain ⟨c, hc, hlo, hhi, hok⟩ := wordChainOK_cover hchain.2 ha (hb.trans_eq htrim.symm)
    left
    refine outer_low_pair (q := 16) profile7_ok (by decide) hok
      (List.all_eq_true.mp seven_pair_checks.1 c hc) ha₀ hlo hhi hnn ?_ hmix
    rw [real_fixedTop7_cap, hstrip]
    exact hm

end Erdos361.Reciprocal
