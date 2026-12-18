module

public import Erdos361.Exact.OuterLowData
import Erdos361.Exact.OuterLowSparse
import Erdos361.Exact.OuterLowResidualSixBounds
import Erdos361.Exact.OuterLowResidualSixTiny
import Erdos361.Exact.OuterLowResidualSevenDonor
import Erdos361.Exact.OuterLowResidualSevenModels
import Erdos361.Exact.OuterLowResidualSevenPairs
import Erdos361.UpperBound.Outer.LowBands.Physical
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # The large top quotient at the seventh join -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Certificates.LowBandsResidual
open Certificates.BandsScalar (real)

/-- On the last diverging cell the upper bound is proportional to the
spacing. A strict upper bound on that spacing supplies a uniform gap. -/
private theorem seven_rows {fixed : Bool} {x b : ℝ} {mass : ℕ → ℝ}
    (hx : 0 < x) (hu : x < 1 / 9) (hb : b < 7 / 108) (hd : fixed = false → x < b)
    (hnn : ∀ i, 0 ≤ mass i)
    (hm : ScalarRowModel 7 x residualSmall7 residualLarge7 (if fixed then 7 / 44 else 1 / 7)
      (if fixed then 7 / 44 else 1) mass)
    (hmix : ScalarMixedRows 7 840 30 x mass) :
    (∑ i ∈ Finset.range ⌊bandJoin 7 / x⌋₊, mass i) ≤
      max (1 / 72 - 1 / 1000000000) (3 * b / 14) := by
  rcases le_or_gt x (1 / 12) with htrim | htrim
  · rcases le_or_gt x (real (if fixed then fixedTop7 else diverging7).start) with h | h
    · exact (outer_low_seven_tiny fixed hx h hm).trans (le_max_left _ _)
    have hhi : x ≤ if fixed then 1 / 12 else 7 / 108 := by
      cases fixed
      · exact ((hd rfl).trans hb).le
      · exact htrim
    rcases outer_low_seven_pairs fixed h hhi hnn hm hmix with hgap | ⟨hf, hgap⟩
    · exact hgap.trans (le_max_left _ _)
    · exact hgap.trans ((show 3 * x / 14 ≤ 3 * b / 14 by linarith only [hd hf]).trans
        (le_max_right _ _))
  cases fixed
  · linarith only [hd rfl, hb, htrim]
  · change ScalarRowModel 7 x residualSmall7 residualLarge7 (7 / 44) (7 / 44) mass at hm
    refine le_trans ?_ (le_max_left _ _)
    refine (outer_low_fixed_strip hx ?_ ?_ hm).trans ?_ <;>
      norm_num [bandJoin, bandBaseline] <;> linarith

/-- For a large order, the short donor excludes the limiting equality
at 7/108. Below it the last pair estimate has a strict limiting gap. -/
theorem outer_low_residual_seven_lt {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} (D : OuterProfileData U S P a s 7) (hdiv : ∀ᶠ n : ℕ in U, 840 ∣ n)
    (ha : a < 7 / 72) (R : OuterLowResidual U S 7) : False := by
  have hj : bandJoin 7 = 5 / 36 := by norm_num [bandJoin, bandBaseline]
  have hbase : bandBaseline 7 = 1 / 72 := by norm_num [bandBaseline]
  have hm := D.hj
  rw [hbase, hj] at hm
  have hsmall : ∃ b : ℝ, b < 7 / 108 ∧ ∀ᶠ n : ℕ in U,
      P (bandJoin 7) ≤ a / (7 : ℕ) + P (bandJoin 7 - a) →
        (leastPositive (S n) : ℝ) / n < b := by
    rcases lt_or_ge a (7 / 108) with h | h
    · obtain ⟨b, hab, hb⟩ := exists_between h
      exact ⟨b, hb, (D.hP.scale.eventually (gt_mem_nhds hab)).mono fun _ hn _ => hn⟩
    refine ⟨0, by norm_num, Eventually.of_forall fun _ hcap => False.elim ?_⟩
    rw [hj, Nat.cast_ofNat] at hcap
    rcases le_or_gt a (5 / 72) with h' | h'
    · exact (outer_low_seven_donor D.hP hdiv h h' hcap).not_ge hm
    rw [Shared.profileZeroBelowScale U S P a D.hP.toIsProfile D.hP.scale (5 / 36 - a)
      (by linarith)] at hcap
    linarith
  obtain ⟨b, hb, hsmall⟩ := hsmall
  have hq : max (1 / 72 - 1 / 1000000000) (3 * b / 14) < bandBaseline 7 := by
    rw [hbase, max_lt_iff]
    constructor <;> linarith only [hb]
  obtain ⟨K, hK, hgap, hcut⟩ := outer_low_residual_cut D (by rw [hj]; linarith) hq
  apply outer_low_residual_limit D hgap
  filter_upwards [D.hP.omits, D.hP.le_atTop (eventually_gt_atTop 0), D.hx, hdiv, R.top,
    outer_low_sparse D R, hcut, hsmall,
    D.hP.scale.eventually (gt_mem_nhds (show a < 1 / 9 by linarith))]
    with n hmiss hn hx hdivn ⟨d, hd, hdx, hdn, hr, _⟩ hsp hcutn hsmalln hupper
  have hxS := leastPositive_mem hx
  have hmin (y : ℕ) (hy : y ∈ S n) (hy₀ : 0 < y) : leastPositive (S n) ≤ y :=
    Nat.sInf_le ⟨hy₀, hy⟩
  have hmodel (fixed : Bool) := outer_low_seven_models (D := K) fixed hn hx hxS hmin
    hmiss hK hdivn hsp hd hdx hr hdn
  have hpos : 0 < (leastPositive (S n) : ℝ) / n := by positivity
  rcases lt_or_ge d K with h | h
  · obtain ⟨hrows, ht⟩ := hmodel true h
    exact seven_rows hpos hupper hb (by simp) (fun _ => le_max_left _ _) hrows ht
  · obtain ⟨hrows, ht⟩ := hmodel false h
    exact seven_rows hpos hupper hb (fun _ => hsmalln (hcutn d hdx hr h))
      (fun _ => le_max_left _ _) hrows ht

/-- Residual exclusion through the cutoff used by the seventh band. -/
theorem outer_low_residual_seven {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} (D : OuterProfileData U S P a s 7) (hdiv : ∀ᶠ n : ℕ in U, 840 ∣ n)
    (ha : a ≤ 6 / 72) (R : OuterLowResidual U S 7) : False :=
  outer_low_residual_seven_lt D hdiv (by linarith only [ha]) R

end Erdos361.Reciprocal
