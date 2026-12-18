module

public import Erdos361.Exact.OuterLowData
import Erdos361.Exact.OuterLowSparse
import Erdos361.Exact.OuterLowResidualSixBounds
import Erdos361.Exact.OuterLowResidualSixCells
import Erdos361.Exact.OuterLowResidualSixDonor
import Erdos361.Exact.OuterLowResidualSixModels
import Erdos361.Exact.OuterLowResidualSixPairs
import Erdos361.Exact.OuterLowResidualSixTiny
import Erdos361.UpperBound.Outer.LowBands.Band6DonorReduction
import Erdos361.UpperBound.Outer.LowBands.Physical
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # The large top quotient at the sixth join -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Certificates Certificates.LowBandsResidual
open Certificates.BandsScalar (real)

/-- The fixed top can also use the final strip above the recorded cells.
For the diverging branch the shorter prefix excludes the two donor cells. -/
private theorem six_rows {fixed : Bool} {x : ℝ} {mass : ℕ → ℝ} {K : ℕ}
    (hx : 0 < x) (hu : x < 1 / 8) (hd : fixed = false → x < 33 / 448)
    (hnn : ∀ i, 0 ≤ mass i)
    (hm : ScalarRowModel 6 x residualSmall6 residualLarge6 (real (band6TopCap fixed))
      (real (band6StripCap fixed)) mass)
    (ht : ScalarTerminalMixedRows 6 420 32 K x mass)
    (hmix : ScalarMixedRows 6 420 32 x mass) :
    (∑ i ∈ Finset.range ⌊bandJoin 6 / x⌋₊, mass i) ≤ 1 / 56 - 1 / 1000000000 := by
  rcases le_or_gt x (9 / 7168) with h | h
  · exact outer_low_six_tiny fixed hx h hm
  rcases le_or_gt x (1 / 10) with htrim | htrim
  · refine outer_low_six_positive h htrim hnn hm ht ?_
    intro cell hc hlo hhi
    rcases band6_remainingScale_cases hc fixed hlo hhi with ⟨c, hc, hl, hr⟩ | ⟨c, hc, hl, hr⟩
    · cases fixed
      · have h' := hd rfl
        simp only [band6DonorCells, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl <;>
          norm_num [band6PlainCell, real, NQ.val, NQ.den] at hl <;> linarith
      · exact outer_low_six_fixed_donor hc hx hl hr hm
    · exact outer_low_six_pairs fixed hc hx hl hr hnn hm hmix
  cases fixed
  · linarith only [hd rfl, htrim]
  · rw [show real (band6TopCap true) = 8 / 45 by norm_num [band6TopCap, real, NQ.val_ofFrac],
      show real (band6StripCap true) = 8 / 45 by norm_num [band6StripCap, real, NQ.val_ofFrac]] at hm
    refine (outer_low_fixed_strip hx ?_ ?_ hm).trans ?_ <;>
      norm_num [bandJoin, bandBaseline] <;> linarith

/-- At the sixth join the large quotient is impossible even at the
upper scale endpoint, where the reciprocal-density estimate can tie. -/
theorem outer_low_residual_six {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} (D : OuterProfileData U S P a s 6) (hdiv : ∀ᶠ n : ℕ in U, 420 ∣ n)
    (ha : a ≤ 6 / 56) (R : OuterLowResidual U S 6) : False := by
  rcases ha.eq_or_lt with he | hu
  · exact outer_low_six_endpoint D he
  have hj : bandJoin 6 = 9 / 56 := by norm_num [bandJoin, bandBaseline]
  have hbase : bandBaseline 6 = 1 / 56 := by norm_num [bandBaseline]
  have hm := D.hj
  rw [hbase, hj] at hm
  have hsmall : ∀ᶠ n : ℕ in U, P (bandJoin 6) ≤ a / (6 : ℕ) + P (bandJoin 6 - a) →
      (leastPositive (S n) : ℝ) / n < 33 / 448 := by
    rcases lt_or_ge a (33 / 448) with h | h
    · exact (D.hP.scale.eventually (gt_mem_nhds h)).mono fun _ hn _ => hn
    refine Eventually.of_forall fun _ hcap => False.elim ?_
    rw [hj, Nat.cast_ofNat] at hcap
    rcases le_or_gt a (9 / 112) with h' | h'
    · exact (outer_low_six_donor D.hP hdiv h h' hcap).not_ge hm
    rw [Shared.profileZeroBelowScale U S P a D.hP.toIsProfile D.hP.scale (9 / 56 - a) (by linarith)] at hcap
    linarith
  obtain ⟨K, hK, hgap, hcut⟩ := outer_low_residual_cut D (q := 1 / 56 - 1 / 1000000000)
    (by rw [hj]; linarith) (by rw [hbase]; norm_num)
  apply outer_low_residual_limit D hgap
  filter_upwards [D.hP.omits, D.hP.le_atTop (eventually_gt_atTop 0), D.hx, hdiv, R.top,
    outer_low_sparse D R, hcut, hsmall,
    D.hP.scale.eventually (gt_mem_nhds (show a < 1 / 8 by linarith))]
    with n hmiss hn hx hdivn ⟨d, hd, hdx, _, hr, hcap⟩ hsp hcutn hsmalln hupper
  have hxS := leastPositive_mem hx
  have hmin (y : ℕ) (hy : y ∈ S n) (hy₀ : 0 < y) : leastPositive (S n) ≤ y :=
    Nat.sInf_le ⟨hy₀, hy⟩
  have hmodel (fixed : Bool) := outer_low_six_models (D := K) fixed hn hx hxS hmin
    hmiss hK hdivn hsp hd hdx hr (hcap rfl)
  have hmix := scalarMixedRows_of_physical (k := 6) (D := K) hn hx hxS hmiss hdivn
    le_rfl le_rfl hsp
  have hpos : 0 < (leastPositive (S n) : ℝ) / n := by positivity
  rcases lt_or_ge d K with h | h
  · obtain ⟨hrows, ht⟩ := hmodel true h
    exact six_rows hpos hupper (by simp) (fun _ => le_max_left _ _) hrows ht hmix
  · obtain ⟨hrows, ht⟩ := hmodel false h
    exact six_rows hpos hupper (fun _ => hsmalln (hcutn d hdx hr h))
      (fun _ => le_max_left _ _) hrows ht hmix

end Erdos361.Reciprocal
