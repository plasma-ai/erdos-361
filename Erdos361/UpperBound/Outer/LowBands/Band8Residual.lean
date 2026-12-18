module

public import Erdos361.UpperBound.Outer.LowBands.Band9Residual
public import Erdos361.UpperBound.Outer.LowBands.MixedRows
public import Erdos361.Certificates.LowBandsResidual.Main8
import Erdos361.UpperBound.Outer.Bands.ScalarGeometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The residual case of band eight

In the residual case of `band8_join_cases` the top quotient has order at least 44 and no
fiber over a missing order below 30 is more than half full. The scalar rows at the join obey
the model of the scalar bands with the half condition below 30 and the rank bound with the
even saving, and two of them at a time obey the mixed-word bound. The two recorded covers,
closing at the baseline, bound the prefix by `n/90` up to an error `n u/D + D + 1`, whenever
the normalized minimum is at most `7/90`. -/

@[expose] public section

namespace Erdos361

open Certificates.LowBandsResidual

/-- The join of band eight. -/
theorem bandJoin_eight : bandJoin 8 = 11 / 90 := by
  unfold bandJoin bandBaseline
  norm_num

/-- The baseline of band eight. -/
theorem bandBaseline_eight : bandBaseline 8 = 1 / 90 := by
  unfold bandBaseline
  norm_num

/-- **Residual prefix bound.** With the target divisible by `2520`, a top order `d ≥ 44`
outside the target with the Kneser size bound at arity 8, sparse phases below 30 and a
normalized minimum at most `7/90`, the prefix at the join holds at most
`n/90 + n u/D + D + 1` members. -/
theorem semigroupPrefixCard_le_band8Residual {S : AddSubmonoid ℕ} {n x d D : ℕ}
    (hn : 0 < n) (hx : 0 < x) (hxS : x ∈ S) (hmin : ∀ y ∈ S, 0 < y → x ≤ y) (hmiss : n ∉ S)
    (hD : 1 ≤ D) (hdiv : 2520 ∣ n) (hsparse : SparsePhases S n x ⌊bandJoin 8 * n⌋₊ 30)
    (hA : (x : ℝ) / n ≤ 7 / 90) (hd : 44 ≤ d) (hdx : d ∣ x) (hdn : ¬ d ∣ n)
    (htop : 8 * ((projectedBandRow S x ⌊bandJoin 8 * n⌋₊ d).card - 1) + 2 ≤ d) :
    (semigroupPrefixCard S ⌊bandJoin 8 * n⌋₊ : ℝ) ≤
      n * bandBaseline 8 + n * (bandJoin 8 / D) + D + 1 := by
  let E := ⌊bandJoin 8 * n⌋₊
  have hmiss' (q : ℕ) (hq : ¬ q ∣ n) : ¬ q ∣ 2520 := fun h => hq (h.trans hdiv)
  have hev : Even n := (even_iff_two_dvd.mpr (dvd_trans (by norm_num) hdiv))
  have hcaps := residual8_caps_nonneg
  have hsmall (h q j : ℕ) (hh : 8 ≤ h) (hq : 0 < q) (hqn : ¬ q ∣ n) (hq30 : q < 30)
      (hj : 1 ≤ j) (hr : h * (j - 1) + 2 + evenSaving h q ≤ q) :
      (j : ℝ) / q ≤ residualSmall8 h :=
    (residual8_ranks hh hq (hmiss' q hqn) hj hr).1 hq30
  have hlarge (h q j : ℕ) (hh : 8 ≤ h) (hq : 0 < q) (hqn : ¬ q ∣ n) (hq30 : 30 ≤ q)
      (hj : 1 ≤ j) (hr : h * (j - 1) + 2 + evenSaving h q ≤ q) :
      (j : ℝ) / q ≤ residualLarge8 h :=
    (residual8_ranks hh hq (hmiss' q hqn) hj hr).2 hq30
  have hsupply (Y h : ℕ) (hh : 8 ≤ h) (hY : h * Y < n + x) :=
    exists_pureRowRank_even (Y := Y) hmiss hxS hx (by omega) hY hev
  have hP (h : ℕ) : 0 ≤ residualSmall8 h := (hcaps h).1
  have hL (h : ℕ) : 0 ≤ residualLarge8 h ∧ 1 / (h : ℝ) ≤ residualLarge8 h := (hcaps h).2
  have hE : E ≤ ⌊bandJoin 8 * n⌋₊ := le_rfl
  have hj : 1 ≤ (projectedBandRow S x E d).card := Finset.card_pos.mpr
    ⟨_, Finset.mem_image_of_mem _ (zero_mem_rowResidues S x E)⟩
  have hmixed : ScalarMixedRows 8 2520 30 ((x : ℝ) / n) (correctedBandRowMass S 8 n x E D) :=
    scalarMixedRows_of_physical hn hx hxS hmiss hdiv hE le_rfl hsparse
  have finish {cap strip : ℝ}
      (hcover : MixedScalarCover 8 2520 30 (7 / 90) residualSmall8 residualLarge8 cap strip)
      (hmodel : ScalarRowModel 8 ((x : ℝ) / n) residualSmall8 residualLarge8 cap strip
        (correctedBandRowMass S 8 n x E D)) :
      (semigroupPrefixCard S E : ℝ) ≤ n * bandBaseline 8 + n * (bandJoin 8 / D) + D + 1 := by
    have h := semigroupPrefixCard_le_of_mixedModel (s := bandJoin 8) hn hx hxS hmin hA hcover
      (by rwa [min_self]) (by rwa [min_self])
    have hbase : bandBase 8 (bandJoin 8) = bandBaseline 8 := by
      rw [bandJoin_eight, bandBaseline_eight]
      unfold bandBase
      norm_num
    rwa [hbase] at h
  rcases le_or_gt D d with hdD | hdD
  · obtain ⟨hcap, hstrip⟩ := scalar_top_caps_of_large (by norm_num) hn hx hxS hmin hD hdx hdD
      le_rfl hE hj htop
    exact finish residual8_cover_diverging (scalarRowModel_of_physicalRanks evenSaving
      (by norm_num) hn hx hxS hmin hD hE le_rfl hsparse hsupply hP hL hsmall hlarge
      (by positivity) (by norm_num) hcap hstrip)
  · have hfixed : ((projectedBandRow S x E d).card : ℝ) / d ≤ 7 / 50 :=
      residual8_top hd (hmiss' d hdn) hj htop
    obtain ⟨hcap, hstrip⟩ := scalar_top_caps_of_fixed (k := 8) hn hx hxS hmin (by omega) hdx
      hdD.le le_rfl hE hfixed
    exact finish residual8_cover_fixedTop (scalarRowModel_of_physicalRanks evenSaving
      (by norm_num) hn hx hxS hmin hD hE le_rfl hsparse hsupply hP hL hsmall hlarge
      (by norm_num) (by norm_num)
      (fun i => (hcap i).trans (le_add_of_nonneg_right (by positivity))) hstrip)

end Erdos361
