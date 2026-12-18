module

public import Erdos361.UpperBound.Outer.LowBands.Band9Residual
public import Erdos361.UpperBound.Outer.LowBands.MixedRows
public import Erdos361.Certificates.LowBandsResidual.Main7
import Erdos361.UpperBound.Outer.Bands.ScalarGeometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The residual case of band seven

In the residual case of `band7_join_cases` the top quotient has order at least 44 and no
fiber over a missing order below 32 is more than half full. The scalar rows at the join obey
the model of the scalar bands with the half condition below 32 and the rank bound with the
even saving, and two of them at a time obey the mixed-word bound below 30. The cover whose top
index diverges closes at the baseline up to the normalized minimum `7/108`, and the cover with
a bounded top up to `1/12`; both bound the prefix by `n/72` up to an error `n u/D + D + 1`. -/

@[expose] public section

namespace Erdos361

open Certificates.LowBandsResidual

/-- The join of band seven. -/
theorem bandJoin_seven : bandJoin 7 = 5 / 36 := by
  unfold bandJoin bandBaseline
  norm_num

/-- The baseline of band seven. -/
theorem bandBaseline_seven : bandBaseline 7 = 1 / 72 := by
  unfold bandBaseline
  norm_num

/-- **Residual prefix bound.** With the target divisible by `840`, a top order `d ≥ 44`
outside the target with the Kneser size bound at arity 7 and sparse phases below 32, the
prefix at the join holds at most `n/72 + n u/D + D + 1` members when `d ≥ D` and the normalized
minimum is at most `7/108`, or `d < D` and it is at most `1/12`. -/
theorem semigroupPrefixCard_le_band7Residual {S : AddSubmonoid ℕ} {n x d D : ℕ}
    (hn : 0 < n) (hx : 0 < x) (hxS : x ∈ S) (hmin : ∀ y ∈ S, 0 < y → x ≤ y) (hmiss : n ∉ S)
    (hD : 1 ≤ D) (hdiv : 840 ∣ n) (hsparse : SparsePhases S n x ⌊bandJoin 7 * n⌋₊ 32)
    (hd : 44 ≤ d) (hdx : d ∣ x) (hdn : ¬ d ∣ n)
    (htop : 7 * ((projectedBandRow S x ⌊bandJoin 7 * n⌋₊ d).card - 1) + 2 ≤ d)
    (hcase : D ≤ d ∧ (x : ℝ) / n ≤ 7 / 108 ∨ d < D ∧ (x : ℝ) / n ≤ 1 / 12) :
    (semigroupPrefixCard S ⌊bandJoin 7 * n⌋₊ : ℝ) ≤
      n * bandBaseline 7 + n * (bandJoin 7 / D) + D + 1 := by
  let E := ⌊bandJoin 7 * n⌋₊
  have hmiss' (q : ℕ) (hq : ¬ q ∣ n) : ¬ q ∣ 840 := fun h => hq (h.trans hdiv)
  have hev : Even n := (even_iff_two_dvd.mpr (dvd_trans (by norm_num) hdiv))
  have hcaps := residual7_caps_nonneg
  have hsmall (h q j : ℕ) (hh : 7 ≤ h) (hq : 0 < q) (hqn : ¬ q ∣ n) (hq32 : q < 32)
      (hj : 1 ≤ j) (hr : h * (j - 1) + 2 + evenSaving h q ≤ q) :
      (j : ℝ) / q ≤ residualSmall7 h :=
    (residual7_ranks hh hq (hmiss' q hqn) hj hr).1 hq32
  have hlarge (h q j : ℕ) (hh : 7 ≤ h) (hq : 0 < q) (hqn : ¬ q ∣ n) (hq32 : 32 ≤ q)
      (hj : 1 ≤ j) (hr : h * (j - 1) + 2 + evenSaving h q ≤ q) :
      (j : ℝ) / q ≤ residualLarge7 h :=
    (residual7_ranks hh hq (hmiss' q hqn) hj hr).2 hq32
  have hsupply (Y h : ℕ) (hh : 7 ≤ h) (hY : h * Y < n + x) :=
    exists_pureRowRank_even (Y := Y) hmiss hxS hx (by omega) hY hev
  have hP (h : ℕ) : 0 ≤ residualSmall7 h := (hcaps h).1
  have hL (h : ℕ) : 0 ≤ residualLarge7 h ∧ 1 / (h : ℝ) ≤ residualLarge7 h := (hcaps h).2
  have hE : E ≤ ⌊bandJoin 7 * n⌋₊ := le_rfl
  have hj : 1 ≤ (projectedBandRow S x E d).card := Finset.card_pos.mpr
    ⟨_, Finset.mem_image_of_mem _ (zero_mem_rowResidues S x E)⟩
  -- The mixed words are checked below 30.
  have hsparse30 : SparsePhases S n x E 30 := fun H hnH hJ g => hsparse H hnH (by omega) g
  have hmixed : ScalarMixedRows 7 840 30 ((x : ℝ) / n) (correctedBandRowMass S 7 n x E D) :=
    scalarMixedRows_of_physical hn hx hxS hmiss hdiv hE le_rfl hsparse30
  have finish {A cap strip : ℝ} (hA : (x : ℝ) / n ≤ A)
      (hcover : MixedScalarCover 7 840 30 A residualSmall7 residualLarge7 cap strip)
      (hmodel : ScalarRowModel 7 ((x : ℝ) / n) residualSmall7 residualLarge7 cap strip
        (correctedBandRowMass S 7 n x E D)) :
      (semigroupPrefixCard S E : ℝ) ≤ n * bandBaseline 7 + n * (bandJoin 7 / D) + D + 1 := by
    have h := semigroupPrefixCard_le_of_mixedModel (s := bandJoin 7) hn hx hxS hmin hA hcover
      (by rwa [min_self]) (by rwa [min_self])
    have hbase : bandBase 7 (bandJoin 7) = bandBaseline 7 := by
      rw [bandJoin_seven, bandBaseline_seven]
      unfold bandBase
      norm_num
    rwa [hbase] at h
  rcases hcase with ⟨hdD, hA⟩ | ⟨hdD, hA⟩
  · obtain ⟨hcap, hstrip⟩ := scalar_top_caps_of_large (by norm_num) hn hx hxS hmin hD hdx hdD
      le_rfl hE hj htop
    exact finish hA residual7_cover_diverging (scalarRowModel_of_physicalRanks evenSaving
      (by norm_num) hn hx hxS hmin hD hE le_rfl hsparse hsupply hP hL hsmall hlarge
      (by positivity) (by norm_num) hcap hstrip)
  · have hfixed : ((projectedBandRow S x E d).card : ℝ) / d ≤ 7 / 44 :=
      residual7_top hd (hmiss' d hdn) hj htop
    obtain ⟨hcap, hstrip⟩ := scalar_top_caps_of_fixed (k := 7) hn hx hxS hmin (by omega) hdx
      hdD.le le_rfl hE hfixed
    exact finish hA residual7_cover_fixedTop (scalarRowModel_of_physicalRanks evenSaving
      (by norm_num) hn hx hxS hmin hD hE le_rfl hsparse hsupply hP hL hsmall hlarge
      (by norm_num) (by norm_num)
      (fun i => (hcap i).trans (le_add_of_nonneg_right (by positivity))) hstrip)

end Erdos361
