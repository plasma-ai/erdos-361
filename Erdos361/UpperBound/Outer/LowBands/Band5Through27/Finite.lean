module

public import Erdos361.UpperBound.Outer.LowBands.Band5Through27.ScalarModels
public import Erdos361.Certificates.LowBandsResidual.Band5TinyCover27
public import Erdos361.UpperBound.Outer.LowBands.MixedRows
import Erdos361.UpperBound.Outer.LowBands.Band5Through27.HighScale
import Erdos361.UpperBound.Outer.Bands.CoupledComplete
import Erdos361.UpperBound.Outer.LowBands.Band5Trim

/-! # Finite Band 5 bounds with sparsity through order 27 -/

@[expose] public section

namespace Erdos361

open Certificates.LowBandsDense (Support)
open Certificates.LowBandsResidual
open Certificates.BandsScalar (real)

/-- The corrected prefix estimate follows from a bound on the positive intermediate scales. -/
theorem semigroupPrefixCard_le_band5Through27_of_middleRows
    {S : AddSubmonoid ℕ} {n x d D : ℕ} (fixed : Bool) (hn : 0 < n) (hx : 0 < x) (hxS : x ∈ S)
    (hmin : ∀ y ∈ S, 0 < y → x ≤ y) (hmiss : n ∉ S) (hD : 1 ≤ D) (hdiv : 420 ∣ n)
    (hsparse : SparsePhases S n x ⌊bandJoin 5 * n⌋₊ 28) (hd : 52 ≤ d) (hdx : d ∣ x)
    (htop : Support d 5 (rowResidues S d ⌊bandJoin 5 * n⌋₊)) (hdn : ¬ d ∣ n)
    (hcase : if fixed then d < D else D ≤ d)
    (hmiddle : let a := (x : ℝ) / n
      let mass := correctedBandRowMass S 5 n x ⌊bandJoin 5 * n⌋₊ D
      1 / 672 < a → a ≤ 2 / 21 →
      (∀ i, 0 ≤ mass i) →
      ScalarRowModel 5 a residualSmall5Through27 residualLarge5Through27
        (real (band5TopCap fixed)) (real (band5StripCap fixed)) mass →
      ScalarTerminalMixedRows 5 420 28 D a mass → ScalarMixedRows 5 420 28 a mass →
      ∑ i ∈ Finset.range ⌊bandJoin 5 / a⌋₊, mass i ≤ bandBaseline 5) :
    (semigroupPrefixCard S ⌊bandJoin 5 * n⌋₊ : ℝ) ≤
      n * bandBaseline 5 + n * (bandJoin 5 / D) + D + 2 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hjoin : bandJoin 5 = 4 / 21 := by norm_num [bandJoin, bandBaseline]
  have hbase : bandBaseline 5 = 1 / 42 := by norm_num [bandBaseline]
  rcases le_or_gt ((x : ℝ) / n) (5 / 42) with htrim | htrim
  · obtain ⟨hrows, hterminal⟩ := band5_scalarModels_through27 fixed hn hx hxS hmin hmiss
      hD hdiv hsparse hd hdx htop hdn hcase
    have hmixed := scalarMixedRows_of_physical (k := 5) (D := D) hn hx hxS hmiss hdiv
      le_rfl le_rfl hsparse
    have hsum : ∑ i ∈ Finset.range ⌊bandJoin 5 / ((x : ℝ) / n)⌋₊,
        correctedBandRowMass S 5 n x ⌊bandJoin 5 * n⌋₊ D i ≤ bandBaseline 5 := by
      rcases le_or_gt ((x : ℝ) / n) (1 / 672) with htiny | htiny
      · exact (band5Through27_tiny_rows_lt fixed
          (div_pos (by exact_mod_cast hx) hnR) htiny
          (fun _ => le_max_left _ _) hrows hmixed).le
      rcases le_or_gt ((x : ℝ) / n) (2 / 21) with ha | ha
      · exact hmiddle htiny ha (fun _ => le_max_left _ _) hrows hterminal hmixed
      · exact band5_high_rows_le_through27 fixed ha htrim hrows
    have hbase' : bandBase 5 (bandJoin 5) = bandBaseline 5 := by
      norm_num [bandBase, bandJoin, bandBaseline]
    have h := semigroupPrefixCard_le_of_correctedSum (k := 5) (s := bandJoin 5) hn hx hxS hmin
      (by rwa [min_self])
    rw [hbase'] at h
    linarith
  · have h := semigroupPrefixCard_le_band5Trim hmiss (dvd_trans (by decide : 2 ∣ 420) hdiv)
      hmin ((lt_div_iff₀ hnR).mp htrim).le
    rw [hjoin, hbase]
    linarith [show 0 ≤ (n : ℝ) * ((4 / 21 : ℝ) / D) by positivity]

end Erdos361
