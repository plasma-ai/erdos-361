module

public import Erdos361.Certificates.LowBandsResidual.Band6TinyCover
public import Erdos361.UpperBound.Outer.LowBands.Band6DonorReduction
public import Erdos361.UpperBound.Outer.LowBands.Band6ScalarModels
import Erdos361.UpperBound.Outer.Bands.CoupledComplete
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Band-six residual prefix bounds from the recorded intervals -/

@[expose] public section

namespace Erdos361

open Certificates.LowBandsResidual
open Certificates.LowBandsDense (WordSum)
open Certificates.BandsScalar (real)

/-- The checked staircase and row cells bound the prefix once the
diverging top branch of the two donor intervals has been supplied. -/
theorem semigroupPrefixCard_le_band6_of_donorRows {S : AddSubmonoid ℕ} {n x d D : ℕ}
    (fixed : Bool) (hn : 0 < n) (hx : 0 < x) (hxS : x ∈ S)
    (hmin : ∀ y ∈ S, 0 < y → x ≤ y) (hmiss : n ∉ S) (hD : 1 ≤ D) (hdiv : 420 ∣ n)
    (hsparse : SparsePhases S n x ⌊bandJoin 6 * n⌋₊ 32) (hd : 44 ≤ d) (hdx : d ∣ x)
    (htop : Certificates.LowBandsDense.Support d 6 (rowResidues S d ⌊bandJoin 6 * n⌋₊))
    (hword : ¬ WordSum (rowResidues S d ⌊bandJoin 6 * n⌋₊) 6 (n : ZMod d))
    (hcase : if fixed then d < D else D ≤ d) (htrim : (x : ℝ) / n ≤ 1 / 10)
    (hdonor : fixed = false → ∀ c ∈ band6DonorCells, real c.lo < (x : ℝ) / n →
      (x : ℝ) / n ≤ real c.hi →
      ∑ i ∈ Finset.range ⌊bandJoin 6 / ((x : ℝ) / n)⌋₊,
        correctedBandRowMass S 6 n x ⌊bandJoin 6 * n⌋₊ D i ≤ 1 / 56) :
    (semigroupPrefixCard S ⌊bandJoin 6 * n⌋₊ : ℝ) ≤
      n * bandBaseline 6 + n * (bandJoin 6 / D) + D + 1 := by
  obtain ⟨hrows, hterminal⟩ :=
    band6_scalarModels fixed hn hx hxS hmin hmiss hD hdiv hsparse hd hdx htop hword hcase
  have hmixed := scalarMixedRows_of_physical (k := 6) (D := D) hn hx hxS hmiss hdiv
    le_rfl le_rfl hsparse
  have ha : 0 < (x : ℝ) / n := by positivity
  have hsum : ∑ i ∈ Finset.range ⌊bandJoin 6 / ((x : ℝ) / n)⌋₊,
      correctedBandRowMass S 6 n x ⌊bandJoin 6 * n⌋₊ D i ≤ bandBaseline 6 := by
    rcases le_or_gt ((x : ℝ) / n) (9 / 7168) with htiny | hpositive
    · exact (band6_tiny_rows_lt fixed ha htiny hrows).le
    · have h := band6_positive_rows_le_of_donor hpositive htrim
        (fun _ => le_max_left _ _) hrows hterminal hmixed hdonor
      have hbaseline : bandBaseline 6 = 1 / 56 := by norm_num [bandBaseline]
      rw [hbaseline]
      exact h
  have hbase : bandBase 6 (bandJoin 6) = bandBaseline 6 := by
    norm_num [bandBase, bandJoin, bandBaseline]
  have h := semigroupPrefixCard_le_of_correctedSum (k := 6) (s := bandJoin 6) hn hx hxS hmin
    (by rwa [min_self])
  rwa [hbase] at h

end Erdos361
