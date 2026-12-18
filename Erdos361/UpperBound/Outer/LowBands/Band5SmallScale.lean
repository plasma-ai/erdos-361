module

public import Erdos361.Certificates.LowBandsResidual.Band5TinyCover
public import Erdos361.UpperBound.Outer.LowBands.Band5ScalarModels
import Erdos361.UpperBound.Outer.Bands.CoupledComplete
import Mathlib.Tactic.NormNum

/-! # The small minimum at the band-five join -/

@[expose] public section

namespace Erdos361

open Certificates.LowBandsDense (Support)
open Certificates.LowBandsResidual

/-- At a positive normalized minimum at most `1/672`, both residual top alternatives
bound the band-five prefix at the join, with the finite row correction. -/
theorem semigroupPrefixCard_le_band5SmallScale {S : AddSubmonoid ℕ} {n x d D : ℕ}
    (fixed : Bool) (hn : 0 < n) (hx : 0 < x) (hxS : x ∈ S)
    (hmin : ∀ y ∈ S, 0 < y → x ≤ y) (hmiss : n ∉ S) (hD : 1 ≤ D) (hdiv : 420 ∣ n)
    (hsparse : SparsePhases S n x ⌊bandJoin 5 * n⌋₊ 38) (hd : 52 ≤ d) (hdx : d ∣ x)
    (htop : Support d 5 (rowResidues S d ⌊bandJoin 5 * n⌋₊)) (hdn : ¬ d ∣ n)
    (hcase : if fixed then d < D else D ≤ d) (htiny : (x : ℝ) / n ≤ 1 / 672) :
    (semigroupPrefixCard S ⌊bandJoin 5 * n⌋₊ : ℝ) ≤
      n * bandBaseline 5 + n * (bandJoin 5 / D) + D + 1 := by
  have hrows := (band5_scalarModels fixed hn hx hxS hmin hmiss hD hdiv hsparse hd hdx htop hdn hcase).1
  have hsum := (band5_tiny_rows_lt fixed (div_pos (by exact_mod_cast hx) (by exact_mod_cast hn))
    htiny hrows).le
  have hbase : bandBase 5 (bandJoin 5) = bandBaseline 5 := by
    norm_num [bandBase, bandJoin, bandBaseline]
  have h := semigroupPrefixCard_le_of_correctedSum (k := 5) (s := bandJoin 5) hn hx hxS hmin
    (by rwa [min_self])
  rwa [hbase] at h

end Erdos361
