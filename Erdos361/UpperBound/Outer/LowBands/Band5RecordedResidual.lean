module

public import Erdos361.Certificates.LowBandsResidual.Band5CellData
public import Erdos361.UpperBound.Outer.LowBands.Band5CellCover
public import Erdos361.UpperBound.Outer.LowBands.Band5Residual
import Mathlib.Tactic.Positivity

/-! # The recorded band-five positive scales -/

@[expose] public section

namespace Erdos361

open Certificates.LowBandsResidual
open Certificates.LowBandsDense (Support)
open Certificates.BandsScalar (real)

/-- The recorded row cover reduces the intermediate scales to the intervals that need a separate row bound. -/
theorem band5_middle_rows_le_of_remaining {fixed : Bool} {a : ℝ} {D : ℕ} {mass : ℕ → ℝ}
    (ha : 1 / 672 < a) (ha' : a ≤ 2 / 21) (hnonneg : ∀ i, 0 ≤ mass i)
    (hrows : ScalarRowModel 5 a residualSmall5 residualLarge5 (real (band5TopCap fixed))
      (real (band5StripCap fixed)) mass)
    (hterminal : ScalarTerminalMixedRows 5 420 38 D a mass)
    (hmixed : ScalarMixedRows 5 420 38 a mass)
    (hremaining : ∀ c ∈ band5Cells fixed, c.proof = .uncovered → real c.cell.lo < a → a ≤ real c.cell.hi →
      ∑ i ∈ Finset.range ⌊bandJoin 5 / a⌋₊, mass i ≤ bandBaseline 5) :
    ∑ i ∈ Finset.range ⌊bandJoin 5 / a⌋₊, mass i ≤ bandBaseline 5 := by
  obtain ⟨c, hc, hlo, hhi, hok⟩ := band5Cell_cover fixed ha ha'
  exact band5_checked_cell_le hok ((by norm_num : (0 : ℝ) < 1 / 672).trans ha) hlo hhi hnonneg
    hrows hterminal hmixed fun h => hremaining c hc h hlo hhi

/-- The covered intermediate scales and the two end ranges give the finite prefix bound
once the remaining row bounds have been supplied. -/
theorem semigroupPrefixCard_le_band5_of_remainingRows {S : AddSubmonoid ℕ} {n x d D : ℕ}
    (fixed : Bool) (hn : 0 < n) (hx : 0 < x) (hxS : x ∈ S)
    (hmin : ∀ y ∈ S, 0 < y → x ≤ y) (hmiss : n ∉ S) (hD : 1 ≤ D) (hdiv : 420 ∣ n)
    (hsparse : SparsePhases S n x ⌊bandJoin 5 * n⌋₊ 38) (hd : 52 ≤ d) (hdx : d ∣ x)
    (htop : Support d 5 (rowResidues S d ⌊bandJoin 5 * n⌋₊)) (hdn : ¬ d ∣ n)
    (hcase : if fixed then d < D else D ≤ d)
    (hremaining : ∀ c ∈ band5Cells fixed, c.proof = .uncovered → real c.cell.lo < (x : ℝ) / n →
      (x : ℝ) / n ≤ real c.cell.hi → ∑ i ∈ Finset.range ⌊bandJoin 5 / ((x : ℝ) / n)⌋₊,
        correctedBandRowMass S 5 n x ⌊bandJoin 5 * n⌋₊ D i ≤ bandBaseline 5) :
    (semigroupPrefixCard S ⌊bandJoin 5 * n⌋₊ : ℝ) ≤
      n * bandBaseline 5 + n * (bandJoin 5 / D) + D + 2 := by
  apply semigroupPrefixCard_le_band5_of_middleRows fixed hn hx hxS hmin hmiss hD hdiv hsparse
    hd hdx htop hdn hcase
  intro ha ha'
  obtain ⟨hrows, hterminal⟩ := band5_scalarModels fixed hn hx hxS hmin hmiss hD hdiv hsparse hd hdx
    htop hdn hcase
  have hmixed := scalarMixedRows_of_physical (k := 5) (D := D) hn hx hxS hmiss hdiv
    le_rfl le_rfl hsparse
  exact band5_middle_rows_le_of_remaining ha ha' (fun _ => le_max_left _ _)
    hrows hterminal hmixed hremaining

end Erdos361
