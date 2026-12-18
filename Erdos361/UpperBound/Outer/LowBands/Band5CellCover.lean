module

public import Erdos361.Certificates.LowBandsResidual.Band5Cells
public import Erdos361.UpperBound.Outer.LowBands.Band5TwoPairs

/-! # Applying certified band-five intervals to scalar row models -/

@[expose] public section

namespace Erdos361

open Certificates.LowBandsResidual
open Certificates.BandsScalar (real)

/-- A checked cell bounds the whole row sum. An uncovered cell uses the supplied row bound. -/
theorem band5_checked_cell_le {c : Band5Cell} {fixed : Bool} {a : ℝ} {D : ℕ} {mass : ℕ → ℝ}
    (hc : c.check fixed = true) (ha : 0 < a) (hlo : real c.cell.lo < a) (hhi : a ≤ real c.cell.hi)
    (hnonneg : ∀ j, 0 ≤ mass j)
    (hmodel : ScalarRowModel 5 a residualSmall5 residualLarge5 (real (band5TopCap fixed))
      (real (band5StripCap fixed)) mass)
    (hterminal : ScalarTerminalMixedRows 5 420 38 D a mass)
    (hmixed : ScalarMixedRows 5 420 38 a mass)
    (hremaining : c.proof = .uncovered → ∑ j ∈ Finset.range ⌊bandJoin 5 / a⌋₊, mass j ≤ bandBaseline 5) :
    ∑ j ∈ Finset.range ⌊bandJoin 5 / a⌋₊, mass j ≤ bandBaseline 5 := by
  cases hp : c.proof with
  | plain =>
    simp only [Band5Cell.check, hp, Bool.and_eq_true] at hc
    exact band5_terminal_plain_le hc.1 hc.2 ha hlo hhi hmodel
  | terminal w =>
    simp only [Band5Cell.check, hp, Bool.and_eq_true] at hc
    exact band5_terminal_word_le hc.1 hc.2 ha hlo hhi hterminal hnonneg hmodel
  | pair coeff small large tail choices words =>
    simp only [Band5Cell.check, hp, Bool.and_eq_true] at hc
    exact wordCell_cover (q := 20) profile5_ok (by decide) hc.2 ha hlo hhi hnonneg hmodel hmixed
  | twoPairs =>
    simp only [Band5Cell.check, hp, Bool.and_eq_true] at hc
    exact band5_twoPairs_le hc.1 hc.2 ha hlo hhi hnonneg hmodel hmixed
  | uncovered =>
    exact hremaining hp

end Erdos361
