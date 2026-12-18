module

public import Erdos361.UpperBound.Rows.Row0Ranges.Assembly
import Erdos361.UpperBound.Rows.Row0Ranges.FixedUpper
import Erdos361.UpperBound.Rows.Row0Ranges.Padding
import Erdos361.UpperBound.Rows.Row0Ranges.SevenRank
import Erdos361.UpperBound.Rows.Row0Ranges.SmallCells

/-! # Row 0 from its central and exterior ranges

Padding covers `[0, 1/250]`, the small-scale cells cover `[1/250, 11/1000]`, SevenRank covers
`[19/240, 1/12]` and FixedUpper covers `[1/12, 1/10]`. The three exterior ranges between `2/45` and
`19/240` enter through `OpenInputs`. `Row0/CentralAssembly.lean` supplies these bounds
and the central bound on `[11/1000, 2/45]`. -/

@[expose] public section

namespace Erdos361.Row0Ranges

/-- The three ranges between the central range and the sevenfold quotient bound. -/
structure OpenInputs : Prop where
  /-- Ordinary Kneser with physical donors. -/
  g38 : Range (2 / 45) (14091 / 250000)
  /-- The first FixedLarge cells. -/
  fixedLarge : Range (14091 / 250000) (1 / 16)
  /-- The FixedLarge middle cells. -/
  fixedMiddle : Range (1 / 16) (19 / 240)

/-- Combine the bounds from `2/45` to `19/240` with the other exterior bounds. -/
theorem OpenInputs.outer (h : OpenInputs) : OuterInputs where
  padding := padding_scaled
  natural := smallCells_scaled.mono le_rfl le_rfl (by norm_num)
  smallMiddle := smallCells_scaled.mono le_rfl (by norm_num) (by norm_num)
  smallUpper := smallCells_scaled.mono le_rfl (by norm_num) le_rfl
  g38 := h.g38
  fixedLarge := h.fixedLarge
  fixedMiddle := h.fixedMiddle
  sevenRank := sevenRank_scaled
  fixedUpper := fixedUpper_scaled

/-- **Row 0.** The central and exterior bounds give the point row at `7/30`. -/
theorem holds_of_central (hcentral : Range (11 / 1000) (2 / 45)) (h : OpenInputs) :
    (⟨60060, 7 / 30, 7 / 30, 0, 1 / 30⟩ : MiddleRow).Holds :=
  holds hcentral h.outer

end Erdos361.Row0Ranges
