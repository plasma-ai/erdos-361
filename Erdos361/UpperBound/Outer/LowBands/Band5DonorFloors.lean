module

public import Erdos361.UpperBound.Outer.LowBands.Band5TerminalCover

/-! # The band-five terminal donor floors -/

@[expose] public section

namespace Erdos361

open Certificates Certificates.LowBandsResidual
open Certificates.BandsScalar (real)

/-- A terminal word and a cap on the last row that close at the baseline. -/
structure Band5DonorFloor where
  /-- The source interval and row count. -/
  cell : Band5TerminalCell
  /-- The source terminal word. -/
  word : Band5TerminalWord
  /-- The donor mass required to exceed the baseline. -/
  floor : NQ

/-- The recorded intervals closed using a terminal word and a physical donor floor. -/
def band5DonorFloors : List Band5DonorFloor :=
  [⟨⟨⟨5, 83⟩, ⟨31, 503⟩, 3⟩, ⟨0, 5, 1, 38, ⟨21, 18⟩, ⟨3, 1⟩⟩, ⟨317, 86687⟩⟩,
   ⟨⟨⟨31, 503⟩, ⟨1, 15⟩, 3⟩, ⟨1, 7, 2, 38, ⟨45, 37⟩, ⟨15, 7⟩⟩, ⟨1, 299⟩⟩,
   ⟨⟨⟨29, 335⟩, ⟨11, 125⟩, 2⟩, ⟨0, 5, 1, 38, ⟨21, 18⟩, ⟨3, 1⟩⟩, ⟨1, 125⟩⟩,
   ⟨⟨⟨11, 125⟩, ⟨5, 55⟩, 2⟩, ⟨0, 5, 1, 38, ⟨21, 18⟩, ⟨3, 1⟩⟩, ⟨5, 671⟩⟩,
   ⟨⟨⟨5, 55⟩, ⟨23, 251⟩, 2⟩, ⟨0, 5, 1, 38, ⟨21, 18⟩, ⟨3, 1⟩⟩, ⟨1, 143⟩⟩,
   ⟨⟨⟨23, 251⟩, ⟨2, 20⟩, 2⟩, ⟨0, 5, 1, 38, ⟨21, 18⟩, ⟨3, 1⟩⟩, ⟨1, 167⟩⟩]

/-- Every recorded donor floor closes its word with the last mass at or below the floor. -/
theorem band5DonorFloors_checked : band5DonorFloors.all (fun c =>
    c.cell.check && c.word.checkWithLast c.cell false c.floor) = true := by
  decide +kernel

/-- A row sum above the baseline forces the terminal mass above the recorded floor. -/
theorem band5_donorFloor_lt {c : Band5DonorFloor} (hc : c ∈ band5DonorFloors)
    {a : ℝ} {D : ℕ} {mass : ℕ → ℝ} (ha : 0 < a)
    (hlo : real c.cell.lo < a) (hhi : a ≤ real c.cell.hi)
    (hterminal : ScalarTerminalMixedRows 5 420 38 D a mass) (hnonneg : ∀ i, 0 ≤ mass i)
    (hrows : ScalarRowModel 5 a residualSmall5 residualLarge5 (real (band5TopCap false))
      (real (band5StripCap false)) mass)
    (hbig : bandBaseline 5 < ∑ i ∈ Finset.range ⌊bandJoin 5 / a⌋₊, mass i) :
    real c.floor < mass (c.cell.rows - 1) := by
  have h := List.all_eq_true.mp band5DonorFloors_checked c hc
  simp only [Bool.and_eq_true] at h
  exact lt_of_not_ge fun hcap =>
    hbig.not_ge (band5_terminal_word_le_of_lastCap h.1 h.2 hcap ha hlo hhi hterminal hnonneg hrows)

end Erdos361
