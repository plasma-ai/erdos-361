module

public import Erdos361.Certificates.Row0SmallCells.Rows
import Erdos361.Certificates.Row0SmallCells.Cells
import Erdos361.Certificates.Row0SmallCells.Sound

/-!
# The small-scale cells cover `[1/250, 11/1000]`

Closed cells tile the minimum scales `[1/250, 11/1000]` of row 0
at the cutoff `S = 7/30`, and on each cell the positive dual multipliers of the certificate
bound the limiting prefix mass by `B = 1/30`. The row inequalities themselves, `RowsHold`,
enter `smallCells_cover` as the hypothesis inside `CellBound`;
`Erdos361.Row0Ranges.smallCells_rowsHold` proves them.
-/

@[expose] public section

namespace Erdos361.Certificates.Row0SmallCells

/-- Every minimum scale `a` in `[1/250, 11/1000]` lies in a closed cell `[l, r]` with `0 < l`
and `(⌈S/l⌉ - 2) r ≤ S`, on which masses that satisfy the rows of the cell have total at most
`B`. -/
theorem smallCells_cover {a : ℝ} (h1 : 1 / 250 ≤ a) (h2 : a ≤ 11 / 1000) :
    ∃ l r : ℚ, 0 < l ∧ (l : ℝ) ≤ a ∧ a ≤ r ∧
      ((binCount l - 1 : ℕ) : ℚ) * r ≤ SmallScale.anchor ∧ CellBound l r := by
  obtain ⟨c, hc, hla, har⟩ :=
    chainOK_cover (h2.trans_eq (by norm_num)) cells_chain ((le_of_eq (by norm_num)).trans h1)
  obtain ⟨hl, -, hbins, hlast, hcell⟩ :=
    checkCell_sound capTable_ok (List.all_eq_true.mp cells_ok c hc)
  exact ⟨c.left, c.right, hl, hla, har, hbins ▸ hlast, hcell⟩

end Erdos361.Certificates.Row0SmallCells
