module

public import Erdos361.Certificates.SmallScale.Rows
import Erdos361.Certificates.SmallScale.Cells
import Erdos361.Certificates.SmallScale.Sound

/-!
# The small-scale cells cover `[1/500, 1/250]`

The 93 closed cells tile the padding scales
`[1/500, 1/250]` at the all-pass anchor `S = 7/30`, and on each cell the positive dual
multipliers of the certificate bound the limiting prefix mass by `B = 1/30`. The row
inequalities `RowsHold` enter `smallScale_cover` as the hypothesis inside `CellBound`.
-/

@[expose] public section

namespace Erdos361.Certificates.SmallScale

/-- Every padding scale `y` in `[1/500, 1/250]` lies in a closed cell `[l, r]` with `0 < l`
and `(⌈S/l⌉ - 1) r ≤ S`, on which masses that satisfy the rows of the cell have total at
most `B`. -/
theorem smallScale_cover {y : ℝ} (h1 : 1 / 500 ≤ y) (h2 : y ≤ 1 / 250) :
    ∃ l r : ℚ, 0 < l ∧ l < r ∧ (l : ℝ) ≤ y ∧ y ≤ r ∧
      ((binCount l - 1 : ℕ) : ℚ) * r ≤ anchor ∧ CellBound l r := by
  obtain ⟨c, hc, hly, hyr⟩ :=
    chainOK_cover (h2.trans_eq (by norm_num)) cells_chain ((le_of_eq (by norm_num)).trans h1)
  obtain ⟨hl, hlr, hbins, hlast, hcell⟩ :=
    checkCell_sound capTable_ok (List.all_eq_true.mp cells_ok c hc)
  exact ⟨c.left, c.right, hl, hlr, hly, hyr, hbins ▸ hlast, hcell⟩

end Erdos361.Certificates.SmallScale
