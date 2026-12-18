module

public import Erdos361.Certificates.Row15Cells.Statements
import Erdos361.Certificates.Row15Cells.Sound
import Erdos361.Certificates.Row15Cells.Data0
import Erdos361.Certificates.Row15Cells.Data1
import Erdos361.Certificates.Row15Cells.Data2
import Erdos361.Certificates.Row15Cells.Data3
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases

/-! # The complete Row 15 scale cover -/

@[expose] public section

namespace Erdos361.Certificates.Row15Cells

/-- Every scale between the small and large branches has a checked one-window or donor gate. -/
theorem slab_cover (i : Fin 4) {a : ℝ} (hl : lower i - 1 / 6 ≤ a)
    (hh : a ≤ 1 / 5 - ramp (lower i)) :
    OneWindow (upper i) (ramp (lower i)) a ∨ Donor (upper i) (ramp (lower i)) a := by
  fin_cases i
  · exact slabCheck_sound slab0Cells_ok hl hh
  · exact slabCheck_sound slab1Cells_ok hl hh
  · exact slabCheck_sound slab2Cells_ok hl hh
  · exact slabCheck_sound slab3Cells_ok hl hh

end Erdos361.Certificates.Row15Cells
