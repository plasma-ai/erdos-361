module

public import Erdos361.Certificates.Row6Short.Cells0
public import Erdos361.Certificates.Row6Short.Cells1
public import Erdos361.Certificates.Row6Short.Cells2
public import Erdos361.Certificates.Row6Short.Cells3
public import Erdos361.Certificates.Row6Short.Cells4
public import Erdos361.Certificates.Row6Short.Cells5
public import Erdos361.Certificates.Row6Short.Cells6
public import Erdos361.Certificates.Row6Short.Cells7
public import Erdos361.Certificates.Row6Short.Cells8

/-! # Row 6 short-period cell cover (generated) -/

@[expose] public section

namespace Erdos361.Certificates.Row6Short

/-- All cells, in increasing order. -/
def cells : List Cell :=
  cells0 ++
  cells1 ++
  cells2 ++
  cells3 ++
  cells4 ++
  cells5 ++
  cells6 ++
  cells7 ++
  cells8

/-- Every cell passes. -/
theorem cells_ok : cells.all cellOK = true := by
  simp [cells, List.all_append, cells0_ok, cells1_ok, cells2_ok, cells3_ok, cells4_ok, cells5_ok, cells6_ok, cells7_ok, cells8_ok]

/-- The cells tile `[1/200, 1/100]`. -/
theorem cells_chain : chainOK ⟨1, 199⟩ cells = true := by
  decide +kernel

end Erdos361.Certificates.Row6Short
