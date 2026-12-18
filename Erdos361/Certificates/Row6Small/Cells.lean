module

public import Erdos361.Certificates.Row6Small.Cells0
public import Erdos361.Certificates.Row6Small.Cells1
public import Erdos361.Certificates.Row6Small.Cells2
public import Erdos361.Certificates.Row6Small.Cells3
public import Erdos361.Certificates.Row6Small.Cells4
public import Erdos361.Certificates.Row6Small.Cells5
public import Erdos361.Certificates.Row6Small.Cells6
public import Erdos361.Certificates.Row6Small.Cells7
public import Erdos361.Certificates.Row6Small.Cells8
public import Erdos361.Certificates.Row6Small.Cells9
public import Erdos361.Certificates.Row6Small.Cells10
public import Erdos361.Certificates.Row6Small.Cells11
public import Erdos361.Certificates.Row6Small.Cells12
public import Erdos361.Certificates.Row6Small.Cells13
public import Erdos361.Certificates.Row6Small.Cells14
public import Erdos361.Certificates.Row6Small.Cells15
public import Erdos361.Certificates.Row6Small.Cells16
public import Erdos361.Certificates.Row6Small.Cells17
public import Erdos361.Certificates.Row6Small.Cells18
public import Erdos361.Certificates.Row6Small.Cells19
public import Erdos361.Certificates.Row6Small.Cells20
public import Erdos361.Certificates.Row6Small.Cells21
public import Erdos361.Certificates.Row6Small.Cells22
public import Erdos361.Certificates.Row6Small.Cells23
public import Erdos361.Certificates.Row6Small.Cells24
public import Erdos361.Certificates.Row6Small.Cells25
public import Erdos361.Certificates.Row6Small.Cells26
public import Erdos361.Certificates.Row6Small.Cells27
public import Erdos361.Certificates.Row6Small.Cells28
public import Erdos361.Certificates.Row6Small.Cells29
public import Erdos361.Certificates.Row6Small.Cells30
public import Erdos361.Certificates.Row6Small.Cells31
public import Erdos361.Certificates.Row6Small.Cells32
public import Erdos361.Certificates.Row6Small.Cells33
public import Erdos361.Certificates.Row6Small.Cells34

/-! # Row 6 small-scale cell cover (generated) -/

@[expose] public section

namespace Erdos361.Certificates.Row6Small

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
  cells8 ++
  cells9 ++
  cells10 ++
  cells11 ++
  cells12 ++
  cells13 ++
  cells14 ++
  cells15 ++
  cells16 ++
  cells17 ++
  cells18 ++
  cells19 ++
  cells20 ++
  cells21 ++
  cells22 ++
  cells23 ++
  cells24 ++
  cells25 ++
  cells26 ++
  cells27 ++
  cells28 ++
  cells29 ++
  cells30 ++
  cells31 ++
  cells32 ++
  cells33 ++
  cells34

/-- Every cell passes. -/
theorem cells_ok : cells.all cellOK = true := by
  simp [cells, List.all_append, cells0_ok, cells1_ok, cells2_ok, cells3_ok, cells4_ok, cells5_ok, cells6_ok, cells7_ok, cells8_ok, cells9_ok, cells10_ok, cells11_ok, cells12_ok, cells13_ok, cells14_ok, cells15_ok, cells16_ok, cells17_ok, cells18_ok, cells19_ok, cells20_ok, cells21_ok, cells22_ok, cells23_ok, cells24_ok, cells25_ok, cells26_ok, cells27_ok, cells28_ok, cells29_ok, cells30_ok, cells31_ok, cells32_ok, cells33_ok, cells34_ok]

/-- The cells tile `[1/200, 1/24]`. -/
theorem cells_chain : chainOK ⟨1, 199⟩ cells = true := by
  decide +kernel

end Erdos361.Certificates.Row6Small
