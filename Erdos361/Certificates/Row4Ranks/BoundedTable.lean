module

public import Erdos361.Certificates.Row4Ranks.BoundedData00
public import Erdos361.Certificates.Row4Ranks.BoundedData01
public import Erdos361.Certificates.Row4Ranks.BoundedData02
public import Erdos361.Certificates.Row4Ranks.BoundedData03
public import Erdos361.Certificates.Row4Ranks.BoundedData04
public import Erdos361.Certificates.Row4Ranks.BoundedData05
public import Erdos361.Certificates.Row4Ranks.BoundedData06
public import Erdos361.Certificates.Row4Ranks.BoundedData07
public import Erdos361.Certificates.Row4Ranks.BoundedData08
public import Erdos361.Certificates.Row4Ranks.BoundedData09
public import Erdos361.Certificates.Row4Ranks.BoundedData10
public import Erdos361.Certificates.Row4Ranks.BoundedData11
public import Erdos361.Certificates.Row4Ranks.BoundedData12
public import Erdos361.Certificates.Row4Ranks.BoundedData13
public import Erdos361.Certificates.Row4Ranks.BoundedData14
public import Erdos361.Certificates.Row4Ranks.BoundedData15
public import Erdos361.Certificates.Row4Ranks.BoundedData16
public import Erdos361.Certificates.Row4Ranks.BoundedData17
public import Erdos361.Certificates.Row4Ranks.BoundedData18
public import Erdos361.Certificates.Row4Ranks.BoundedData19
public import Erdos361.Certificates.Row4Ranks.BoundedData20
public import Erdos361.Certificates.Row4Ranks.BoundedData21
public import Erdos361.Certificates.Row4Ranks.BoundedData22
public import Erdos361.Certificates.Row4Ranks.BoundedData23
public import Erdos361.Certificates.Row4Ranks.BoundedData24
public import Erdos361.Certificates.Row4Ranks.BoundedData25
public import Erdos361.Certificates.Row4Ranks.BoundedData26
public import Erdos361.Certificates.Row4Ranks.BoundedData27
public import Erdos361.Certificates.Row4Ranks.BoundedData28
public import Erdos361.Certificates.Row4Ranks.BoundedData29
public import Erdos361.Certificates.Row4Ranks.BoundedData30
public import Erdos361.Certificates.Row4Ranks.BoundedData31
public import Erdos361.Certificates.Row4Ranks.BoundedData32
public import Erdos361.Certificates.Row4Ranks.BoundedData33
public import Erdos361.Certificates.Row4Ranks.BoundedData34
public import Erdos361.Certificates.Row4Ranks.BoundedData35
public import Erdos361.Certificates.Row4Ranks.BoundedData36
public import Erdos361.Certificates.Row4Ranks.BoundedData37
public import Erdos361.Certificates.Row4Ranks.BoundedData38
public import Erdos361.Certificates.Row4Ranks.BoundedData39
public import Erdos361.Certificates.Row4Ranks.BoundedData40

@[expose] public section

namespace Erdos361.Certificates.Row4Ranks

/-- The finite rank tables for all nine row 4 classes. -/
def boundedIndices : List Row6PairCap.Index :=
  indices00 ++
  indices01 ++
  indices02 ++
  indices03 ++
  indices04 ++
  indices05 ++
  indices06 ++
  indices07 ++
  indices08 ++
  indices09 ++
  indices10 ++
  indices11 ++
  indices12 ++
  indices13 ++
  indices14 ++
  indices15 ++
  indices16 ++
  indices17 ++
  indices18 ++
  indices19 ++
  indices20 ++
  indices21 ++
  indices22 ++
  indices23 ++
  indices24 ++
  indices25 ++
  indices26 ++
  indices27 ++
  indices28 ++
  indices29 ++
  indices30 ++
  indices31 ++
  indices32 ++
  indices33 ++
  indices34 ++
  indices35 ++
  indices36 ++
  indices37 ++
  indices38 ++
  indices39 ++
  indices40

set_option maxRecDepth 16384 in
theorem boundedIndices_orders : boundedIndices.map Row6PairCap.Index.e = indexRange := by
  decide +kernel

theorem boundedIndices_ok :
    boundedIndices.all (fun i => rankClasses.all (fun p => indexOK p.1 p.2 i)) = true := by
  simp only [boundedIndices, List.all_append, Bool.true_and,
    indices00_ok, indices01_ok, indices02_ok, indices03_ok, indices04_ok,
    indices05_ok, indices06_ok, indices07_ok, indices08_ok, indices09_ok,
    indices10_ok, indices11_ok, indices12_ok, indices13_ok, indices14_ok,
    indices15_ok, indices16_ok, indices17_ok, indices18_ok, indices19_ok,
    indices20_ok, indices21_ok, indices22_ok, indices23_ok, indices24_ok,
    indices25_ok, indices26_ok, indices27_ok, indices28_ok, indices29_ok,
    indices30_ok, indices31_ok, indices32_ok, indices33_ok, indices34_ok,
    indices35_ok, indices36_ok, indices37_ok, indices38_ok, indices39_ok,
    indices40_ok]

end Erdos361.Certificates.Row4Ranks
