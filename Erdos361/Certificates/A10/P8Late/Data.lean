module

public import Erdos361.Certificates.A10.P8Late.Checker
public import Erdos361.Certificates.RankHigh.Checker

/-! # Generated dual certificates for the late P8 donor -/

@[expose] public section

namespace Erdos361.Certificates.A10.P8Late

/-- A sparse dual for each of the ten affine objectives. -/
def data : Fin 2 → Fin 5 → List Term := ![
  ![[⟨3, ⟨34, 54⟩⟩, ⟨5, ⟨1, 9⟩⟩, ⟨6, ⟨1, 10⟩⟩],
  [⟨1, ⟨9, 1⟩⟩, ⟨2, ⟨7, 0⟩⟩, ⟨3, ⟨4, 0⟩⟩],
  [⟨1, ⟨25, 3⟩⟩, ⟨2, ⟨3, 1⟩⟩, ⟨5, ⟨1, 3⟩⟩],
  [⟨1, ⟨27, 1⟩⟩, ⟨2, ⟨4, 0⟩⟩, ⟨5, ⟨1, 1⟩⟩],
  [⟨2, ⟨7, 0⟩⟩, ⟨3, ⟨58, 10⟩⟩, ⟨6, ⟨4, 10⟩⟩]],
  ![[⟨2, ⟨8, 0⟩⟩, ⟨3, ⟨71, 10⟩⟩, ⟨6, ⟨3, 10⟩⟩],
  [⟨1, ⟨2, 0⟩⟩, ⟨2, ⟨16, 0⟩⟩, ⟨3, ⟨11, 0⟩⟩],
  [⟨1, ⟨5, 0⟩⟩, ⟨2, ⟨8, 0⟩⟩, ⟨3, ⟨5, 0⟩⟩],
  [⟨1, ⟨27, 1⟩⟩, ⟨2, ⟨8, 0⟩⟩, ⟨3, ⟨3, 0⟩⟩],
  [⟨2, ⟨16, 0⟩⟩, ⟨3, ⟨130, 10⟩⟩, ⟨6, ⟨13, 21⟩⟩]]]

/-- The late P8 table passes every load and cost check. -/
theorem data_ok : tableOK data = true := by decide +kernel

/-- The seven affine comparisons for the late translated Lev types. -/
def gateData : List RankHigh.Gate := [
  ⟨⟨3, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 7⟩⟩,
  ⟨⟨0, 0⟩, ⟨1, 0⟩, ⟨5, 27⟩, ⟨0, 0⟩⟩,
  ⟨⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 27⟩⟩,
  ⟨⟨0, 0⟩, ⟨6, 0⟩, ⟨9, 13⟩, ⟨0, 0⟩⟩,
  ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 13⟩, ⟨0, 0⟩⟩,
  ⟨⟨0, 0⟩, ⟨5, 0⟩, ⟨15, 27⟩, ⟨0, 0⟩⟩,
  ⟨⟨11, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨23, 55⟩⟩]

/-- Each late translated Lev gate passes at both endpoints. -/
theorem gateData_ok :
    gateData.all (RankHigh.Gate.check (NQ.ofFrac 27 308) (NQ.ofFrac 13 140)) = true := by
  decide +kernel

end Erdos361.Certificates.A10.P8Late
