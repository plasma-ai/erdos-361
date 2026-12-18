module

public import Erdos361.Certificates.T4Generator.Splits

/-! # Rank tables of the pair splits, part 16

Generated certificate data. -/

@[expose] public section

namespace Erdos361.Certificates.T4Generator

/-- Rank tables 60 through 60. -/
def pairTables16 : List PairTable := [
  ⟨11, 1, 1,
    [(⟨2, 12⟩, ⟨1, 12⟩), (⟨1, 7⟩, ⟨1, 7⟩)],
    []⟩]

/-- Every table of part 16 passes. -/
theorem pairTables16_ok : pairTables16.all pairTableOK = true := by
  decide +kernel

end Erdos361.Certificates.T4Generator
