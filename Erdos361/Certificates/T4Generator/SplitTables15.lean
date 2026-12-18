module

public import Erdos361.Certificates.T4Generator.Splits

/-! # Rank tables of the pair splits, part 15

Generated certificate data. -/

@[expose] public section

namespace Erdos361.Certificates.T4Generator

/-- Rank tables 56 through 59. -/
def pairTables15 : List PairTable := [
  ⟨8, 2, 2,
    [(⟨2, 10⟩, ⟨1, 10⟩), (⟨3, 22⟩, ⟨3, 22⟩)],
    []⟩,
  ⟨8, 3, 2,
    [(⟨2, 10⟩, ⟨1, 10⟩), (⟨1, 7⟩, ⟨1, 7⟩)],
    []⟩,
  ⟨9, 1, 2,
    [(⟨2, 10⟩, ⟨1, 10⟩), (⟨3, 21⟩, ⟨3, 21⟩)],
    []⟩,
  ⟨10, 2, 1,
    [(⟨2, 12⟩, ⟨1, 12⟩), (⟨1, 7⟩, ⟨1, 7⟩)],
    []⟩]

/-- Every table of part 15 passes. -/
theorem pairTables15_ok : pairTables15.all pairTableOK = true := by
  decide +kernel

end Erdos361.Certificates.T4Generator
