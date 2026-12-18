module

public import Erdos361.Certificates.T4Generator.Splits

/-! # Rank tables of the pair splits, part 13

Generated certificate data. -/

@[expose] public section

namespace Erdos361.Certificates.T4Generator

/-- Rank tables 48 through 51. -/
def pairTables13 : List PairTable := [
  ⟨6, 6, 1,
    [(⟨3, 15⟩, ⟨1, 15⟩), (⟨2, 10⟩, ⟨1, 10⟩), (⟨1, 7⟩, ⟨1, 7⟩)],
    []⟩,
  ⟨6, 6, 2,
    [(⟨3, 15⟩, ⟨1, 15⟩), (⟨2, 10⟩, ⟨1, 10⟩), (⟨1, 7⟩, ⟨1, 7⟩)],
    []⟩,
  ⟨7, 1, 2,
    [(⟨3, 15⟩, ⟨1, 15⟩), (⟨2, 10⟩, ⟨1, 10⟩), (⟨3, 16⟩, ⟨2, 16⟩), (⟨4, 24⟩, ⟨3, 24⟩), (⟨3, 18⟩, ⟨3, 18⟩)],
    []⟩,
  ⟨7, 3, 1,
    [(⟨3, 15⟩, ⟨1, 15⟩), (⟨2, 10⟩, ⟨1, 10⟩), (⟨3, 18⟩, ⟨2, 18⟩), (⟨2, 12⟩, ⟨2, 12⟩)],
    []⟩]

/-- Every table of part 13 passes. -/
theorem pairTables13_ok : pairTables13.all pairTableOK = true := by
  decide +kernel

end Erdos361.Certificates.T4Generator
