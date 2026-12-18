module

public import Erdos361.Certificates.T4Generator.Splits

/-! # Rank tables of the pair splits, part 8

Generated certificate data. -/

@[expose] public section

namespace Erdos361.Certificates.T4Generator

/-- Rank tables 28 through 31. -/
def pairTables8 : List PairTable := [
  ⟨4, 8, 1,
    [(⟨3, 10⟩, ⟨1, 10⟩), (⟨2, 8⟩, ⟨1, 8⟩), (⟨1, 7⟩, ⟨1, 7⟩)],
    []⟩,
  ⟨5, 1, 1,
    [(⟨4, 16⟩, ⟨1, 16⟩), (⟨3, 12⟩, ⟨2, 12⟩), (⟨4, 18⟩, ⟨3, 18⟩), (⟨1, 4⟩, ⟨4, 24⟩), (⟨6, 30⟩, ⟨5, 30⟩), (⟨5, 25⟩, ⟨5, 25⟩)],
    []⟩,
  ⟨5, 1, 2,
    [(⟨4, 16⟩, ⟨1, 16⟩), (⟨3, 12⟩, ⟨2, 12⟩), (⟨4, 18⟩, ⟨3, 18⟩), (⟨1, 4⟩, ⟨4, 24⟩), (⟨6, 30⟩, ⟨5, 30⟩), (⟨5, 25⟩, ⟨5, 25⟩)],
    []⟩,
  ⟨5, 1, 3,
    [(⟨4, 16⟩, ⟨1, 16⟩), (⟨3, 12⟩, ⟨1, 12⟩), (⟨2, 8⟩, ⟨1, 8⟩), (⟨4, 18⟩, ⟨3, 18⟩), (⟨1, 4⟩, ⟨4, 24⟩), (⟨6, 30⟩, ⟨5, 30⟩), (⟨5, 25⟩, ⟨5, 25⟩)],
    []⟩]

/-- Every table of part 8 passes. -/
theorem pairTables8_ok : pairTables8.all pairTableOK = true := by
  decide +kernel

end Erdos361.Certificates.T4Generator
