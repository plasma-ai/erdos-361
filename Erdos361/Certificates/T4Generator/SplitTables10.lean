module

public import Erdos361.Certificates.T4Generator.Splits

/-! # Rank tables of the pair splits, part 10

Generated certificate data. -/

@[expose] public section

namespace Erdos361.Certificates.T4Generator

/-- Rank tables 36 through 39. -/
def pairTables10 : List PairTable := [
  ⟨5, 3, 2,
    [(⟨4, 16⟩, ⟨1, 16⟩), (⟨3, 12⟩, ⟨1, 12⟩), (⟨2, 8⟩, ⟨1, 8⟩), (⟨3, 16⟩, ⟨2, 16⟩), (⟨4, 22⟩, ⟨3, 22⟩), (⟨3, 18⟩, ⟨3, 18⟩)],
    [⟨16, 4, 3, 2⟩]⟩,
  ⟨5, 5, 1,
    [(⟨4, 16⟩, ⟨1, 16⟩), (⟨3, 12⟩, ⟨1, 12⟩), (⟨2, 8⟩, ⟨1, 8⟩), (⟨3, 16⟩, ⟨2, 16⟩), (⟨2, 12⟩, ⟨2, 12⟩)],
    []⟩,
  ⟨5, 7, 1,
    [(⟨4, 16⟩, ⟨1, 16⟩), (⟨3, 12⟩, ⟨1, 12⟩), (⟨2, 8⟩, ⟨1, 8⟩), (⟨1, 7⟩, ⟨1, 7⟩)],
    []⟩,
  ⟨6, 1, 1,
    [(⟨5, 25⟩, ⟨1, 25⟩), (⟨3, 15⟩, ⟨3, 15⟩)],
    []⟩]

/-- Every table of part 10 passes. -/
theorem pairTables10_ok : pairTables10.all pairTableOK = true := by
  decide +kernel

end Erdos361.Certificates.T4Generator
