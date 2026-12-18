module

public import Erdos361.Certificates.T4Generator.Splits

/-! # Rank tables of the pair splits, part 3

Generated certificate data. -/

@[expose] public section

namespace Erdos361.Certificates.T4Generator

/-- Rank tables 8 through 11. -/
def pairTables3 : List PairTable := [
  ⟨3, 3, 1,
    [(⟨3, 7⟩, ⟨1, 7⟩), (⟨3, 10⟩, ⟨2, 10⟩), (⟨5, 25⟩, ⟨5, 25⟩)],
    []⟩,
  ⟨3, 4, 1,
    [(⟨3, 7⟩, ⟨1, 7⟩), (⟨3, 12⟩, ⟨2, 12⟩), (⟨4, 18⟩, ⟨3, 18⟩), (⟨3, 15⟩, ⟨3, 15⟩)],
    []⟩,
  ⟨3, 4, 2,
    [(⟨3, 7⟩, ⟨1, 7⟩), (⟨3, 12⟩, ⟨2, 12⟩), (⟨4, 18⟩, ⟨3, 18⟩), (⟨4, 22⟩, ⟨4, 22⟩)],
    [⟨16, 4, 3, 3⟩, ⟨17, 1, 3, 3⟩]⟩,
  ⟨4, 1, 1,
    [(⟨3, 10⟩, ⟨2, 10⟩), (⟨4, 16⟩, ⟨4, 16⟩)],
    [⟨16, 4, 4, 3⟩, ⟨16, 8, 4, 3⟩, ⟨18, 6, 5, 1⟩]⟩]

/-- Every table of part 3 passes. -/
theorem pairTables3_ok : pairTables3.all pairTableOK = true := by
  decide +kernel

end Erdos361.Certificates.T4Generator
