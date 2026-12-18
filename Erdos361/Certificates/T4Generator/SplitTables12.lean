module

public import Erdos361.Certificates.T4Generator.Splits

/-! # Rank tables of the pair splits, part 12

Generated certificate data. -/

@[expose] public section

namespace Erdos361.Certificates.T4Generator

/-- Rank tables 44 through 47. -/
def pairTables12 : List PairTable := [
  ⟨6, 3, 3,
    [(⟨5, 25⟩, ⟨1, 25⟩), (⟨3, 15⟩, ⟨1, 15⟩), (⟨2, 10⟩, ⟨1, 10⟩), (⟨1, 5⟩, ⟨1, 8⟩), (⟨2, 12⟩, ⟨3, 25⟩), (⟨4, 28⟩, ⟨4, 28⟩)],
    []⟩,
  ⟨6, 4, 1,
    [(⟨3, 15⟩, ⟨1, 15⟩), (⟨2, 10⟩, ⟨1, 10⟩), (⟨3, 18⟩, ⟨2, 18⟩), (⟨2, 12⟩, ⟨2, 12⟩)],
    []⟩,
  ⟨6, 4, 2,
    [(⟨3, 15⟩, ⟨1, 15⟩), (⟨2, 10⟩, ⟨1, 10⟩), (⟨3, 18⟩, ⟨2, 18⟩), (⟨3, 22⟩, ⟨3, 22⟩)],
    []⟩,
  ⟨6, 4, 3,
    [(⟨3, 15⟩, ⟨1, 15⟩), (⟨2, 10⟩, ⟨1, 10⟩), (⟨4, 28⟩, ⟨3, 28⟩), (⟨1, 7⟩, ⟨1, 7⟩)],
    []⟩]

/-- Every table of part 12 passes. -/
theorem pairTables12_ok : pairTables12.all pairTableOK = true := by
  decide +kernel

end Erdos361.Certificates.T4Generator
