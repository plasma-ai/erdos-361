module

public import Erdos361.Certificates.T4Generator.Splits

/-! # Rank tables of the pair splits, part 9

Generated certificate data. -/

@[expose] public section

namespace Erdos361.Certificates.T4Generator

/-- Rank tables 32 through 35. -/
def pairTables9 : List PairTable := [
  ⟨5, 2, 2,
    [(⟨4, 16⟩, ⟨1, 16⟩), (⟨3, 12⟩, ⟨1, 12⟩), (⟨2, 8⟩, ⟨1, 8⟩), (⟨5, 25⟩, ⟨3, 25⟩), (⟨2, 10⟩, ⟨3, 21⟩), (⟨4, 22⟩, ⟨4, 22⟩)],
    [⟨16, 4, 3, 2⟩, ⟨17, 1, 3, 3⟩]⟩,
  ⟨5, 2, 3,
    [(⟨4, 16⟩, ⟨1, 16⟩), (⟨3, 12⟩, ⟨1, 12⟩), (⟨2, 8⟩, ⟨1, 8⟩), (⟨5, 25⟩, ⟨3, 25⟩), (⟨2, 10⟩, ⟨3, 21⟩), (⟨4, 22⟩, ⟨4, 22⟩)],
    [⟨16, 4, 3, 2⟩]⟩,
  ⟨5, 2, 4,
    [(⟨4, 16⟩, ⟨1, 16⟩), (⟨3, 12⟩, ⟨1, 12⟩), (⟨2, 8⟩, ⟨1, 8⟩), (⟨5, 25⟩, ⟨3, 25⟩), (⟨2, 10⟩, ⟨4, 32⟩), (⟨7, 39⟩, ⟨1, 7⟩), (⟨5, 28⟩, ⟨4, 28⟩), (⟨1, 5⟩, ⟨5, 35⟩), (⟨8, 48⟩, ⟨1, 6⟩), (⟨6, 36⟩, ⟨6, 36⟩)],
    [⟨16, 4, 3, 2⟩]⟩,
  ⟨5, 3, 1,
    [(⟨4, 16⟩, ⟨1, 16⟩), (⟨3, 12⟩, ⟨1, 12⟩), (⟨2, 8⟩, ⟨1, 8⟩), (⟨2, 10⟩, ⟨2, 10⟩)],
    [⟨16, 4, 3, 2⟩]⟩]

/-- Every table of part 9 passes. -/
theorem pairTables9_ok : pairTables9.all pairTableOK = true := by
  decide +kernel

end Erdos361.Certificates.T4Generator
