module

public import Erdos361.Certificates.T4Generator.Splits

/-! # Rank tables of the pair splits, part 7

Generated certificate data. -/

@[expose] public section

namespace Erdos361.Certificates.T4Generator

/-- Rank tables 24 through 27. -/
def pairTables7 : List PairTable := [
  ⟨4, 5, 2,
    [(⟨5, 17⟩, ⟨1, 17⟩), (⟨3, 10⟩, ⟨1, 10⟩), (⟨2, 8⟩, ⟨1, 8⟩), (⟨3, 16⟩, ⟨2, 16⟩), (⟨1, 5⟩, ⟨1, 7⟩), (⟨4, 28⟩, ⟨4, 28⟩)],
    [⟨16, 4, 3, 2⟩]⟩,
  ⟨4, 5, 3,
    [(⟨5, 17⟩, ⟨1, 17⟩), (⟨3, 10⟩, ⟨1, 10⟩), (⟨2, 8⟩, ⟨1, 8⟩), (⟨1, 5⟩, ⟨1, 7⟩), (⟨4, 28⟩, ⟨4, 28⟩)],
    [⟨16, 4, 3, 2⟩]⟩,
  ⟨4, 6, 1,
    [(⟨3, 10⟩, ⟨1, 10⟩), (⟨2, 8⟩, ⟨1, 8⟩), (⟨3, 16⟩, ⟨2, 16⟩), (⟨2, 12⟩, ⟨2, 12⟩)],
    []⟩,
  ⟨4, 6, 3,
    [(⟨3, 10⟩, ⟨1, 10⟩), (⟨2, 8⟩, ⟨1, 8⟩), (⟨3, 22⟩, ⟨3, 22⟩)],
    []⟩]

/-- Every table of part 7 passes. -/
theorem pairTables7_ok : pairTables7.all pairTableOK = true := by
  decide +kernel

end Erdos361.Certificates.T4Generator
