module

public import Erdos361.Certificates.T4Generator.Splits

/-! # Rank tables of the pair splits, part 6

Generated certificate data. -/

@[expose] public section

namespace Erdos361.Certificates.T4Generator

/-- Rank tables 20 through 23. -/
def pairTables6 : List PairTable := [
  ⟨4, 3, 5,
    [(⟨5, 17⟩, ⟨1, 17⟩), (⟨3, 10⟩, ⟨1, 10⟩), (⟨2, 8⟩, ⟨1, 8⟩), (⟨5, 23⟩, ⟨1, 7⟩), (⟨6, 30⟩, ⟨4, 30⟩), (⟨5, 26⟩, ⟨4, 26⟩), (⟨6, 36⟩, ⟨6, 36⟩)],
    []⟩,
  ⟨4, 4, 1,
    [(⟨3, 10⟩, ⟨1, 10⟩), (⟨2, 8⟩, ⟨1, 8⟩), (⟨2, 10⟩, ⟨2, 10⟩)],
    [⟨16, 4, 3, 2⟩]⟩,
  ⟨4, 4, 2,
    [(⟨3, 10⟩, ⟨1, 10⟩), (⟨2, 8⟩, ⟨1, 8⟩), (⟨3, 16⟩, ⟨2, 16⟩), (⟨4, 22⟩, ⟨3, 22⟩), (⟨3, 18⟩, ⟨3, 18⟩)],
    [⟨16, 4, 3, 2⟩]⟩,
  ⟨4, 4, 3,
    [(⟨3, 10⟩, ⟨1, 10⟩), (⟨2, 8⟩, ⟨1, 8⟩), (⟨4, 22⟩, ⟨3, 22⟩), (⟨3, 18⟩, ⟨3, 18⟩)],
    [⟨16, 4, 3, 2⟩]⟩]

/-- Every table of part 6 passes. -/
theorem pairTables6_ok : pairTables6.all pairTableOK = true := by
  decide +kernel

end Erdos361.Certificates.T4Generator
