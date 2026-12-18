module

public import Erdos361.Certificates.T4Generator.Splits

/-! # Rank tables of the pair splits, part 5

Generated certificate data. -/

@[expose] public section

namespace Erdos361.Certificates.T4Generator

/-- Rank tables 16 through 19. -/
def pairTables5 : List PairTable := [
  ⟨4, 2, 2,
    [(⟨3, 10⟩, ⟨1, 10⟩), (⟨4, 16⟩, ⟨2, 16⟩), (⟨3, 12⟩, ⟨2, 12⟩), (⟨4, 18⟩, ⟨3, 18⟩), (⟨1, 4⟩, ⟨4, 24⟩), (⟨6, 30⟩, ⟨5, 30⟩), (⟨7, 36⟩, ⟨6, 36⟩), (⟨8, 42⟩, ⟨7, 42⟩), (⟨5, 26⟩, ⟨5, 26⟩)],
    [⟨16, 4, 3, 3⟩]⟩,
  ⟨4, 2, 3,
    [(⟨3, 10⟩, ⟨1, 10⟩), (⟨4, 16⟩, ⟨2, 16⟩), (⟨5, 22⟩, ⟨3, 22⟩), (⟨4, 18⟩, ⟨3, 18⟩), (⟨1, 4⟩, ⟨4, 24⟩), (⟨6, 30⟩, ⟨5, 30⟩), (⟨7, 36⟩, ⟨6, 36⟩), (⟨8, 42⟩, ⟨7, 42⟩), (⟨5, 26⟩, ⟨5, 26⟩)],
    []⟩,
  ⟨4, 2, 4,
    [(⟨3, 10⟩, ⟨1, 10⟩), (⟨7, 30⟩, ⟨3, 30⟩), (⟨2, 8⟩, ⟨1, 8⟩), (⟨5, 22⟩, ⟨3, 22⟩), (⟨6, 28⟩, ⟨4, 28⟩), (⟨1, 4⟩, ⟨4, 24⟩), (⟨6, 30⟩, ⟨5, 30⟩), (⟨7, 36⟩, ⟨6, 36⟩), (⟨8, 42⟩, ⟨7, 42⟩), (⟨5, 26⟩, ⟨5, 26⟩)],
    []⟩,
  ⟨4, 3, 1,
    [(⟨5, 17⟩, ⟨1, 17⟩), (⟨3, 10⟩, ⟨1, 10⟩), (⟨4, 16⟩, ⟨2, 16⟩), (⟨3, 12⟩, ⟨2, 12⟩), (⟨3, 15⟩, ⟨3, 15⟩)],
    []⟩]

/-- Every table of part 5 passes. -/
theorem pairTables5_ok : pairTables5.all pairTableOK = true := by
  decide +kernel

end Erdos361.Certificates.T4Generator
