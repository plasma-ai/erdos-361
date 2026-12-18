module

public import Erdos361.Certificates.T4Generator.Splits

/-! # Rank tables of the pair splits, part 4

Generated certificate data. -/

@[expose] public section

namespace Erdos361.Certificates.T4Generator

/-- Rank tables 12 through 15. -/
def pairTables4 : List PairTable := [
  ⟨4, 1, 1,
    [(⟨5, 17⟩, ⟨1, 17⟩), (⟨3, 10⟩, ⟨2, 10⟩), (⟨4, 16⟩, ⟨4, 16⟩)],
    [⟨16, 4, 4, 3⟩, ⟨16, 8, 4, 3⟩]⟩,
  ⟨4, 1, 2,
    [(⟨5, 17⟩, ⟨1, 17⟩), (⟨3, 10⟩, ⟨2, 10⟩), (⟨3, 12⟩, ⟨5, 25⟩), (⟨5, 21⟩, ⟨5, 21⟩)],
    [⟨13, 1, 3, 3⟩, ⟨16, 4, 4, 3⟩, ⟨17, 1, 4, 4⟩]⟩,
  ⟨4, 1, 3,
    [(⟨5, 17⟩, ⟨1, 17⟩), (⟨3, 10⟩, ⟨1, 10⟩), (⟨5, 18⟩, ⟨2, 18⟩), (⟨1, 3⟩, ⟨1, 7⟩), (⟨7, 28⟩, ⟨4, 28⟩), (⟨6, 24⟩, ⟨4, 24⟩), (⟨3, 12⟩, ⟨5, 25⟩), (⟨5, 21⟩, ⟨5, 21⟩)],
    [⟨17, 1, 4, 3⟩]⟩,
  ⟨4, 2, 1,
    [(⟨3, 10⟩, ⟨1, 10⟩), (⟨4, 16⟩, ⟨2, 16⟩), (⟨3, 12⟩, ⟨2, 12⟩), (⟨4, 18⟩, ⟨3, 18⟩), (⟨1, 4⟩, ⟨4, 24⟩), (⟨6, 30⟩, ⟨5, 30⟩), (⟨7, 36⟩, ⟨6, 36⟩), (⟨3, 15⟩, ⟨3, 15⟩)],
    []⟩]

/-- Every table of part 4 passes. -/
theorem pairTables4_ok : pairTables4.all pairTableOK = true := by
  decide +kernel

end Erdos361.Certificates.T4Generator
