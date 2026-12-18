module

public import Erdos361.Certificates.T4Generator.Splits

/-! # Rank tables of the pair splits, part 11

Generated certificate data. -/

@[expose] public section

namespace Erdos361.Certificates.T4Generator

/-- Rank tables 40 through 43. -/
def pairTables11 : List PairTable := [
  ⟨6, 2, 1,
    [(⟨3, 15⟩, ⟨1, 15⟩), (⟨2, 10⟩, ⟨2, 10⟩)],
    []⟩,
  ⟨6, 2, 2,
    [(⟨3, 15⟩, ⟨1, 15⟩), (⟨2, 10⟩, ⟨1, 10⟩), (⟨3, 16⟩, ⟨2, 16⟩), (⟨4, 24⟩, ⟨3, 24⟩), (⟨3, 18⟩, ⟨3, 18⟩)],
    []⟩,
  ⟨6, 2, 3,
    [(⟨3, 15⟩, ⟨1, 15⟩), (⟨2, 10⟩, ⟨1, 10⟩), (⟨1, 5⟩, ⟨1, 8⟩), (⟨2, 12⟩, ⟨3, 25⟩), (⟨5, 32⟩, ⟨4, 32⟩), (⟨4, 26⟩, ⟨4, 26⟩)],
    []⟩,
  ⟨6, 3, 2,
    [(⟨5, 25⟩, ⟨1, 25⟩), (⟨3, 15⟩, ⟨1, 15⟩), (⟨2, 10⟩, ⟨1, 10⟩), (⟨3, 16⟩, ⟨2, 16⟩), (⟨4, 28⟩, ⟨4, 28⟩)],
    []⟩]

/-- Every table of part 11 passes. -/
theorem pairTables11_ok : pairTables11.all pairTableOK = true := by
  decide +kernel

end Erdos361.Certificates.T4Generator
