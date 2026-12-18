module

public import Erdos361.Certificates.T4Generator.Splits

/-! # Rank tables of the pair splits, part 14

Generated certificate data. -/

@[expose] public section

namespace Erdos361.Certificates.T4Generator

/-- Rank tables 52 through 55. -/
def pairTables14 : List PairTable := [
  ⟨7, 3, 2,
    [(⟨3, 15⟩, ⟨1, 15⟩), (⟨2, 10⟩, ⟨1, 10⟩), (⟨3, 18⟩, ⟨2, 18⟩), (⟨3, 21⟩, ⟨3, 21⟩)],
    []⟩,
  ⟨7, 4, 2,
    [(⟨3, 15⟩, ⟨1, 15⟩), (⟨2, 10⟩, ⟨1, 10⟩), (⟨4, 30⟩, ⟨3, 30⟩), (⟨1, 7⟩, ⟨1, 7⟩)],
    []⟩,
  ⟨8, 1, 1,
    [(⟨2, 10⟩, ⟨2, 10⟩)],
    []⟩,
  ⟨8, 1, 2,
    [(⟨2, 10⟩, ⟨1, 10⟩), (⟨3, 18⟩, ⟨2, 18⟩), (⟨4, 28⟩, ⟨4, 28⟩)],
    []⟩]

/-- Every table of part 14 passes. -/
theorem pairTables14_ok : pairTables14.all pairTableOK = true := by
  decide +kernel

end Erdos361.Certificates.T4Generator
