module

public import Erdos361.Certificates.T4Generator.Donor
public import Erdos361.Certificates.T4Generator.Ledgers

/-! # The donor leaves of the ledger runs, part 11

Generated certificate data. -/

@[expose] public section

namespace Erdos361.Certificates.T4Generator

/-- The donor leaves of `outer30`, by cell. -/
def outer30Donors : List (List DonorLeaf) := [
  [],
  [],
  [],
  [⟨⟨1101, 93499⟩, [(2, ⟨1, 0⟩), (4, ⟨1, 0⟩)], 4,
    [((1, 1, 0, 0), .split (.split (.dual [(1, 2)] [(2, ⟨1, 0⟩), (4, ⟨1, 0⟩)] [[(7, 4), (8, 3), (9, 2), (8, 2), (7, 3), (6, 4), (5, 5), (4, 6), (3, 7), (2, 8), (1, 9), (4, 4), (2, 7), (3, 5), (4, 3), (4, 2), (3, 4), (2, 6), (1, 8)]]) (.straddle)) (.straddle)),
      ((1, 2, 0, 0), .split (.straddle) (.straddle))]⟩],
  [],
  []]

/-- Every donor leaf of `outer30` passes. -/
theorem outer30_donorsOK : runDonorsOK outer30 outer30Donors = true := by
  decide +kernel

end Erdos361.Certificates.T4Generator
