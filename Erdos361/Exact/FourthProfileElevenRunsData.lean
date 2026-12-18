module

public import Erdos361.Certificates.T4Generator.Donor

/-! # Strict benchmarks and donor floors for the four endpoint runs -/

@[expose] public section

namespace Erdos361.Certificates.T4Generator

/-- Retain the cells and reduce the benchmark by a common positive amount. -/
def reducedRun (r : Run) : Run :=
  { r with benchmark := NQ.tsub r.benchmark ⟨1, 10 ^ 20 - 1⟩ }

/-- Reduce the donor floors enough to pay for the smaller benchmark
in every dual using the prefix row. -/
def reducedDonors (dss : List (List DonorLeaf)) : List (List DonorLeaf) :=
  dss.map fun ds => ds.map fun l => { l with floor := NQ.tsub l.floor ⟨1, 10 ^ 15 - 1⟩ }

end Erdos361.Certificates.T4Generator
