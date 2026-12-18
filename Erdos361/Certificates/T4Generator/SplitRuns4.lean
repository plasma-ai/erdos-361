module

public import Erdos361.Certificates.T4Generator.SplitTables

/-! # The word splits of the ledger runs, part 4

Generated certificate data. -/

@[expose] public section

namespace Erdos361.Certificates.T4Generator

/-- The word splits of the ledger runs 51 through 66 pass. -/
theorem splitRuns4 :
    (((ledgerRuns.drop 17).drop 17).drop 17).all (runSplitsOK pairTables tripleTables) = true := by
  decide +kernel

end Erdos361.Certificates.T4Generator
