module

public import Erdos361.Certificates.T4Generator.SplitTables

/-! # The word splits of the ledger runs, part 1

Generated certificate data. -/

@[expose] public section

namespace Erdos361.Certificates.T4Generator

/-- The word splits of the ledger runs 0 through 16 pass. -/
theorem splitRuns1 :
    (ledgerRuns.take 17).all (runSplitsOK pairTables tripleTables) = true := by
  decide +kernel

end Erdos361.Certificates.T4Generator
