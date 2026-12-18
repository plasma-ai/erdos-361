module

public import Erdos361.Certificates.T4Generator.PrefixData
public import Erdos361.Certificates.T4Generator.SplitRuns1
public import Erdos361.Certificates.T4Generator.SplitRuns2
public import Erdos361.Certificates.T4Generator.SplitRuns3
public import Erdos361.Certificates.T4Generator.SplitRuns4

/-! # The word splits of the row 19 ledger runs

Generated certificate data. -/

@[expose] public section

namespace Erdos361.Certificates.T4Generator

/-- **The ledger word splits.** Every split of the ledger runs is a checked pair split or a
checked three-input split. -/
theorem ledgerRuns_splitsOK : ledgerRuns.all (runSplitsOK pairTables tripleTables) = true :=
  all_of_take_drop 17 splitRuns1 (all_of_take_drop 17 splitRuns2 (all_of_take_drop 17 splitRuns3 splitRuns4))

end Erdos361.Certificates.T4Generator
