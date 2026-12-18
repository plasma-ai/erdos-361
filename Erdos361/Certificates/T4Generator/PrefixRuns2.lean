module

public import Erdos361.Certificates.T4Generator.PrefixCap

/-! # The prefix rows of the ledger runs, part 2

The check `prefixOK` on the ledger runs 17 through 33, in its own module
to bound the kernel's memory. -/

@[expose] public section

namespace Erdos361.Certificates.T4Generator

/-- The prefix rows of the ledger runs 17 through 33 pass. -/
theorem prefixRuns2 : ((ledgerRuns.drop 17).take 17).all prefixOK = true := by
  decide +kernel

end Erdos361.Certificates.T4Generator
