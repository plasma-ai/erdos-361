module

public import Erdos361.Certificates.T4Generator.PrefixCap

/-! # The prefix rows of the ledger runs, part 3

The check `prefixOK` on the ledger runs 34 through 50, in its own module
to bound the kernel's memory. -/

@[expose] public section

namespace Erdos361.Certificates.T4Generator

/-- The prefix rows of the ledger runs 34 through 50 pass. -/
theorem prefixRuns3 : (((ledgerRuns.drop 17).drop 17).take 17).all prefixOK = true := by
  decide +kernel

end Erdos361.Certificates.T4Generator
