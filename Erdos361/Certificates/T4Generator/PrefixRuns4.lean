module

public import Erdos361.Certificates.T4Generator.PrefixCap

/-! # The prefix rows of the ledger runs, part 4

The check `prefixOK` on the ledger runs 51 on, in its own module
to bound the kernel's memory. -/

@[expose] public section

namespace Erdos361.Certificates.T4Generator

/-- The prefix rows of the ledger runs 51 on pass. -/
theorem prefixRuns4 : (((ledgerRuns.drop 17).drop 17).drop 17).all prefixOK = true := by
  decide +kernel

end Erdos361.Certificates.T4Generator
