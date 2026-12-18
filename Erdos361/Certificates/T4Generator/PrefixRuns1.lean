module

public import Erdos361.Certificates.T4Generator.PrefixCap

/-! # The prefix rows of the ledger runs, part 1

The check `prefixOK` on the ledger runs 0 through 16, in its own module
to bound the kernel's memory. -/

@[expose] public section

namespace Erdos361.Certificates.T4Generator

/-- The prefix rows of the ledger runs 0 through 16 pass. -/
theorem prefixRuns1 : (ledgerRuns.take 17).all prefixOK = true := by
  decide +kernel

end Erdos361.Certificates.T4Generator
