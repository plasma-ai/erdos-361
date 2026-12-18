module

public import Erdos361.Certificates.T4Generator.HighRateCases6

/-! # The order check at `6` copies, part 1

Generated certificate data. -/

@[expose] public section

namespace Erdos361.Certificates.T4Generator

/-- The orders 0 through 26 at `6` copies pass. -/
theorem highOrders6_1 :
    (List.range' 0 27).all (highOrderOK 6 2 11 highCases6) = true := by
  decide +kernel

end Erdos361.Certificates.T4Generator
