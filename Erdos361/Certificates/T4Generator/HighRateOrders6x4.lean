module

public import Erdos361.Certificates.T4Generator.HighRateCases6

/-! # The order check at `6` copies, part 4

Generated certificate data. -/

@[expose] public section

namespace Erdos361.Certificates.T4Generator

/-- The orders 28 through 44 at `6` copies pass. -/
theorem highOrders6_4 :
    (List.range' 28 17).all (highOrderOK 6 2 11 highCases6) = true := by
  decide +kernel

end Erdos361.Certificates.T4Generator
