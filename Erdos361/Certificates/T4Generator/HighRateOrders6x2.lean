module

public import Erdos361.Certificates.T4Generator.HighRateCases6

/-! # The order check at `6` copies, part 2

Generated certificate data. -/

@[expose] public section

namespace Erdos361.Certificates.T4Generator

/-- The target classes 0 through 13 at the order 27 at `6` copies pass. -/
theorem highOrders6_2 :
    (List.range' 0 14).all (highClassOK 6 2 11 highCases6 27) = true := by
  decide +kernel

end Erdos361.Certificates.T4Generator
