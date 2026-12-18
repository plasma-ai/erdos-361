module

public import Erdos361.Certificates.T4Generator.HighRateCases5

/-! # The order check at `5` copies, part 1

Generated certificate data. -/

@[expose] public section

namespace Erdos361.Certificates.T4Generator

/-- The orders 0 through 21 at `5` copies pass. -/
theorem highOrders5_1 :
    (List.range' 0 22).all (highOrderOK 5 2 9 highCases5) = true := by
  decide +kernel

end Erdos361.Certificates.T4Generator
