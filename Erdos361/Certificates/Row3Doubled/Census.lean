module

public import Erdos361.Certificates.Row3Doubled.Checker

/-! # The doubled pair of ranges B and C of row 3: the census

Every census order passes `orderOK`: each cardinality of occupied labels other than the mixed
cases fits `e μ` by the floors of repeated ranks and the paired ranks. -/

@[expose] public section

namespace Erdos361.Certificates.Row3Doubled

set_option maxRecDepth 64000 in
theorem census_checked : censusOrders.all orderOK = true := by decide +kernel

end Erdos361.Certificates.Row3Doubled
