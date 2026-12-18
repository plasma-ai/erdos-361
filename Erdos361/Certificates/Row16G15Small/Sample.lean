module

public import Erdos361.Certificates.Row16G15Small.Checker

/-! # The order-nine target `3` -/

@[expose] public section

namespace Erdos361.Certificates.Row16G15Small

/-- One order-nine target covers all eight pair-omitting half supports. -/
theorem nine_sample_ok : nineTargetOK 3 = true := by decide +kernel

end Erdos361.Certificates.Row16G15Small
