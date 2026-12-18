module

public import Erdos361.Certificates.Row17DenseNormalize.Checker

/-! # Checked unit-witness enumeration -/

@[expose] public section

namespace Erdos361.Certificates.Row17DenseNormalize

theorem data_ok : dataOK = true := by decide +kernel

end Erdos361.Certificates.Row17DenseNormalize
