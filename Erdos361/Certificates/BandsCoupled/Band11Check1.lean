module

public import Erdos361.Certificates.BandsCoupled.Band11Data

/-! # Kernel checks 1 of band 11 -/

@[expose] public section

namespace Erdos361.Certificates.BandsCoupled

/-- A kernel check of band 11, estimated 19 s. -/
theorem b11_0_a3_s1_ok :
    altsOK 27720 11 b11_0_top b11_0_a3 20 16 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 20 s. -/
theorem b11_0_a3_s2_ok :
    altsOK 27720 11 b11_0_top b11_0_a3 36 13 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 17 s. -/
theorem b11_0_a3_s3_ok :
    altsOK 27720 11 b11_0_top b11_0_a3 49 10 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 2 s. -/
theorem b11_0_integral_ok :
    integralOK 27720 11 b11_0_top b11_0 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 13 s. -/
theorem b11_0_c0_ok :
    cellsOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_0_top b11_0
      ⟨4081605813, 499999999999⟩ b11_0_c0 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 3 s. -/
theorem b11_1_tabs_ok :
    tablesOK 27720 11 b11_1_top b11_1 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_1_a0_h_ok :
    anchorHeadOK 27720 11 b11_1_a0 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 20 s. -/
theorem b11_1_a0_s0_ok :
    altsOK 27720 11 b11_1_top b11_1_a0 0 26 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 20 s. -/
theorem b11_1_a0_s1_ok :
    altsOK 27720 11 b11_1_top b11_1_a0 26 21 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 19 s. -/
theorem b11_1_a0_s2_ok :
    altsOK 27720 11 b11_1_top b11_1_a0 47 13 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 2 s. -/
theorem b11_1_a0_s3_ok :
    altsOK 27720 11 b11_1_top b11_1_a0 60 1 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_1_a1_h_ok :
    anchorHeadOK 27720 11 b11_1_a1 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 20 s. -/
theorem b11_1_a1_s0_ok :
    altsOK 27720 11 b11_1_top b11_1_a1 0 25 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 19 s. -/
theorem b11_1_a1_s1_ok :
    altsOK 27720 11 b11_1_top b11_1_a1 25 21 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 18 s. -/
theorem b11_1_a1_s2_ok :
    altsOK 27720 11 b11_1_top b11_1_a1 46 17 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 4 s. -/
theorem b11_1_a1_s3_ok :
    altsOK 27720 11 b11_1_top b11_1_a1 63 2 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_1_a2_h_ok :
    anchorHeadOK 27720 11 b11_1_a2 = true := by
  decide +kernel

end Erdos361.Certificates.BandsCoupled
