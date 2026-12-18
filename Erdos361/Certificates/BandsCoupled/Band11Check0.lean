module

public import Erdos361.Certificates.BandsCoupled.Band11Data

/-! # Kernel checks 0 of band 11 -/

@[expose] public section

namespace Erdos361.Certificates.BandsCoupled

/-- A kernel check of band 11, estimated 3 s. -/
theorem b11_0_tabs_ok :
    tablesOK 27720 11 b11_0_top b11_0 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_0_a0_h_ok :
    anchorHeadOK 27720 11 b11_0_a0 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 20 s. -/
theorem b11_0_a0_s0_ok :
    altsOK 27720 11 b11_0_top b11_0_a0 0 26 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 20 s. -/
theorem b11_0_a0_s1_ok :
    altsOK 27720 11 b11_0_top b11_0_a0 26 21 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 19 s. -/
theorem b11_0_a0_s2_ok :
    altsOK 27720 11 b11_0_top b11_0_a0 47 13 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 2 s. -/
theorem b11_0_a0_s3_ok :
    altsOK 27720 11 b11_0_top b11_0_a0 60 1 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_0_a1_h_ok :
    anchorHeadOK 27720 11 b11_0_a1 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 19 s. -/
theorem b11_0_a1_s0_ok :
    altsOK 27720 11 b11_0_top b11_0_a1 0 24 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 20 s. -/
theorem b11_0_a1_s1_ok :
    altsOK 27720 11 b11_0_top b11_0_a1 24 21 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 19 s. -/
theorem b11_0_a1_s2_ok :
    altsOK 27720 11 b11_0_top b11_0_a1 45 18 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 4 s. -/
theorem b11_0_a1_s3_ok :
    altsOK 27720 11 b11_0_top b11_0_a1 63 2 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_0_a2_h_ok :
    anchorHeadOK 27720 11 b11_0_a2 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 20 s. -/
theorem b11_0_a2_s0_ok :
    altsOK 27720 11 b11_0_top b11_0_a2 0 30 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 19 s. -/
theorem b11_0_a2_s1_ok :
    altsOK 27720 11 b11_0_top b11_0_a2 30 24 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 15 s. -/
theorem b11_0_a2_s2_ok :
    altsOK 27720 11 b11_0_top b11_0_a2 54 14 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_0_a3_h_ok :
    anchorHeadOK 27720 11 b11_0_a3 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 19 s. -/
theorem b11_0_a3_s0_ok :
    altsOK 27720 11 b11_0_top b11_0_a3 0 20 = true := by
  decide +kernel

end Erdos361.Certificates.BandsCoupled
