module

public import Erdos361.Certificates.BandsCoupled.Band10Data

/-! # Kernel checks 0 of band 10 -/

@[expose] public section

namespace Erdos361.Certificates.BandsCoupled

/-- A kernel check of band 10, estimated 4 s. -/
theorem b10_0_tabs_ok :
    tablesOK 27720 10 b10_0_top b10_0 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 0 s. -/
theorem b10_0_a0_h_ok :
    anchorHeadOK 27720 10 b10_0_a0 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 20 s. -/
theorem b10_0_a0_s0_ok :
    altsOK 27720 10 b10_0_top b10_0_a0 0 15 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 19 s. -/
theorem b10_0_a0_s1_ok :
    altsOK 27720 10 b10_0_top b10_0_a0 15 13 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 19 s. -/
theorem b10_0_a0_s2_ok :
    altsOK 27720 10 b10_0_top b10_0_a0 28 11 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 20 s. -/
theorem b10_0_a0_s3_ok :
    altsOK 27720 10 b10_0_top b10_0_a0 39 10 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 18 s. -/
theorem b10_0_a0_s4_ok :
    altsOK 27720 10 b10_0_top b10_0_a0 49 8 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 17 s. -/
theorem b10_0_a0_s5_ok :
    altsOK 27720 10 b10_0_top b10_0_a0 57 6 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 4 s. -/
theorem b10_0_a0_s6_ok :
    altsOK 27720 10 b10_0_top b10_0_a0 63 1 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 0 s. -/
theorem b10_0_a1_h_ok :
    anchorHeadOK 27720 10 b10_0_a1 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 19 s. -/
theorem b10_0_a1_s0_ok :
    altsOK 27720 10 b10_0_top b10_0_a1 0 13 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 18 s. -/
theorem b10_0_a1_s1_ok :
    altsOK 27720 10 b10_0_top b10_0_a1 13 10 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 20 s. -/
theorem b10_0_a1_s2_ok :
    altsOK 27720 10 b10_0_top b10_0_a1 23 11 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 19 s. -/
theorem b10_0_a1_s3_ok :
    altsOK 27720 10 b10_0_top b10_0_a1 34 7 = true := by
  decide +kernel

end Erdos361.Certificates.BandsCoupled
