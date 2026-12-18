module

public import Erdos361.Certificates.BandsCoupled.Band10Data

/-! # Kernel checks 4 of band 10 -/

@[expose] public section

namespace Erdos361.Certificates.BandsCoupled

/-- A kernel check of band 10, estimated 18 s. -/
theorem b10_2_a0_s0_ok :
    altsOK 27720 10 b10_2_top b10_2_a0 0 5 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 18 s. -/
theorem b10_2_a0_s1_ok :
    altsOK 27720 10 b10_2_top b10_2_a0 5 5 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 20 s. -/
theorem b10_2_a0_s2_ok :
    altsOK 27720 10 b10_2_top b10_2_a0 10 4 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 18 s. -/
theorem b10_2_a0_s3_ok :
    altsOK 27720 10 b10_2_top b10_2_a0 14 5 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 18 s. -/
theorem b10_2_a0_s4_ok :
    altsOK 27720 10 b10_2_top b10_2_a0 19 4 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 20 s. -/
theorem b10_2_a0_s5_ok :
    altsOK 27720 10 b10_2_top b10_2_a0 23 4 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 19 s. -/
theorem b10_2_a0_s6_ok :
    altsOK 27720 10 b10_2_top b10_2_a0 27 4 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 20 s. -/
theorem b10_2_a0_s7_ok :
    altsOK 27720 10 b10_2_top b10_2_a0 31 3 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 17 s. -/
theorem b10_2_a0_s8_ok :
    altsOK 27720 10 b10_2_top b10_2_a0 34 4 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 15 s. -/
theorem b10_2_a0_s9_ok :
    altsOK 27720 10 b10_2_top b10_2_a0 38 2 = true := by
  decide +kernel

end Erdos361.Certificates.BandsCoupled
