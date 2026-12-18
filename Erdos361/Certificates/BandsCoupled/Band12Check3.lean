module

public import Erdos361.Certificates.BandsCoupled.Band12Data

/-! # Kernel checks 3 of band 12 -/

@[expose] public section

namespace Erdos361.Certificates.BandsCoupled

/-- A kernel check of band 12, estimated 17 s. -/
theorem b12_6_a1_s1_ok :
    altsOK 360360 12 b12_6_top b12_6_a1 4 3 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 20 s. -/
theorem b12_6_a1_s2_ok :
    altsOK 360360 12 b12_6_top b12_6_a1 7 4 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 19 s. -/
theorem b12_6_a1_s3_ok :
    altsOK 360360 12 b12_6_top b12_6_a1 11 3 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 11 s. -/
theorem b12_6_a1_s4_ok :
    altsOK 360360 12 b12_6_top b12_6_a1 14 2 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 19 s. -/
theorem b12_6_a1_s5_ok :
    altsOK 360360 12 b12_6_top b12_6_a1 16 2 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 10 s. -/
theorem b12_6_a1_s6_ok :
    altsOK 360360 12 b12_6_top b12_6_a1 18 2 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 10 s. -/
theorem b12_6_a1_s7_ok :
    altsOK 360360 12 b12_6_top b12_6_a1 20 1 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 17 s. -/
theorem b12_6_a1_s8_ok :
    altsOK 360360 12 b12_6_top b12_6_a1 21 2 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 16 s. -/
theorem b12_6_a1_s9_ok :
    altsOK 360360 12 b12_6_top b12_6_a1 23 3 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 20 s. -/
theorem b12_6_a1_s10_ok :
    altsOK 360360 12 b12_6_top b12_6_a1 26 3 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 19 s. -/
theorem b12_6_a1_s11_ok :
    altsOK 360360 12 b12_6_top b12_6_a1 29 3 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 17 s. -/
theorem b12_6_a1_s12_ok :
    altsOK 360360 12 b12_6_top b12_6_a1 32 3 = true := by
  decide +kernel

end Erdos361.Certificates.BandsCoupled
