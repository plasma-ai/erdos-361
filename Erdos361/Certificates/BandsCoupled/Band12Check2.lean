module

public import Erdos361.Certificates.BandsCoupled.Band12Data

/-! # Kernel checks 2 of band 12 -/

@[expose] public section

namespace Erdos361.Certificates.BandsCoupled

/-- A kernel check of band 12, estimated 19 s. -/
theorem b12_6_a0_s9_ok :
    altsOK 360360 12 b12_6_top b12_6_a0 29 3 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 14 s. -/
theorem b12_6_a0_s10_ok :
    altsOK 360360 12 b12_6_top b12_6_a0 32 3 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 18 s. -/
theorem b12_6_a0_s11_ok :
    altsOK 360360 12 b12_6_top b12_6_a0 35 4 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 18 s. -/
theorem b12_6_a0_s12_ok :
    altsOK 360360 12 b12_6_top b12_6_a0 39 3 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 13 s. -/
theorem b12_6_a0_s13_ok :
    altsOK 360360 12 b12_6_top b12_6_a0 42 3 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 14 s. -/
theorem b12_6_a0_s14_ok :
    altsOK 360360 12 b12_6_top b12_6_a0 45 2 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 9 s. -/
theorem b12_6_a0_s15_ok :
    altsOK 360360 12 b12_6_top b12_6_a0 47 1 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 17 s. -/
theorem b12_6_a0_s16_ok :
    altsOK 360360 12 b12_6_top b12_6_a0 48 2 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 16 s. -/
theorem b12_6_a0_s17_ok :
    altsOK 360360 12 b12_6_top b12_6_a0 50 3 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 18 s. -/
theorem b12_6_a0_s18_ok :
    altsOK 360360 12 b12_6_top b12_6_a0 53 3 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 9 s. -/
theorem b12_6_a0_s19_ok :
    altsOK 360360 12 b12_6_top b12_6_a0 56 4 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 0 s. -/
theorem b12_6_a1_h_ok :
    anchorHeadOK 360360 12 b12_6_a1 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 18 s. -/
theorem b12_6_a1_s0_ok :
    altsOK 360360 12 b12_6_top b12_6_a1 0 4 = true := by
  decide +kernel

end Erdos361.Certificates.BandsCoupled
