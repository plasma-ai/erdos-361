module

public import Erdos361.Certificates.BandsCoupled.Band10Data

/-! # Kernel checks 1 of band 10 -/

@[expose] public section

namespace Erdos361.Certificates.BandsCoupled

/-- A kernel check of band 10, estimated 18 s. -/
theorem b10_0_a1_s4_ok :
    altsOK 27720 10 b10_0_top b10_0_a1 41 7 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 17 s. -/
theorem b10_0_a1_s5_ok :
    altsOK 27720 10 b10_0_top b10_0_a1 48 8 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 14 s. -/
theorem b10_0_a1_s6_ok :
    altsOK 27720 10 b10_0_top b10_0_a1 56 3 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 0 s. -/
theorem b10_0_a2_h_ok :
    anchorHeadOK 27720 10 b10_0_a2 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 20 s. -/
theorem b10_0_a2_s0_ok :
    altsOK 27720 10 b10_0_top b10_0_a2 0 13 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 20 s. -/
theorem b10_0_a2_s1_ok :
    altsOK 27720 10 b10_0_top b10_0_a2 13 12 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 20 s. -/
theorem b10_0_a2_s2_ok :
    altsOK 27720 10 b10_0_top b10_0_a2 25 10 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 19 s. -/
theorem b10_0_a2_s3_ok :
    altsOK 27720 10 b10_0_top b10_0_a2 35 9 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 19 s. -/
theorem b10_0_a2_s4_ok :
    altsOK 27720 10 b10_0_top b10_0_a2 44 8 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 17 s. -/
theorem b10_0_a2_s5_ok :
    altsOK 27720 10 b10_0_top b10_0_a2 52 7 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 4 s. -/
theorem b10_0_a2_s6_ok :
    altsOK 27720 10 b10_0_top b10_0_a2 59 1 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 2 s. -/
theorem b10_0_integral_ok :
    integralOK 27720 10 b10_0_top b10_0 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 16 s. -/
theorem b10_0_c0_ok :
    cellsOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_0_top b10_0
      ⟨4193903417, 499999999999⟩ b10_0_c0 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 4 s. -/
theorem b10_1_tabs_ok :
    tablesOK 27720 10 b10_1_top b10_1 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 0 s. -/
theorem b10_1_a0_h_ok :
    anchorHeadOK 27720 10 b10_1_a0 = true := by
  decide +kernel

end Erdos361.Certificates.BandsCoupled
