module

public import Erdos361.Certificates.BandsCoupled.Band10Data

/-! # Kernel checks 3 of band 10 -/

@[expose] public section

namespace Erdos361.Certificates.BandsCoupled

/-- A kernel check of band 10, estimated 18 s. -/
theorem b10_1_a1_s4_ok :
    altsOK 27720 10 b10_1_top b10_1_a1 41 7 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 17 s. -/
theorem b10_1_a1_s5_ok :
    altsOK 27720 10 b10_1_top b10_1_a1 48 8 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 13 s. -/
theorem b10_1_a1_s6_ok :
    altsOK 27720 10 b10_1_top b10_1_a1 56 3 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 0 s. -/
theorem b10_1_a2_h_ok :
    anchorHeadOK 27720 10 b10_1_a2 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 19 s. -/
theorem b10_1_a2_s0_ok :
    altsOK 27720 10 b10_1_top b10_1_a2 0 16 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 19 s. -/
theorem b10_1_a2_s1_ok :
    altsOK 27720 10 b10_1_top b10_1_a2 16 12 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 18 s. -/
theorem b10_1_a2_s2_ok :
    altsOK 27720 10 b10_1_top b10_1_a2 28 9 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 20 s. -/
theorem b10_1_a2_s3_ok :
    altsOK 27720 10 b10_1_top b10_1_a2 37 12 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 19 s. -/
theorem b10_1_a2_s4_ok :
    altsOK 27720 10 b10_1_top b10_1_a2 49 7 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 15 s. -/
theorem b10_1_a2_s5_ok :
    altsOK 27720 10 b10_1_top b10_1_a2 56 5 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 2 s. -/
theorem b10_1_integral_ok :
    integralOK 27720 10 b10_1_top b10_1 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 20 s. -/
theorem b10_1_c0_ok :
    cellsOK 27720 10 ⟨13, 527⟩ b10_1_top b10_1
      ⟨7279069917, 999999999999⟩ b10_1_c0 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 0 s. -/
theorem b10_1_c1_ok :
    cellsOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_1_top b10_1
      ⟨13, 527⟩ b10_1_c1 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 2 s. -/
theorem b10_2_tabs_ok :
    tablesOK 27720 10 b10_2_top b10_2 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 0 s. -/
theorem b10_2_a0_h_ok :
    anchorHeadOK 27720 10 b10_2_a0 = true := by
  decide +kernel

end Erdos361.Certificates.BandsCoupled
