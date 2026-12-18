module

public import Erdos361.Certificates.BandsCoupled.Band11Data

/-! # Kernel checks 2 of band 11 -/

@[expose] public section

namespace Erdos361.Certificates.BandsCoupled

/-- A kernel check of band 11, estimated 19 s. -/
theorem b11_1_a2_s0_ok :
    altsOK 27720 11 b11_1_top b11_1_a2 0 20 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 19 s. -/
theorem b11_1_a2_s1_ok :
    altsOK 27720 11 b11_1_top b11_1_a2 20 16 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 20 s. -/
theorem b11_1_a2_s2_ok :
    altsOK 27720 11 b11_1_top b11_1_a2 36 13 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 16 s. -/
theorem b11_1_a2_s3_ok :
    altsOK 27720 11 b11_1_top b11_1_a2 49 10 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 2 s. -/
theorem b11_1_integral_ok :
    integralOK 27720 11 b11_1_top b11_1 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 19 s. -/
theorem b11_1_c0_ok :
    cellsOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_1_top b11_1
      ⟨7034014507, 999999999999⟩ b11_1_c0 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 1 s. -/
theorem b11_2_tabs_ok :
    tablesOK 27720 11 b11_2_top b11_2 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_2_integral_ok :
    integralOK 27720 11 b11_2_top b11_2 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_2_c0_ok :
    cellsOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_2_top b11_2
      ⟨6630492859, 499999999999⟩ b11_2_c0 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 1 s. -/
theorem b11_3_tabs_ok :
    tablesOK 27720 11 b11_3_top b11_3 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_3_integral_ok :
    integralOK 27720 11 b11_3_top b11_3 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_3_c0_ok :
    cellsOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_3_top b11_3
      ⟨2404359857, 199999999999⟩ b11_3_c0 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 1 s. -/
theorem b11_4_tabs_ok :
    tablesOK 27720 11 b11_4_top b11_4 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_4_integral_ok :
    integralOK 27720 11 b11_4_top b11_4 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_4_c0_ok :
    cellsOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_4_top b11_4
      ⟨8181656031, 999999999999⟩ b11_4_c0 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 1 s. -/
theorem b11_5_tabs_ok :
    tablesOK 27720 11 b11_5_top b11_5 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_5_integral_ok :
    integralOK 27720 11 b11_5_top b11_5 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_5_c0_ok :
    cellsOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_5_top b11_5
      ⟨16241350421, 999999999999⟩ b11_5_c0 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 1 s. -/
theorem b11_6_tabs_ok :
    tablesOK 27720 11 b11_6_top b11_6 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_6_integral_ok :
    integralOK 27720 11 b11_6_top b11_6 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_6_c0_ok :
    cellsOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_6_top b11_6
      ⟨464323201, 24999999999⟩ b11_6_c0 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 1 s. -/
theorem b11_7_tabs_ok :
    tablesOK 27720 11 b11_7_top b11_7 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_7_a0_h_ok :
    anchorHeadOK 27720 11 b11_7_a0 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 20 s. -/
theorem b11_7_a0_s0_ok :
    altsOK 27720 11 b11_7_top b11_7_a0 0 6 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 18 s. -/
theorem b11_7_a0_s1_ok :
    altsOK 27720 11 b11_7_top b11_7_a0 6 5 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 16 s. -/
theorem b11_7_a0_s2_ok :
    altsOK 27720 11 b11_7_top b11_7_a0 11 6 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 20 s. -/
theorem b11_7_a0_s3_ok :
    altsOK 27720 11 b11_7_top b11_7_a0 17 6 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 19 s. -/
theorem b11_7_a0_s4_ok :
    altsOK 27720 11 b11_7_top b11_7_a0 23 6 = true := by
  decide +kernel

end Erdos361.Certificates.BandsCoupled
