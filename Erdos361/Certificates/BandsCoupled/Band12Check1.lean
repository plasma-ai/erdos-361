module

public import Erdos361.Certificates.BandsCoupled.Band12Data

/-! # Kernel checks 1 of band 12 -/

@[expose] public section

namespace Erdos361.Certificates.BandsCoupled

/-- A kernel check of band 12, estimated 17 s. -/
theorem b12_1_a1_s4_ok :
    altsOK 360360 12 b12_1_top b12_1_a1 45 6 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 11 s. -/
theorem b12_1_a1_s5_ok :
    altsOK 360360 12 b12_1_top b12_1_a1 51 3 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 1 s. -/
theorem b12_1_integral_ok :
    integralOK 360360 12 b12_1_top b12_1 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 8 s. -/
theorem b12_1_c0_ok :
    cellsOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_1_top b12_1
      ⟨4432574361, 499999999999⟩ b12_1_c0 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 1 s. -/
theorem b12_2_tabs_ok :
    tablesOK 360360 12 b12_2_top b12_2 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 0 s. -/
theorem b12_2_integral_ok :
    integralOK 360360 12 b12_2_top b12_2 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 0 s. -/
theorem b12_2_c0_ok :
    cellsOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_2_top b12_2
      ⟨13494097659, 999999999999⟩ b12_2_c0 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 2 s. -/
theorem b12_3_tabs_ok :
    tablesOK 360360 12 b12_3_top b12_3 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 0 s. -/
theorem b12_3_integral_ok :
    integralOK 360360 12 b12_3_top b12_3 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 0 s. -/
theorem b12_3_c0_ok :
    cellsOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_3_top b12_3
      ⟨15215174689, 999999999999⟩ b12_3_c0 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 1 s. -/
theorem b12_4_tabs_ok :
    tablesOK 360360 12 b12_4_top b12_4 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 0 s. -/
theorem b12_4_integral_ok :
    integralOK 360360 12 b12_4_top b12_4 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 0 s. -/
theorem b12_4_c0_ok :
    cellsOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_4_top b12_4
      ⟨2628485239, 249999999999⟩ b12_4_c0 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 2 s. -/
theorem b12_5_tabs_ok :
    tablesOK 360360 12 b12_5_top b12_5 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 0 s. -/
theorem b12_5_integral_ok :
    integralOK 360360 12 b12_5_top b12_5 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 0 s. -/
theorem b12_5_c0_ok :
    cellsOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_5_top b12_5
      ⟨1835793347, 99999999999⟩ b12_5_c0 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 2 s. -/
theorem b12_6_tabs_ok :
    tablesOK 360360 12 b12_6_top b12_6 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 0 s. -/
theorem b12_6_a0_h_ok :
    anchorHeadOK 360360 12 b12_6_a0 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 14 s. -/
theorem b12_6_a0_s0_ok :
    altsOK 360360 12 b12_6_top b12_6_a0 0 4 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 20 s. -/
theorem b12_6_a0_s1_ok :
    altsOK 360360 12 b12_6_top b12_6_a0 4 4 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 18 s. -/
theorem b12_6_a0_s2_ok :
    altsOK 360360 12 b12_6_top b12_6_a0 8 3 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 18 s. -/
theorem b12_6_a0_s3_ok :
    altsOK 360360 12 b12_6_top b12_6_a0 11 4 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 19 s. -/
theorem b12_6_a0_s4_ok :
    altsOK 360360 12 b12_6_top b12_6_a0 15 3 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 18 s. -/
theorem b12_6_a0_s5_ok :
    altsOK 360360 12 b12_6_top b12_6_a0 18 3 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 12 s. -/
theorem b12_6_a0_s6_ok :
    altsOK 360360 12 b12_6_top b12_6_a0 21 3 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 14 s. -/
theorem b12_6_a0_s7_ok :
    altsOK 360360 12 b12_6_top b12_6_a0 24 2 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 18 s. -/
theorem b12_6_a0_s8_ok :
    altsOK 360360 12 b12_6_top b12_6_a0 26 3 = true := by
  decide +kernel

end Erdos361.Certificates.BandsCoupled
