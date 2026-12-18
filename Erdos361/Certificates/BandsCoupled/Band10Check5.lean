module

public import Erdos361.Certificates.BandsCoupled.Band10Data

/-! # Kernel checks 5 of band 10 -/

@[expose] public section

namespace Erdos361.Certificates.BandsCoupled

/-- A kernel check of band 10, estimated 17 s. -/
theorem b10_2_a0_s10_ok :
    altsOK 27720 10 b10_2_top b10_2_a0 40 3 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 16 s. -/
theorem b10_2_a0_s11_ok :
    altsOK 27720 10 b10_2_top b10_2_a0 43 3 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 15 s. -/
theorem b10_2_a0_s12_ok :
    altsOK 27720 10 b10_2_top b10_2_a0 46 3 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 20 s. -/
theorem b10_2_a0_s13_ok :
    altsOK 27720 10 b10_2_top b10_2_a0 49 3 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 18 s. -/
theorem b10_2_a0_s14_ok :
    altsOK 27720 10 b10_2_top b10_2_a0 52 3 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 19 s. -/
theorem b10_2_a0_s15_ok :
    altsOK 27720 10 b10_2_top b10_2_a0 55 3 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 16 s. -/
theorem b10_2_a0_s16_ok :
    altsOK 27720 10 b10_2_top b10_2_a0 58 3 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 14 s. -/
theorem b10_2_a0_s17_ok :
    altsOK 27720 10 b10_2_top b10_2_a0 61 3 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 10 s. -/
theorem b10_2_integral_ok :
    integralOK 27720 10 b10_2_top b10_2 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 0 s. -/
theorem b10_2_c0_ok :
    cellsOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_2_top b10_2
      ⟨230426601, 24999999999⟩ b10_2_c0 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 2 s. -/
theorem b10_3_tabs_ok :
    tablesOK 27720 10 b10_3_top b10_3 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 0 s. -/
theorem b10_3_integral_ok :
    integralOK 27720 10 b10_3_top b10_3 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 0 s. -/
theorem b10_3_c0_ok :
    cellsOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_3_top b10_3
      ⟨11341868871, 999999999999⟩ b10_3_c0 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 2 s. -/
theorem b10_4_tabs_ok :
    tablesOK 27720 10 b10_4_top b10_4 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 0 s. -/
theorem b10_4_integral_ok :
    integralOK 27720 10 b10_4_top b10_4 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 0 s. -/
theorem b10_4_c0_ok :
    cellsOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_4_top b10_4
      ⟨7990244219, 499999999999⟩ b10_4_c0 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 1 s. -/
theorem b10_5_tabs_ok :
    tablesOK 27720 10 b10_5_top b10_5 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 0 s. -/
theorem b10_5_integral_ok :
    integralOK 27720 10 b10_5_top b10_5 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 0 s. -/
theorem b10_5_c0_ok :
    cellsOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_5_top b10_5
      ⟨861779591, 99999999999⟩ b10_5_c0 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 1 s. -/
theorem b10_6_tabs_ok :
    tablesOK 27720 10 b10_6_top b10_6 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 0 s. -/
theorem b10_6_integral_ok :
    integralOK 27720 10 b10_6_top b10_6 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 0 s. -/
theorem b10_6_c0_ok :
    cellsOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_6_top b10_6
      ⟨12377460213, 999999999999⟩ b10_6_c0 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 2 s. -/
theorem b10_7_tabs_ok :
    tablesOK 27720 10 b10_7_top b10_7 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 0 s. -/
theorem b10_7_integral_ok :
    integralOK 27720 10 b10_7_top b10_7 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 0 s. -/
theorem b10_7_c0_ok :
    cellsOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_7_top b10_7
      ⟨15823635443, 999999999999⟩ b10_7_c0 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 1 s. -/
theorem b10_8_tabs_ok :
    tablesOK 27720 10 b10_8_top b10_8 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 0 s. -/
theorem b10_8_integral_ok :
    integralOK 27720 10 b10_8_top b10_8 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 0 s. -/
theorem b10_8_c0_ok :
    cellsOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_8_top b10_8
      ⟨9407526297, 999999999999⟩ b10_8_c0 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 2 s. -/
theorem b10_9_tabs_ok :
    tablesOK 27720 10 b10_9_top b10_9 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 0 s. -/
theorem b10_9_integral_ok :
    integralOK 27720 10 b10_9_top b10_9 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 0 s. -/
theorem b10_9_c0_ok :
    cellsOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_9_top b10_9
      ⟨918400859, 49999999999⟩ b10_9_c0 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 2 s. -/
theorem b10_10_tabs_ok :
    tablesOK 27720 10 b10_10_top b10_10 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 0 s. -/
theorem b10_10_integral_ok :
    integralOK 27720 10 b10_10_top b10_10 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 0 s. -/
theorem b10_10_c0_ok :
    cellsOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_10_top b10_10
      ⟨3334947521, 199999999999⟩ b10_10_c0 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 2 s. -/
theorem b10_11_tabs_ok :
    tablesOK 27720 10 b10_11_top b10_11 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 0 s. -/
theorem b10_11_integral_ok :
    integralOK 27720 10 b10_11_top b10_11 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 0 s. -/
theorem b10_11_c0_ok :
    cellsOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_11_top b10_11
      ⟨4940702, 244140624⟩ b10_11_c0 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 2 s. -/
theorem b10_12_tabs_ok :
    tablesOK 27720 10 b10_12_top b10_12 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 0 s. -/
theorem b10_12_integral_ok :
    integralOK 27720 10 b10_12_top b10_12 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 0 s. -/
theorem b10_12_c0_ok :
    cellsOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_12_top b10_12
      ⟨6464374421, 499999999999⟩ b10_12_c0 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 2 s. -/
theorem b10_13_tabs_ok :
    tablesOK 27720 10 b10_13_top b10_13 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 0 s. -/
theorem b10_13_integral_ok :
    integralOK 27720 10 b10_13_top b10_13 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 0 s. -/
theorem b10_13_c0_ok :
    cellsOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_13_top b10_13
      ⟨17584471787, 999999999999⟩ b10_13_c0 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 2 s. -/
theorem b10_14_tabs_ok :
    tablesOK 27720 10 b10_14_top b10_14 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 0 s. -/
theorem b10_14_integral_ok :
    integralOK 27720 10 b10_14_top b10_14 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 0 s. -/
theorem b10_14_c0_ok :
    cellsOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_14_top b10_14
      ⟨10062945127, 999999999999⟩ b10_14_c0 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 1 s. -/
theorem b10_15_tabs_ok :
    tablesOK 27720 10 b10_15_top b10_15 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 0 s. -/
theorem b10_15_integral_ok :
    integralOK 27720 10 b10_15_top b10_15 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 0 s. -/
theorem b10_15_c0_ok :
    cellsOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_15_top b10_15
      ⟨861779591, 99999999999⟩ b10_15_c0 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 1 s. -/
theorem b10_16_tabs_ok :
    tablesOK 27720 10 b10_16_top b10_16 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 0 s. -/
theorem b10_16_integral_ok :
    integralOK 27720 10 b10_16_top b10_16 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 0 s. -/
theorem b10_16_c0_ok :
    cellsOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_16_top b10_16
      ⟨3542970309, 249999999999⟩ b10_16_c0 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 2 s. -/
theorem b10_17_tabs_ok :
    tablesOK 27720 10 b10_17_top b10_17 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 0 s. -/
theorem b10_17_integral_ok :
    integralOK 27720 10 b10_17_top b10_17 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 0 s. -/
theorem b10_17_c0_ok :
    cellsOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_17_top b10_17
      ⟨21375619757, 999999999999⟩ b10_17_c0 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 1 s. -/
theorem b10_18_tabs_ok :
    tablesOK 27720 10 b10_18_top b10_18 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 0 s. -/
theorem b10_18_integral_ok :
    integralOK 27720 10 b10_18_top b10_18 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 0 s. -/
theorem b10_18_c0_ok :
    cellsOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_18_top b10_18
      ⟨2635114233, 199999999999⟩ b10_18_c0 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 2 s. -/
theorem b10_19_tabs_ok :
    tablesOK 27720 10 b10_19_top b10_19 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 0 s. -/
theorem b10_19_integral_ok :
    integralOK 27720 10 b10_19_top b10_19 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 0 s. -/
theorem b10_19_c0_ok :
    cellsOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_19_top b10_19
      ⟨6792864683, 499999999999⟩ b10_19_c0 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 2 s. -/
theorem b10_20_tabs_ok :
    tablesOK 27720 10 b10_20_top b10_20 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 0 s. -/
theorem b10_20_integral_ok :
    integralOK 27720 10 b10_20_top b10_20 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 0 s. -/
theorem b10_20_c0_ok :
    cellsOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_20_top b10_20
      ⟨6485723073, 499999999999⟩ b10_20_c0 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 3 s. -/
theorem b10_21_tabs_ok :
    tablesOK 27720 10 b10_21_top b10_21 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 0 s. -/
theorem b10_21_integral_ok :
    integralOK 27720 10 b10_21_top b10_21 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 0 s. -/
theorem b10_21_c0_ok :
    cellsOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_21_top b10_21
      ⟨20788202881, 999999999999⟩ b10_21_c0 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 2 s. -/
theorem b10_22_tabs_ok :
    tablesOK 27720 10 b10_22_top b10_22 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 0 s. -/
theorem b10_22_integral_ok :
    integralOK 27720 10 b10_22_top b10_22 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 0 s. -/
theorem b10_22_c0_ok :
    cellsOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_22_top b10_22
      ⟨15980095033, 999999999999⟩ b10_22_c0 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 3 s. -/
theorem b10_23_tabs_ok :
    tablesOK 27720 10 b10_23_top b10_23 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 0 s. -/
theorem b10_23_integral_ok :
    integralOK 27720 10 b10_23_top b10_23 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 0 s. -/
theorem b10_23_c0_ok :
    cellsOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_23_top b10_23
      ⟨19834603843, 999999999999⟩ b10_23_c0 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 2 s. -/
theorem b10_24_tabs_ok :
    tablesOK 27720 10 b10_24_top b10_24 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 0 s. -/
theorem b10_24_integral_ok :
    integralOK 27720 10 b10_24_top b10_24 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 0 s. -/
theorem b10_24_c0_ok :
    cellsOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_24_top b10_24
      ⟨7990244219, 499999999999⟩ b10_24_c0 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 2 s. -/
theorem b10_25_tabs_ok :
    tablesOK 27720 10 b10_25_top b10_25 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 0 s. -/
theorem b10_25_integral_ok :
    integralOK 27720 10 b10_25_top b10_25 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 0 s. -/
theorem b10_25_c0_ok :
    cellsOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_25_top b10_25
      ⟨12394007171, 999999999999⟩ b10_25_c0 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 1 s. -/
theorem b10_26_tabs_ok :
    tablesOK 27720 10 b10_26_top b10_26 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 0 s. -/
theorem b10_26_integral_ok :
    integralOK 27720 10 b10_26_top b10_26 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 0 s. -/
theorem b10_26_c0_ok :
    cellsOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_26_top b10_26
      ⟨861779591, 99999999999⟩ b10_26_c0 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 1 s. -/
theorem b10_27_tabs_ok :
    tablesOK 27720 10 b10_27_top b10_27 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 0 s. -/
theorem b10_27_integral_ok :
    integralOK 27720 10 b10_27_top b10_27 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 0 s. -/
theorem b10_27_c0_ok :
    cellsOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_27_top b10_27
      ⟨12377460213, 999999999999⟩ b10_27_c0 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 2 s. -/
theorem b10_28_tabs_ok :
    tablesOK 27720 10 b10_28_top b10_28 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 0 s. -/
theorem b10_28_integral_ok :
    integralOK 27720 10 b10_28_top b10_28 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 0 s. -/
theorem b10_28_c0_ok :
    cellsOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_28_top b10_28
      ⟨16501910077, 999999999999⟩ b10_28_c0 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 3 s. -/
theorem b10_29_tabs_ok :
    tablesOK 27720 10 b10_29_top b10_29 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 0 s. -/
theorem b10_29_integral_ok :
    integralOK 27720 10 b10_29_top b10_29 = true := by
  decide +kernel

/-- A kernel check of band 10, estimated 0 s. -/
theorem b10_29_c0_ok :
    cellsOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_29_top b10_29
      ⟨4146239813, 199999999999⟩ b10_29_c0 = true := by
  decide +kernel

end Erdos361.Certificates.BandsCoupled
