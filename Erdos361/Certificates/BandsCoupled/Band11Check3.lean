module

public import Erdos361.Certificates.BandsCoupled.Band11Data

/-! # Kernel checks 3 of band 11 -/

@[expose] public section

namespace Erdos361.Certificates.BandsCoupled

/-- A kernel check of band 11, estimated 17 s. -/
theorem b11_7_a0_s5_ok :
    altsOK 27720 11 b11_7_top b11_7_a0 29 6 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 20 s. -/
theorem b11_7_a0_s6_ok :
    altsOK 27720 11 b11_7_top b11_7_a0 35 7 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 18 s. -/
theorem b11_7_a0_s7_ok :
    altsOK 27720 11 b11_7_top b11_7_a0 42 6 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 20 s. -/
theorem b11_7_a0_s8_ok :
    altsOK 27720 11 b11_7_top b11_7_a0 48 7 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 17 s. -/
theorem b11_7_a0_s9_ok :
    altsOK 27720 11 b11_7_top b11_7_a0 55 5 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 8 s. -/
theorem b11_7_a0_s10_ok :
    altsOK 27720 11 b11_7_top b11_7_a0 60 5 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_7_integral_ok :
    integralOK 27720 11 b11_7_top b11_7 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 1 s. -/
theorem b11_7_c0_ok :
    cellsOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_7_top b11_7
      ⟨1221054603, 199999999999⟩ b11_7_c0 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 1 s. -/
theorem b11_8_tabs_ok :
    tablesOK 27720 11 b11_8_top b11_8 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_8_integral_ok :
    integralOK 27720 11 b11_8_top b11_8 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_8_c0_ok :
    cellsOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_8_top b11_8
      ⟨1949993991, 124999999999⟩ b11_8_c0 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 1 s. -/
theorem b11_9_tabs_ok :
    tablesOK 27720 11 b11_9_top b11_9 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_9_integral_ok :
    integralOK 27720 11 b11_9_top b11_9 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_9_c0_ok :
    cellsOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_9_top b11_9
      ⟨1647279261, 124999999999⟩ b11_9_c0 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 1 s. -/
theorem b11_10_tabs_ok :
    tablesOK 27720 11 b11_10_top b11_10 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_10_integral_ok :
    integralOK 27720 11 b11_10_top b11_10 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_10_c0_ok :
    cellsOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_10_top b11_10
      ⟨16886299569, 999999999999⟩ b11_10_c0 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 1 s. -/
theorem b11_11_tabs_ok :
    tablesOK 27720 11 b11_11_top b11_11 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_11_integral_ok :
    integralOK 27720 11 b11_11_top b11_11 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_11_c0_ok :
    cellsOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_11_top b11_11
      ⟨8897480837, 999999999999⟩ b11_11_c0 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 1 s. -/
theorem b11_12_tabs_ok :
    tablesOK 27720 11 b11_12_top b11_12 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_12_integral_ok :
    integralOK 27720 11 b11_12_top b11_12 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_12_c0_ok :
    cellsOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_12_top b11_12
      ⟨1922271961, 124999999999⟩ b11_12_c0 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 1 s. -/
theorem b11_13_tabs_ok :
    tablesOK 27720 11 b11_13_top b11_13 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_13_integral_ok :
    integralOK 27720 11 b11_13_top b11_13 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_13_c0_ok :
    cellsOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_13_top b11_13
      ⟨525761517, 49999999999⟩ b11_13_c0 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 1 s. -/
theorem b11_14_tabs_ok :
    tablesOK 27720 11 b11_14_top b11_14 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_14_integral_ok :
    integralOK 27720 11 b11_14_top b11_14 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_14_c0_ok :
    cellsOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_14_top b11_14
      ⟨4839553037, 249999999999⟩ b11_14_c0 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 1 s. -/
theorem b11_15_tabs_ok :
    tablesOK 27720 11 b11_15_top b11_15 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_15_integral_ok :
    integralOK 27720 11 b11_15_top b11_15 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_15_c0_ok :
    cellsOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_15_top b11_15
      ⟨454542263, 31249999999⟩ b11_15_c0 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 1 s. -/
theorem b11_16_tabs_ok :
    tablesOK 27720 11 b11_16_top b11_16 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_16_integral_ok :
    integralOK 27720 11 b11_16_top b11_16 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_16_c0_ok :
    cellsOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_16_top b11_16
      ⟨2404359857, 199999999999⟩ b11_16_c0 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 1 s. -/
theorem b11_17_tabs_ok :
    tablesOK 27720 11 b11_17_top b11_17 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_17_integral_ok :
    integralOK 27720 11 b11_17_top b11_17 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_17_c0_ok :
    cellsOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_17_top b11_17
      ⟨10384002453, 999999999999⟩ b11_17_c0 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 1 s. -/
theorem b11_18_tabs_ok :
    tablesOK 27720 11 b11_18_top b11_18 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_18_integral_ok :
    integralOK 27720 11 b11_18_top b11_18 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_18_c0_ok :
    cellsOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_18_top b11_18
      ⟨9056108253, 499999999999⟩ b11_18_c0 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 2 s. -/
theorem b11_19_tabs_ok :
    tablesOK 27720 11 b11_19_top b11_19 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_19_integral_ok :
    integralOK 27720 11 b11_19_top b11_19 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_19_c0_ok :
    cellsOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_19_top b11_19
      ⟨3812375131, 199999999999⟩ b11_19_c0 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 1 s. -/
theorem b11_20_tabs_ok :
    tablesOK 27720 11 b11_20_top b11_20 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_20_integral_ok :
    integralOK 27720 11 b11_20_top b11_20 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_20_c0_ok :
    cellsOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_20_top b11_20
      ⟨2682004687, 199999999999⟩ b11_20_c0 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 1 s. -/
theorem b11_21_tabs_ok :
    tablesOK 27720 11 b11_21_top b11_21 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_21_integral_ok :
    integralOK 27720 11 b11_21_top b11_21 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_21_c0_ok :
    cellsOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_21_top b11_21
      ⟨3334992641, 249999999999⟩ b11_21_c0 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 1 s. -/
theorem b11_22_tabs_ok :
    tablesOK 27720 11 b11_22_top b11_22 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_22_integral_ok :
    integralOK 27720 11 b11_22_top b11_22 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_22_c0_ok :
    cellsOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_22_top b11_22
      ⟨12367041411, 999999999999⟩ b11_22_c0 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 1 s. -/
theorem b11_23_tabs_ok :
    tablesOK 27720 11 b11_23_top b11_23 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_23_integral_ok :
    integralOK 27720 11 b11_23_top b11_23 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_23_c0_ok :
    cellsOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_23_top b11_23
      ⟨7669714203, 999999999999⟩ b11_23_c0 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 2 s. -/
theorem b11_24_tabs_ok :
    tablesOK 27720 11 b11_24_top b11_24 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_24_integral_ok :
    integralOK 27720 11 b11_24_top b11_24 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_24_c0_ok :
    cellsOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_24_top b11_24
      ⟨19760148867, 999999999999⟩ b11_24_c0 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 2 s. -/
theorem b11_25_tabs_ok :
    tablesOK 27720 11 b11_25_top b11_25 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_25_integral_ok :
    integralOK 27720 11 b11_25_top b11_25 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_25_c0_ok :
    cellsOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_25_top b11_25
      ⟨20420868467, 999999999999⟩ b11_25_c0 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 1 s. -/
theorem b11_26_tabs_ok :
    tablesOK 27720 11 b11_26_top b11_26 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_26_integral_ok :
    integralOK 27720 11 b11_26_top b11_26 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_26_c0_ok :
    cellsOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_26_top b11_26
      ⟨17195234149, 999999999999⟩ b11_26_c0 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 1 s. -/
theorem b11_27_tabs_ok :
    tablesOK 27720 11 b11_27_top b11_27 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_27_integral_ok :
    integralOK 27720 11 b11_27_top b11_27 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_27_c0_ok :
    cellsOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_27_top b11_27
      ⟨2544888747, 199999999999⟩ b11_27_c0 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 2 s. -/
theorem b11_28_tabs_ok :
    tablesOK 27720 11 b11_28_top b11_28 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_28_integral_ok :
    integralOK 27720 11 b11_28_top b11_28 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_28_c0_ok :
    cellsOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_28_top b11_28
      ⟨239051847, 12499999999⟩ b11_28_c0 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 2 s. -/
theorem b11_29_tabs_ok :
    tablesOK 27720 11 b11_29_top b11_29 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_29_integral_ok :
    integralOK 27720 11 b11_29_top b11_29 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_29_c0_ok :
    cellsOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_29_top b11_29
      ⟨2414767541, 199999999999⟩ b11_29_c0 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 1 s. -/
theorem b11_30_tabs_ok :
    tablesOK 27720 11 b11_30_top b11_30 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_30_integral_ok :
    integralOK 27720 11 b11_30_top b11_30 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_30_c0_ok :
    cellsOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_30_top b11_30
      ⟨12530580221, 999999999999⟩ b11_30_c0 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 1 s. -/
theorem b11_31_tabs_ok :
    tablesOK 27720 11 b11_31_top b11_31 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_31_integral_ok :
    integralOK 27720 11 b11_31_top b11_31 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_31_c0_ok :
    cellsOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_31_top b11_31
      ⟨16241350421, 999999999999⟩ b11_31_c0 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 2 s. -/
theorem b11_32_tabs_ok :
    tablesOK 27720 11 b11_32_top b11_32 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_32_integral_ok :
    integralOK 27720 11 b11_32_top b11_32 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_32_c0_ok :
    cellsOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_32_top b11_32
      ⟨4189109233, 199999999999⟩ b11_32_c0 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 1 s. -/
theorem b11_33_tabs_ok :
    tablesOK 27720 11 b11_33_top b11_33 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_33_integral_ok :
    integralOK 27720 11 b11_33_top b11_33 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_33_c0_ok :
    cellsOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_33_top b11_33
      ⟨17718908321, 999999999999⟩ b11_33_c0 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 1 s. -/
theorem b11_34_tabs_ok :
    tablesOK 27720 11 b11_34_top b11_34 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_34_integral_ok :
    integralOK 27720 11 b11_34_top b11_34 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_34_c0_ok :
    cellsOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_34_top b11_34
      ⟨464323201, 24999999999⟩ b11_34_c0 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 1 s. -/
theorem b11_35_tabs_ok :
    tablesOK 27720 11 b11_35_top b11_35 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_35_integral_ok :
    integralOK 27720 11 b11_35_top b11_35 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_35_c0_ok :
    cellsOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_35_top b11_35
      ⟨10620015889, 999999999999⟩ b11_35_c0 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 1 s. -/
theorem b11_36_tabs_ok :
    tablesOK 27720 11 b11_36_top b11_36 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_36_integral_ok :
    integralOK 27720 11 b11_36_top b11_36 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_36_c0_ok :
    cellsOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_36_top b11_36
      ⟨4304189449, 499999999999⟩ b11_36_c0 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 1 s. -/
theorem b11_37_tabs_ok :
    tablesOK 27720 11 b11_37_top b11_37 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_37_integral_ok :
    integralOK 27720 11 b11_37_top b11_37 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_37_c0_ok :
    cellsOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_37_top b11_37
      ⟨2682004687, 199999999999⟩ b11_37_c0 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 1 s. -/
theorem b11_38_tabs_ok :
    tablesOK 27720 11 b11_38_top b11_38 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_38_integral_ok :
    integralOK 27720 11 b11_38_top b11_38 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_38_c0_ok :
    cellsOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_38_top b11_38
      ⟨18744267403, 999999999999⟩ b11_38_c0 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 1 s. -/
theorem b11_39_tabs_ok :
    tablesOK 27720 11 b11_39_top b11_39 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_39_integral_ok :
    integralOK 27720 11 b11_39_top b11_39 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_39_c0_ok :
    cellsOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_39_top b11_39
      ⟨137276449, 7812499999⟩ b11_39_c0 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 1 s. -/
theorem b11_40_tabs_ok :
    tablesOK 27720 11 b11_40_top b11_40 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_40_integral_ok :
    integralOK 27720 11 b11_40_top b11_40 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_40_c0_ok :
    cellsOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_40_top b11_40
      ⟨3274741361, 249999999999⟩ b11_40_c0 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 2 s. -/
theorem b11_41_tabs_ok :
    tablesOK 27720 11 b11_41_top b11_41 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_41_integral_ok :
    integralOK 27720 11 b11_41_top b11_41 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_41_c0_ok :
    cellsOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_41_top b11_41
      ⟨11154123261, 499999999999⟩ b11_41_c0 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 2 s. -/
theorem b11_42_tabs_ok :
    tablesOK 27720 11 b11_42_top b11_42 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_42_integral_ok :
    integralOK 27720 11 b11_42_top b11_42 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_42_c0_ok :
    cellsOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_42_top b11_42
      ⟨5068492503, 249999999999⟩ b11_42_c0 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 1 s. -/
theorem b11_43_tabs_ok :
    tablesOK 27720 11 b11_43_top b11_43 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_43_integral_ok :
    integralOK 27720 11 b11_43_top b11_43 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_43_c0_ok :
    cellsOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_43_top b11_43
      ⟨12792526047, 999999999999⟩ b11_43_c0 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 2 s. -/
theorem b11_44_tabs_ok :
    tablesOK 27720 11 b11_44_top b11_44 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_44_integral_ok :
    integralOK 27720 11 b11_44_top b11_44 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_44_c0_ok :
    cellsOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_44_top b11_44
      ⟨4232772613, 199999999999⟩ b11_44_c0 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 1 s. -/
theorem b11_45_tabs_ok :
    tablesOK 27720 11 b11_45_top b11_45 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_45_integral_ok :
    integralOK 27720 11 b11_45_top b11_45 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_45_c0_ok :
    cellsOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_45_top b11_45
      ⟨525761517, 49999999999⟩ b11_45_c0 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 1 s. -/
theorem b11_46_tabs_ok :
    tablesOK 27720 11 b11_46_top b11_46 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_46_integral_ok :
    integralOK 27720 11 b11_46_top b11_46 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_46_c0_ok :
    cellsOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_46_top b11_46
      ⟨4839553037, 249999999999⟩ b11_46_c0 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 2 s. -/
theorem b11_47_tabs_ok :
    tablesOK 27720 11 b11_47_top b11_47 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_47_integral_ok :
    integralOK 27720 11 b11_47_top b11_47 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_47_c0_ok :
    cellsOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_47_top b11_47
      ⟨22075934589, 999999999999⟩ b11_47_c0 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 1 s. -/
theorem b11_48_tabs_ok :
    tablesOK 27720 11 b11_48_top b11_48 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_48_integral_ok :
    integralOK 27720 11 b11_48_top b11_48 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_48_c0_ok :
    cellsOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_48_top b11_48
      ⟨5993108021, 499999999999⟩ b11_48_c0 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 1 s. -/
theorem b11_49_tabs_ok :
    tablesOK 27720 11 b11_49_top b11_49 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_49_integral_ok :
    integralOK 27720 11 b11_49_top b11_49 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_49_c0_ok :
    cellsOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_49_top b11_49
      ⟨14913685923, 999999999999⟩ b11_49_c0 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 3 s. -/
theorem b11_50_tabs_ok :
    tablesOK 27720 11 b11_50_top b11_50 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_50_integral_ok :
    integralOK 27720 11 b11_50_top b11_50 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_50_c0_ok :
    cellsOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_50_top b11_50
      ⟨21060225707, 999999999999⟩ b11_50_c0 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 1 s. -/
theorem b11_51_tabs_ok :
    tablesOK 27720 11 b11_51_top b11_51 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_51_integral_ok :
    integralOK 27720 11 b11_51_top b11_51 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_51_c0_ok :
    cellsOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_51_top b11_51
      ⟨15127088301, 999999999999⟩ b11_51_c0 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 1 s. -/
theorem b11_52_tabs_ok :
    tablesOK 27720 11 b11_52_top b11_52 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_52_integral_ok :
    integralOK 27720 11 b11_52_top b11_52 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_52_c0_ok :
    cellsOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_52_top b11_52
      ⟨1154269421, 124999999999⟩ b11_52_c0 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 1 s. -/
theorem b11_53_tabs_ok :
    tablesOK 27720 11 b11_53_top b11_53 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_53_integral_ok :
    integralOK 27720 11 b11_53_top b11_53 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_53_c0_ok :
    cellsOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_53_top b11_53
      ⟨3620965641, 249999999999⟩ b11_53_c0 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 1 s. -/
theorem b11_54_tabs_ok :
    tablesOK 27720 11 b11_54_top b11_54 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_54_integral_ok :
    integralOK 27720 11 b11_54_top b11_54 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_54_c0_ok :
    cellsOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_54_top b11_54
      ⟨5628716741, 499999999999⟩ b11_54_c0 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 1 s. -/
theorem b11_55_tabs_ok :
    tablesOK 27720 11 b11_55_top b11_55 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_55_integral_ok :
    integralOK 27720 11 b11_55_top b11_55 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_55_c0_ok :
    cellsOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_55_top b11_55
      ⟨20836935721, 999999999999⟩ b11_55_c0 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 1 s. -/
theorem b11_56_tabs_ok :
    tablesOK 27720 11 b11_56_top b11_56 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_56_integral_ok :
    integralOK 27720 11 b11_56_top b11_56 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_56_c0_ok :
    cellsOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_56_top b11_56
      ⟨16241350421, 999999999999⟩ b11_56_c0 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 1 s. -/
theorem b11_57_tabs_ok :
    tablesOK 27720 11 b11_57_top b11_57 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_57_integral_ok :
    integralOK 27720 11 b11_57_top b11_57 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_57_c0_ok :
    cellsOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_57_top b11_57
      ⟨2682004687, 199999999999⟩ b11_57_c0 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 1 s. -/
theorem b11_58_tabs_ok :
    tablesOK 27720 11 b11_58_top b11_58 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_58_integral_ok :
    integralOK 27720 11 b11_58_top b11_58 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_58_c0_ok :
    cellsOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_58_top b11_58
      ⟨3162202367, 249999999999⟩ b11_58_c0 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 3 s. -/
theorem b11_59_tabs_ok :
    tablesOK 27720 11 b11_59_top b11_59 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_59_integral_ok :
    integralOK 27720 11 b11_59_top b11_59 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_59_c0_ok :
    cellsOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_59_top b11_59
      ⟨22335187627, 999999999999⟩ b11_59_c0 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 1 s. -/
theorem b11_60_tabs_ok :
    tablesOK 27720 11 b11_60_top b11_60 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_60_integral_ok :
    integralOK 27720 11 b11_60_top b11_60 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_60_c0_ok :
    cellsOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_60_top b11_60
      ⟨3334992641, 249999999999⟩ b11_60_c0 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 1 s. -/
theorem b11_61_tabs_ok :
    tablesOK 27720 11 b11_61_top b11_61 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_61_integral_ok :
    integralOK 27720 11 b11_61_top b11_61 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_61_c0_ok :
    cellsOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_61_top b11_61
      ⟨464323201, 24999999999⟩ b11_61_c0 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 2 s. -/
theorem b11_62_tabs_ok :
    tablesOK 27720 11 b11_62_top b11_62 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_62_integral_ok :
    integralOK 27720 11 b11_62_top b11_62 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_62_c0_ok :
    cellsOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_62_top b11_62
      ⟨3899879991, 199999999999⟩ b11_62_c0 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 1 s. -/
theorem b11_63_tabs_ok :
    tablesOK 27720 11 b11_63_top b11_63 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_63_integral_ok :
    integralOK 27720 11 b11_63_top b11_63 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_63_c0_ok :
    cellsOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_63_top b11_63
      ⟨1322558817, 99999999999⟩ b11_63_c0 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 1 s. -/
theorem b11_64_tabs_ok :
    tablesOK 27720 11 b11_64_top b11_64 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_64_integral_ok :
    integralOK 27720 11 b11_64_top b11_64 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_64_c0_ok :
    cellsOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_64_top b11_64
      ⟨14294933767, 999999999999⟩ b11_64_c0 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 3 s. -/
theorem b11_65_tabs_ok :
    tablesOK 27720 11 b11_65_top b11_65 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_65_integral_ok :
    integralOK 27720 11 b11_65_top b11_65 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_65_c0_ok :
    cellsOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_65_top b11_65
      ⟨10999946227, 499999999999⟩ b11_65_c0 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 1 s. -/
theorem b11_66_tabs_ok :
    tablesOK 27720 11 b11_66_top b11_66 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_66_integral_ok :
    integralOK 27720 11 b11_66_top b11_66 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_66_c0_ok :
    cellsOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_66_top b11_66
      ⟨9681138569, 999999999999⟩ b11_66_c0 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 3 s. -/
theorem b11_67_tabs_ok :
    tablesOK 27720 11 b11_67_top b11_67 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_67_integral_ok :
    integralOK 27720 11 b11_67_top b11_67 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_67_c0_ok :
    cellsOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_67_top b11_67
      ⟨908902527, 39999999999⟩ b11_67_c0 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 1 s. -/
theorem b11_68_tabs_ok :
    tablesOK 27720 11 b11_68_top b11_68 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_68_integral_ok :
    integralOK 27720 11 b11_68_top b11_68 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_68_c0_ok :
    cellsOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_68_top b11_68
      ⟨13837332797, 999999999999⟩ b11_68_c0 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 2 s. -/
theorem b11_69_tabs_ok :
    tablesOK 27720 11 b11_69_top b11_69 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_69_integral_ok :
    integralOK 27720 11 b11_69_top b11_69 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_69_c0_ok :
    cellsOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_69_top b11_69
      ⟨20420868467, 999999999999⟩ b11_69_c0 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 2 s. -/
theorem b11_70_tabs_ok :
    tablesOK 27720 11 b11_70_top b11_70 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_70_integral_ok :
    integralOK 27720 11 b11_70_top b11_70 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_70_c0_ok :
    cellsOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_70_top b11_70
      ⟨19083979373, 999999999999⟩ b11_70_c0 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 1 s. -/
theorem b11_71_tabs_ok :
    tablesOK 27720 11 b11_71_top b11_71 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_71_integral_ok :
    integralOK 27720 11 b11_71_top b11_71 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_71_c0_ok :
    cellsOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_71_top b11_71
      ⟨17195234149, 999999999999⟩ b11_71_c0 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 3 s. -/
theorem b11_72_tabs_ok :
    tablesOK 27720 11 b11_72_top b11_72 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_72_integral_ok :
    integralOK 27720 11 b11_72_top b11_72 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_72_c0_ok :
    cellsOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_72_top b11_72
      ⟨2827351571, 124999999999⟩ b11_72_c0 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 1 s. -/
theorem b11_73_tabs_ok :
    tablesOK 27720 11 b11_73_top b11_73 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_73_integral_ok :
    integralOK 27720 11 b11_73_top b11_73 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_73_c0_ok :
    cellsOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_73_top b11_73
      ⟨12429283617, 999999999999⟩ b11_73_c0 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 3 s. -/
theorem b11_74_tabs_ok :
    tablesOK 27720 11 b11_74_top b11_74 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_74_integral_ok :
    integralOK 27720 11 b11_74_top b11_74 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_74_c0_ok :
    cellsOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_74_top b11_74
      ⟨23297666269, 999999999999⟩ b11_74_c0 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 1 s. -/
theorem b11_75_tabs_ok :
    tablesOK 27720 11 b11_75_top b11_75 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_75_integral_ok :
    integralOK 27720 11 b11_75_top b11_75 = true := by
  decide +kernel

/-- A kernel check of band 11, estimated 0 s. -/
theorem b11_75_c0_ok :
    cellsOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_75_top b11_75
      ⟨136746229, 15624999999⟩ b11_75_c0 = true := by
  decide +kernel

end Erdos361.Certificates.BandsCoupled
