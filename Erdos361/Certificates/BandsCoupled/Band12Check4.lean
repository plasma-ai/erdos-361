module

public import Erdos361.Certificates.BandsCoupled.Band12Data

/-! # Kernel checks 4 of band 12 -/

@[expose] public section

namespace Erdos361.Certificates.BandsCoupled

/-- A kernel check of band 12, estimated 18 s. -/
theorem b12_6_a1_s13_ok :
    altsOK 360360 12 b12_6_top b12_6_a1 35 3 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 19 s. -/
theorem b12_6_a1_s14_ok :
    altsOK 360360 12 b12_6_top b12_6_a1 38 3 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 19 s. -/
theorem b12_6_a1_s15_ok :
    altsOK 360360 12 b12_6_top b12_6_a1 41 2 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 18 s. -/
theorem b12_6_a1_s16_ok :
    altsOK 360360 12 b12_6_top b12_6_a1 43 2 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 17 s. -/
theorem b12_6_a1_s17_ok :
    altsOK 360360 12 b12_6_top b12_6_a1 45 2 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 20 s. -/
theorem b12_6_a1_s18_ok :
    altsOK 360360 12 b12_6_top b12_6_a1 47 4 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 9 s. -/
theorem b12_6_a1_s19_ok :
    altsOK 360360 12 b12_6_top b12_6_a1 51 3 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 14 s. -/
theorem b12_6_integral_ok :
    integralOK 360360 12 b12_6_top b12_6 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 4 s. -/
theorem b12_6_c0_ok :
    cellsOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_6_top b12_6
      ⟨3178418779, 499999999999⟩ b12_6_c0 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 2 s. -/
theorem b12_7_tabs_ok :
    tablesOK 360360 12 b12_7_top b12_7 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 0 s. -/
theorem b12_7_integral_ok :
    integralOK 360360 12 b12_7_top b12_7 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 0 s. -/
theorem b12_7_c0_ok :
    cellsOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_7_top b12_7
      ⟨12500101391, 999999999999⟩ b12_7_c0 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 2 s. -/
theorem b12_8_tabs_ok :
    tablesOK 360360 12 b12_8_top b12_8 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 0 s. -/
theorem b12_8_integral_ok :
    integralOK 360360 12 b12_8_top b12_8 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 0 s. -/
theorem b12_8_c0_ok :
    cellsOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_8_top b12_8
      ⟨16382021677, 999999999999⟩ b12_8_c0 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 1 s. -/
theorem b12_9_tabs_ok :
    tablesOK 360360 12 b12_9_top b12_9 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 0 s. -/
theorem b12_9_integral_ok :
    integralOK 360360 12 b12_9_top b12_9 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 0 s. -/
theorem b12_9_c0_ok :
    cellsOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_9_top b12_9
      ⟨10301320593, 999999999999⟩ b12_9_c0 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 2 s. -/
theorem b12_10_tabs_ok :
    tablesOK 360360 12 b12_10_top b12_10 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 0 s. -/
theorem b12_10_integral_ok :
    integralOK 360360 12 b12_10_top b12_10 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 0 s. -/
theorem b12_10_c0_ok :
    cellsOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_10_top b12_10
      ⟨4169170561, 249999999999⟩ b12_10_c0 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 1 s. -/
theorem b12_11_tabs_ok :
    tablesOK 360360 12 b12_11_top b12_11 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 0 s. -/
theorem b12_11_integral_ok :
    integralOK 360360 12 b12_11_top b12_11 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 0 s. -/
theorem b12_11_c0_ok :
    cellsOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_11_top b12_11
      ⟨1806979653, 124999999999⟩ b12_11_c0 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 1 s. -/
theorem b12_12_tabs_ok :
    tablesOK 360360 12 b12_12_top b12_12 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 0 s. -/
theorem b12_12_integral_ok :
    integralOK 360360 12 b12_12_top b12_12 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 0 s. -/
theorem b12_12_c0_ok :
    cellsOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_12_top b12_12
      ⟨10204895231, 999999999999⟩ b12_12_c0 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 1 s. -/
theorem b12_13_tabs_ok :
    tablesOK 360360 12 b12_13_top b12_13 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 0 s. -/
theorem b12_13_integral_ok :
    integralOK 360360 12 b12_13_top b12_13 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 0 s. -/
theorem b12_13_c0_ok :
    cellsOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_13_top b12_13
      ⟨1209620863, 124999999999⟩ b12_13_c0 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 2 s. -/
theorem b12_14_tabs_ok :
    tablesOK 360360 12 b12_14_top b12_14 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 0 s. -/
theorem b12_14_integral_ok :
    integralOK 360360 12 b12_14_top b12_14 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 0 s. -/
theorem b12_14_c0_ok :
    cellsOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_14_top b12_14
      ⟨2326314019, 124999999999⟩ b12_14_c0 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 1 s. -/
theorem b12_15_tabs_ok :
    tablesOK 360360 12 b12_15_top b12_15 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 0 s. -/
theorem b12_15_integral_ok :
    integralOK 360360 12 b12_15_top b12_15 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 0 s. -/
theorem b12_15_c0_ok :
    cellsOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_15_top b12_15
      ⟨3120652823, 249999999999⟩ b12_15_c0 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 1 s. -/
theorem b12_16_tabs_ok :
    tablesOK 360360 12 b12_16_top b12_16 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 0 s. -/
theorem b12_16_integral_ok :
    integralOK 360360 12 b12_16_top b12_16 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 0 s. -/
theorem b12_16_c0_ok :
    cellsOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_16_top b12_16
      ⟨2628485239, 249999999999⟩ b12_16_c0 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 1 s. -/
theorem b12_17_tabs_ok :
    tablesOK 360360 12 b12_17_top b12_17 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 0 s. -/
theorem b12_17_integral_ok :
    integralOK 360360 12 b12_17_top b12_17 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 0 s. -/
theorem b12_17_c0_ok :
    cellsOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_17_top b12_17
      ⟨13898530867, 999999999999⟩ b12_17_c0 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 1 s. -/
theorem b12_18_tabs_ok :
    tablesOK 360360 12 b12_18_top b12_18 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 0 s. -/
theorem b12_18_integral_ok :
    integralOK 360360 12 b12_18_top b12_18 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 0 s. -/
theorem b12_18_c0_ok :
    cellsOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_18_top b12_18
      ⟨2100016099, 249999999999⟩ b12_18_c0 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 2 s. -/
theorem b12_19_tabs_ok :
    tablesOK 360360 12 b12_19_top b12_19 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 0 s. -/
theorem b12_19_integral_ok :
    integralOK 360360 12 b12_19_top b12_19 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 0 s. -/
theorem b12_19_c0_ok :
    cellsOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_19_top b12_19
      ⟨439370587, 31249999999⟩ b12_19_c0 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 3 s. -/
theorem b12_20_tabs_ok :
    tablesOK 360360 12 b12_20_top b12_20 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 0 s. -/
theorem b12_20_integral_ok :
    integralOK 360360 12 b12_20_top b12_20 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 0 s. -/
theorem b12_20_c0_ok :
    cellsOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_20_top b12_20
      ⟨19869503267, 999999999999⟩ b12_20_c0 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 2 s. -/
theorem b12_21_tabs_ok :
    tablesOK 360360 12 b12_21_top b12_21 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 0 s. -/
theorem b12_21_integral_ok :
    integralOK 360360 12 b12_21_top b12_21 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 0 s. -/
theorem b12_21_c0_ok :
    cellsOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_21_top b12_21
      ⟨14482984897, 999999999999⟩ b12_21_c0 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 1 s. -/
theorem b12_22_tabs_ok :
    tablesOK 360360 12 b12_22_top b12_22 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 0 s. -/
theorem b12_22_integral_ok :
    integralOK 360360 12 b12_22_top b12_22 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 0 s. -/
theorem b12_22_c0_ok :
    cellsOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_22_top b12_22
      ⟨6584296749, 499999999999⟩ b12_22_c0 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 1 s. -/
theorem b12_23_tabs_ok :
    tablesOK 360360 12 b12_23_top b12_23 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 0 s. -/
theorem b12_23_integral_ok :
    integralOK 360360 12 b12_23_top b12_23 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 0 s. -/
theorem b12_23_c0_ok :
    cellsOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_23_top b12_23
      ⟨18390719387, 999999999999⟩ b12_23_c0 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 2 s. -/
theorem b12_24_tabs_ok :
    tablesOK 360360 12 b12_24_top b12_24 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 0 s. -/
theorem b12_24_integral_ok :
    integralOK 360360 12 b12_24_top b12_24 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 0 s. -/
theorem b12_24_c0_ok :
    cellsOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_24_top b12_24
      ⟨15215174689, 999999999999⟩ b12_24_c0 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 1 s. -/
theorem b12_25_tabs_ok :
    tablesOK 360360 12 b12_25_top b12_25 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 0 s. -/
theorem b12_25_integral_ok :
    integralOK 360360 12 b12_25_top b12_25 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 0 s. -/
theorem b12_25_c0_ok :
    cellsOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_25_top b12_25
      ⟨6193771429, 499999999999⟩ b12_25_c0 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 3 s. -/
theorem b12_26_tabs_ok :
    tablesOK 360360 12 b12_26_top b12_26 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 0 s. -/
theorem b12_26_integral_ok :
    integralOK 360360 12 b12_26_top b12_26 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 0 s. -/
theorem b12_26_c0_ok :
    cellsOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_26_top b12_26
      ⟨9986800077, 499999999999⟩ b12_26_c0 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 1 s. -/
theorem b12_27_tabs_ok :
    tablesOK 360360 12 b12_27_top b12_27 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 0 s. -/
theorem b12_27_integral_ok :
    integralOK 360360 12 b12_27_top b12_27 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 0 s. -/
theorem b12_27_c0_ok :
    cellsOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_27_top b12_27
      ⟨2628485239, 249999999999⟩ b12_27_c0 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 1 s. -/
theorem b12_28_tabs_ok :
    tablesOK 360360 12 b12_28_top b12_28 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 0 s. -/
theorem b12_28_integral_ok :
    integralOK 360360 12 b12_28_top b12_28 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 0 s. -/
theorem b12_28_c0_ok :
    cellsOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_28_top b12_28
      ⟨15812724109, 999999999999⟩ b12_28_c0 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 2 s. -/
theorem b12_29_tabs_ok :
    tablesOK 360360 12 b12_29_top b12_29 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 0 s. -/
theorem b12_29_integral_ok :
    integralOK 360360 12 b12_29_top b12_29 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 0 s. -/
theorem b12_29_c0_ok :
    cellsOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_29_top b12_29
      ⟨1835793347, 99999999999⟩ b12_29_c0 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 3 s. -/
theorem b12_30_tabs_ok :
    tablesOK 360360 12 b12_30_top b12_30 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 0 s. -/
theorem b12_30_integral_ok :
    integralOK 360360 12 b12_30_top b12_30 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 0 s. -/
theorem b12_30_c0_ok :
    cellsOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_30_top b12_30
      ⟨16258930499, 999999999999⟩ b12_30_c0 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 1 s. -/
theorem b12_31_tabs_ok :
    tablesOK 360360 12 b12_31_top b12_31 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 0 s. -/
theorem b12_31_integral_ok :
    integralOK 360360 12 b12_31_top b12_31 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 0 s. -/
theorem b12_31_c0_ok :
    cellsOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_31_top b12_31
      ⟨179943019, 19999999999⟩ b12_31_c0 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 3 s. -/
theorem b12_32_tabs_ok :
    tablesOK 360360 12 b12_32_top b12_32 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 0 s. -/
theorem b12_32_integral_ok :
    integralOK 360360 12 b12_32_top b12_32 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 0 s. -/
theorem b12_32_c0_ok :
    cellsOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_32_top b12_32
      ⟨10144950621, 499999999999⟩ b12_32_c0 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 1 s. -/
theorem b12_33_tabs_ok :
    tablesOK 360360 12 b12_33_top b12_33 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 0 s. -/
theorem b12_33_integral_ok :
    integralOK 360360 12 b12_33_top b12_33 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 0 s. -/
theorem b12_33_c0_ok :
    cellsOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_33_top b12_33
      ⟨3120652823, 249999999999⟩ b12_33_c0 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 3 s. -/
theorem b12_34_tabs_ok :
    tablesOK 360360 12 b12_34_top b12_34 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 0 s. -/
theorem b12_34_integral_ok :
    integralOK 360360 12 b12_34_top b12_34 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 0 s. -/
theorem b12_34_c0_ok :
    cellsOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_34_top b12_34
      ⟨10531046603, 499999999999⟩ b12_34_c0 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 2 s. -/
theorem b12_35_tabs_ok :
    tablesOK 360360 12 b12_35_top b12_35 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 0 s. -/
theorem b12_35_integral_ok :
    integralOK 360360 12 b12_35_top b12_35 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 0 s. -/
theorem b12_35_c0_ok :
    cellsOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_35_top b12_35
      ⟨4876809963, 249999999999⟩ b12_35_c0 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 1 s. -/
theorem b12_36_tabs_ok :
    tablesOK 360360 12 b12_36_top b12_36 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 0 s. -/
theorem b12_36_integral_ok :
    integralOK 360360 12 b12_36_top b12_36 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 0 s. -/
theorem b12_36_c0_ok :
    cellsOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_36_top b12_36
      ⟨7641873877, 499999999999⟩ b12_36_c0 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 2 s. -/
theorem b12_37_tabs_ok :
    tablesOK 360360 12 b12_37_top b12_37 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 0 s. -/
theorem b12_37_integral_ok :
    integralOK 360360 12 b12_37_top b12_37 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 0 s. -/
theorem b12_37_c0_ok :
    cellsOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_37_top b12_37
      ⟨898299591, 62499999999⟩ b12_37_c0 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 4 s. -/
theorem b12_38_tabs_ok :
    tablesOK 360360 12 b12_38_top b12_38 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 0 s. -/
theorem b12_38_integral_ok :
    integralOK 360360 12 b12_38_top b12_38 = true := by
  decide +kernel

/-- A kernel check of band 12, estimated 0 s. -/
theorem b12_38_c0_ok :
    cellsOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_38_top b12_38
      ⟨20754748187, 999999999999⟩ b12_38_c0 = true := by
  decide +kernel

end Erdos361.Certificates.BandsCoupled
