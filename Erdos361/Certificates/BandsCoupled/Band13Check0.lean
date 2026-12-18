module

public import Erdos361.Certificates.BandsCoupled.Band13Data

/-! # Kernel checks 0 of band 13 -/

@[expose] public section

namespace Erdos361.Certificates.BandsCoupled

/-- A kernel check of band 13, estimated 3 s. -/
theorem b13_0_tabs_ok :
    tablesOK 360360 13 b13_0_top b13_0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_0_integral_ok :
    integralOK 360360 13 b13_0_top b13_0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 6 s. -/
theorem b13_0_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_0_top b13_0
      ⟨287064331, 199999999999⟩ b13_0_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 2 s. -/
theorem b13_1_tabs_ok :
    tablesOK 360360 13 b13_1_top b13_1 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_1_integral_ok :
    integralOK 360360 13 b13_1_top b13_1 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 20 s. -/
theorem b13_1_c0_ok :
    cellsOK 360360 13 ⟨158, 245734⟩ b13_1_top b13_1
      ⟨487109259, 999999999999⟩ b13_1_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 20 s. -/
theorem b13_1_c1_ok :
    cellsOK 360360 13 ⟨31, 28174⟩ b13_1_top b13_1
      ⟨158, 245734⟩ b13_1_c1 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 16 s. -/
theorem b13_1_c2_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_1_top b13_1
      ⟨31, 28174⟩ b13_1_c2 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 1 s. -/
theorem b13_2_tabs_ok :
    tablesOK 360360 13 b13_2_top b13_2 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_2_integral_ok :
    integralOK 360360 13 b13_2_top b13_2 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_2_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_2_top b13_2
      ⟨13551303911, 999999999999⟩ b13_2_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 1 s. -/
theorem b13_3_tabs_ok :
    tablesOK 360360 13 b13_3_top b13_3 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_3_integral_ok :
    integralOK 360360 13 b13_3_top b13_3 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_3_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_3_top b13_3
      ⟨15183330321, 999999999999⟩ b13_3_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 1 s. -/
theorem b13_4_tabs_ok :
    tablesOK 360360 13 b13_4_top b13_4 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_4_integral_ok :
    integralOK 360360 13 b13_4_top b13_4 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_4_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_4_top b13_4
      ⟨2801026641, 249999999999⟩ b13_4_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 1 s. -/
theorem b13_5_tabs_ok :
    tablesOK 360360 13 b13_5_top b13_5 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_5_integral_ok :
    integralOK 360360 13 b13_5_top b13_5 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_5_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_5_top b13_5
      ⟨16867935451, 999999999999⟩ b13_5_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_6_tabs_ok :
    tablesOK 360360 13 b13_6_top b13_6 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_6_integral_ok :
    integralOK 360360 13 b13_6_top b13_6 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_6_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_6_top b13_6
      ⟨3725961511, 499999999999⟩ b13_6_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 1 s. -/
theorem b13_7_tabs_ok :
    tablesOK 360360 13 b13_7_top b13_7 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_7_integral_ok :
    integralOK 360360 13 b13_7_top b13_7 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_7_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_7_top b13_7
      ⟨14716259179, 999999999999⟩ b13_7_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 1 s. -/
theorem b13_8_tabs_ok :
    tablesOK 360360 13 b13_8_top b13_8 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_8_integral_ok :
    integralOK 360360 13 b13_8_top b13_8 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_8_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_8_top b13_8
      ⟨936627221, 124999999999⟩ b13_8_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 1 s. -/
theorem b13_9_tabs_ok :
    tablesOK 360360 13 b13_9_top b13_9 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_9_integral_ok :
    integralOK 360360 13 b13_9_top b13_9 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_9_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_9_top b13_9
      ⟨13641622077, 999999999999⟩ b13_9_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 1 s. -/
theorem b13_10_tabs_ok :
    tablesOK 360360 13 b13_10_top b13_10 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_10_integral_ok :
    integralOK 360360 13 b13_10_top b13_10 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_10_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_10_top b13_10
      ⟨2667683363, 249999999999⟩ b13_10_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 1 s. -/
theorem b13_11_tabs_ok :
    tablesOK 360360 13 b13_11_top b13_11 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_11_integral_ok :
    integralOK 360360 13 b13_11_top b13_11 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_11_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_11_top b13_11
      ⟨3374207967, 199999999999⟩ b13_11_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 1 s. -/
theorem b13_12_tabs_ok :
    tablesOK 360360 13 b13_12_top b13_12 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_12_integral_ok :
    integralOK 360360 13 b13_12_top b13_12 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_12_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_12_top b13_12
      ⟨4508805007, 249999999999⟩ b13_12_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 1 s. -/
theorem b13_13_tabs_ok :
    tablesOK 360360 13 b13_13_top b13_13 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_13_integral_ok :
    integralOK 360360 13 b13_13_top b13_13 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_13_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_13_top b13_13
      ⟨14094927457, 999999999999⟩ b13_13_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 1 s. -/
theorem b13_14_tabs_ok :
    tablesOK 360360 13 b13_14_top b13_14 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_14_integral_ok :
    integralOK 360360 13 b13_14_top b13_14 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_14_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_14_top b13_14
      ⟨14291511443, 999999999999⟩ b13_14_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 1 s. -/
theorem b13_15_tabs_ok :
    tablesOK 360360 13 b13_15_top b13_15 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_15_integral_ok :
    integralOK 360360 13 b13_15_top b13_15 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_15_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_15_top b13_15
      ⟨16266189809, 999999999999⟩ b13_15_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 1 s. -/
theorem b13_16_tabs_ok :
    tablesOK 360360 13 b13_16_top b13_16 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_16_integral_ok :
    integralOK 360360 13 b13_16_top b13_16 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_16_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_16_top b13_16
      ⟨2342264547, 249999999999⟩ b13_16_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 1 s. -/
theorem b13_17_tabs_ok :
    tablesOK 360360 13 b13_17_top b13_17 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_17_integral_ok :
    integralOK 360360 13 b13_17_top b13_17 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_17_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_17_top b13_17
      ⟨13551303911, 999999999999⟩ b13_17_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 1 s. -/
theorem b13_18_tabs_ok :
    tablesOK 360360 13 b13_18_top b13_18 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_18_integral_ok :
    integralOK 360360 13 b13_18_top b13_18 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_18_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_18_top b13_18
      ⟨17858317243, 999999999999⟩ b13_18_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 2 s. -/
theorem b13_19_tabs_ok :
    tablesOK 360360 13 b13_19_top b13_19 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_19_integral_ok :
    integralOK 360360 13 b13_19_top b13_19 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_19_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_19_top b13_19
      ⟨3725184253, 199999999999⟩ b13_19_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 1 s. -/
theorem b13_20_tabs_ok :
    tablesOK 360360 13 b13_20_top b13_20 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_20_integral_ok :
    integralOK 360360 13 b13_20_top b13_20 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_20_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_20_top b13_20
      ⟨14534335743, 999999999999⟩ b13_20_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 1 s. -/
theorem b13_21_tabs_ok :
    tablesOK 360360 13 b13_21_top b13_21 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_21_integral_ok :
    integralOK 360360 13 b13_21_top b13_21 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_21_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_21_top b13_21
      ⟨7170781847, 999999999999⟩ b13_21_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 1 s. -/
theorem b13_22_tabs_ok :
    tablesOK 360360 13 b13_22_top b13_22 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_22_integral_ok :
    integralOK 360360 13 b13_22_top b13_22 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_22_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_22_top b13_22
      ⟨7184847643, 499999999999⟩ b13_22_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 1 s. -/
theorem b13_23_tabs_ok :
    tablesOK 360360 13 b13_23_top b13_23 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_23_integral_ok :
    integralOK 360360 13 b13_23_top b13_23 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_23_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_23_top b13_23
      ⟨557279079, 49999999999⟩ b13_23_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 1 s. -/
theorem b13_24_tabs_ok :
    tablesOK 360360 13 b13_24_top b13_24 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_24_integral_ok :
    integralOK 360360 13 b13_24_top b13_24 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_24_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_24_top b13_24
      ⟨2307716137, 249999999999⟩ b13_24_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 1 s. -/
theorem b13_25_tabs_ok :
    tablesOK 360360 13 b13_25_top b13_25 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_25_integral_ok :
    integralOK 360360 13 b13_25_top b13_25 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_25_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_25_top b13_25
      ⟨3773504019, 249999999999⟩ b13_25_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 1 s. -/
theorem b13_26_tabs_ok :
    tablesOK 360360 13 b13_26_top b13_26 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_26_integral_ok :
    integralOK 360360 13 b13_26_top b13_26 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_26_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_26_top b13_26
      ⟨18536427279, 999999999999⟩ b13_26_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 1 s. -/
theorem b13_27_tabs_ok :
    tablesOK 360360 13 b13_27_top b13_27 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_27_integral_ok :
    integralOK 360360 13 b13_27_top b13_27 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_27_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_27_top b13_27
      ⟨3652936327, 249999999999⟩ b13_27_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 1 s. -/
theorem b13_28_tabs_ok :
    tablesOK 360360 13 b13_28_top b13_28 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_28_integral_ok :
    integralOK 360360 13 b13_28_top b13_28 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_28_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_28_top b13_28
      ⟨16573227939, 999999999999⟩ b13_28_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 1 s. -/
theorem b13_29_tabs_ok :
    tablesOK 360360 13 b13_29_top b13_29 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_29_integral_ok :
    integralOK 360360 13 b13_29_top b13_29 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_29_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_29_top b13_29
      ⟨2639010267, 199999999999⟩ b13_29_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 2 s. -/
theorem b13_30_tabs_ok :
    tablesOK 360360 13 b13_30_top b13_30 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_30_integral_ok :
    integralOK 360360 13 b13_30_top b13_30 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_30_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_30_top b13_30
      ⟨5154082719, 249999999999⟩ b13_30_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 1 s. -/
theorem b13_31_tabs_ok :
    tablesOK 360360 13 b13_31_top b13_31 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_31_integral_ok :
    integralOK 360360 13 b13_31_top b13_31 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_31_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_31_top b13_31
      ⟨12149720413, 999999999999⟩ b13_31_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 1 s. -/
theorem b13_32_tabs_ok :
    tablesOK 360360 13 b13_32_top b13_32 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_32_integral_ok :
    integralOK 360360 13 b13_32_top b13_32 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_32_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_32_top b13_32
      ⟨15183330321, 999999999999⟩ b13_32_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 1 s. -/
theorem b13_33_tabs_ok :
    tablesOK 360360 13 b13_33_top b13_33 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_33_integral_ok :
    integralOK 360360 13 b13_33_top b13_33 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_33_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_33_top b13_33
      ⟨15236405587, 999999999999⟩ b13_33_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 1 s. -/
theorem b13_34_tabs_ok :
    tablesOK 360360 13 b13_34_top b13_34 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_34_integral_ok :
    integralOK 360360 13 b13_34_top b13_34 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_34_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_34_top b13_34
      ⟨2801026641, 249999999999⟩ b13_34_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 2 s. -/
theorem b13_35_tabs_ok :
    tablesOK 360360 13 b13_35_top b13_35 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_35_integral_ok :
    integralOK 360360 13 b13_35_top b13_35 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_35_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_35_top b13_35
      ⟨2439574203, 124999999999⟩ b13_35_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 2 s. -/
theorem b13_36_tabs_ok :
    tablesOK 360360 13 b13_36_top b13_36 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_36_integral_ok :
    integralOK 360360 13 b13_36_top b13_36 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_36_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_36_top b13_36
      ⟨506921859, 31249999999⟩ b13_36_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 1 s. -/
theorem b13_37_tabs_ok :
    tablesOK 360360 13 b13_37_top b13_37 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_37_integral_ok :
    integralOK 360360 13 b13_37_top b13_37 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_37_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_37_top b13_37
      ⟨3379629611, 499999999999⟩ b13_37_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 2 s. -/
theorem b13_38_tabs_ok :
    tablesOK 360360 13 b13_38_top b13_38 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_38_integral_ok :
    integralOK 360360 13 b13_38_top b13_38 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_38_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_38_top b13_38
      ⟨10259849359, 499999999999⟩ b13_38_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 1 s. -/
theorem b13_39_tabs_ok :
    tablesOK 360360 13 b13_39_top b13_39 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_39_integral_ok :
    integralOK 360360 13 b13_39_top b13_39 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_39_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_39_top b13_39
      ⟨14716259179, 999999999999⟩ b13_39_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 1 s. -/
theorem b13_40_tabs_ok :
    tablesOK 360360 13 b13_40_top b13_40 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_40_integral_ok :
    integralOK 360360 13 b13_40_top b13_40 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_40_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_40_top b13_40
      ⟨16419851043, 999999999999⟩ b13_40_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 2 s. -/
theorem b13_41_tabs_ok :
    tablesOK 360360 13 b13_41_top b13_41 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_41_integral_ok :
    integralOK 360360 13 b13_41_top b13_41 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_41_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_41_top b13_41
      ⟨18877655949, 999999999999⟩ b13_41_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 1 s. -/
theorem b13_42_tabs_ok :
    tablesOK 360360 13 b13_42_top b13_42 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_42_integral_ok :
    integralOK 360360 13 b13_42_top b13_42 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_42_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_42_top b13_42
      ⟨6837671719, 999999999999⟩ b13_42_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 2 s. -/
theorem b13_43_tabs_ok :
    tablesOK 360360 13 b13_43_top b13_43 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_43_integral_ok :
    integralOK 360360 13 b13_43_top b13_43 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_43_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_43_top b13_43
      ⟨19713062073, 999999999999⟩ b13_43_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 1 s. -/
theorem b13_44_tabs_ok :
    tablesOK 360360 13 b13_44_top b13_44 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_44_integral_ok :
    integralOK 360360 13 b13_44_top b13_44 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_44_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_44_top b13_44
      ⟨14534335743, 999999999999⟩ b13_44_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 1 s. -/
theorem b13_45_tabs_ok :
    tablesOK 360360 13 b13_45_top b13_45 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_45_integral_ok :
    integralOK 360360 13 b13_45_top b13_45 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_45_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_45_top b13_45
      ⟨13946901123, 999999999999⟩ b13_45_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 2 s. -/
theorem b13_46_tabs_ok :
    tablesOK 360360 13 b13_46_top b13_46 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_46_integral_ok :
    integralOK 360360 13 b13_46_top b13_46 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_46_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_46_top b13_46
      ⟨5173353513, 249999999999⟩ b13_46_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 1 s. -/
theorem b13_47_tabs_ok :
    tablesOK 360360 13 b13_47_top b13_47 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_47_integral_ok :
    integralOK 360360 13 b13_47_top b13_47 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_47_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_47_top b13_47
      ⟨7184847643, 499999999999⟩ b13_47_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 1 s. -/
theorem b13_48_tabs_ok :
    tablesOK 360360 13 b13_48_top b13_48 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_48_integral_ok :
    integralOK 360360 13 b13_48_top b13_48 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_48_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_48_top b13_48
      ⟨1895103283, 99999999999⟩ b13_48_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 1 s. -/
theorem b13_49_tabs_ok :
    tablesOK 360360 13 b13_49_top b13_49 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_49_integral_ok :
    integralOK 360360 13 b13_49_top b13_49 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_49_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_49_top b13_49
      ⟨436507169, 31249999999⟩ b13_49_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 4 s. -/
theorem b13_50_tabs_ok :
    tablesOK 360360 13 b13_50_top b13_50 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_50_integral_ok :
    integralOK 360360 13 b13_50_top b13_50 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_50_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_50_top b13_50
      ⟨1960933893, 99999999999⟩ b13_50_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 1 s. -/
theorem b13_51_tabs_ok :
    tablesOK 360360 13 b13_51_top b13_51 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_51_integral_ok :
    integralOK 360360 13 b13_51_top b13_51 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_51_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_51_top b13_51
      ⟨4508805007, 249999999999⟩ b13_51_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 1 s. -/
theorem b13_52_tabs_ok :
    tablesOK 360360 13 b13_52_top b13_52 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_52_integral_ok :
    integralOK 360360 13 b13_52_top b13_52 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_52_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_52_top b13_52
      ⟨3302459229, 199999999999⟩ b13_52_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 1 s. -/
theorem b13_53_tabs_ok :
    tablesOK 360360 13 b13_53_top b13_53 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_53_integral_ok :
    integralOK 360360 13 b13_53_top b13_53 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_53_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_53_top b13_53
      ⟨14094927457, 999999999999⟩ b13_53_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_54_tabs_ok :
    tablesOK 360360 13 b13_54_top b13_54 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_54_integral_ok :
    integralOK 360360 13 b13_54_top b13_54 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_54_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_54_top b13_54
      ⟨3725961511, 499999999999⟩ b13_54_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 3 s. -/
theorem b13_55_tabs_ok :
    tablesOK 360360 13 b13_55_top b13_55 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_55_integral_ok :
    integralOK 360360 13 b13_55_top b13_55 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_55_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_55_top b13_55
      ⟨21234256587, 999999999999⟩ b13_55_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 1 s. -/
theorem b13_56_tabs_ok :
    tablesOK 360360 13 b13_56_top b13_56 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_56_integral_ok :
    integralOK 360360 13 b13_56_top b13_56 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_56_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_56_top b13_56
      ⟨14291511443, 999999999999⟩ b13_56_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 1 s. -/
theorem b13_57_tabs_ok :
    tablesOK 360360 13 b13_57_top b13_57 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_57_integral_ok :
    integralOK 360360 13 b13_57_top b13_57 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_57_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_57_top b13_57
      ⟨16200446069, 999999999999⟩ b13_57_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 1 s. -/
theorem b13_58_tabs_ok :
    tablesOK 360360 13 b13_58_top b13_58 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_58_integral_ok :
    integralOK 360360 13 b13_58_top b13_58 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_58_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_58_top b13_58
      ⟨9301322383, 499999999999⟩ b13_58_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 1 s. -/
theorem b13_59_tabs_ok :
    tablesOK 360360 13 b13_59_top b13_59 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_59_integral_ok :
    integralOK 360360 13 b13_59_top b13_59 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_59_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_59_top b13_59
      ⟨1269435639, 124999999999⟩ b13_59_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 1 s. -/
theorem b13_60_tabs_ok :
    tablesOK 360360 13 b13_60_top b13_60 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_60_integral_ok :
    integralOK 360360 13 b13_60_top b13_60 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_60_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_60_top b13_60
      ⟨12936209243, 999999999999⟩ b13_60_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 2 s. -/
theorem b13_61_tabs_ok :
    tablesOK 360360 13 b13_61_top b13_61 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_61_integral_ok :
    integralOK 360360 13 b13_61_top b13_61 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_61_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_61_top b13_61
      ⟨20648955263, 999999999999⟩ b13_61_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 1 s. -/
theorem b13_62_tabs_ok :
    tablesOK 360360 13 b13_62_top b13_62 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_62_integral_ok :
    integralOK 360360 13 b13_62_top b13_62 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_62_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_62_top b13_62
      ⟨52175343, 3124999999⟩ b13_62_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 2 s. -/
theorem b13_63_tabs_ok :
    tablesOK 360360 13 b13_63_top b13_63 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_63_integral_ok :
    integralOK 360360 13 b13_63_top b13_63 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_63_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_63_top b13_63
      ⟨847459589, 39999999999⟩ b13_63_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 1 s. -/
theorem b13_64_tabs_ok :
    tablesOK 360360 13 b13_64_top b13_64 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_64_integral_ok :
    integralOK 360360 13 b13_64_top b13_64 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_64_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_64_top b13_64
      ⟨9396278069, 499999999999⟩ b13_64_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 1 s. -/
theorem b13_65_tabs_ok :
    tablesOK 360360 13 b13_65_top b13_65 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_65_integral_ok :
    integralOK 360360 13 b13_65_top b13_65 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_65_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_65_top b13_65
      ⟨3198368229, 249999999999⟩ b13_65_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 2 s. -/
theorem b13_66_tabs_ok :
    tablesOK 360360 13 b13_66_top b13_66 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_66_integral_ok :
    integralOK 360360 13 b13_66_top b13_66 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_66_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_66_top b13_66
      ⟨3725184253, 199999999999⟩ b13_66_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 2 s. -/
theorem b13_67_tabs_ok :
    tablesOK 360360 13 b13_67_top b13_67 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_67_integral_ok :
    integralOK 360360 13 b13_67_top b13_67 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_67_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_67_top b13_67
      ⟨209366907, 12499999999⟩ b13_67_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 1 s. -/
theorem b13_68_tabs_ok :
    tablesOK 360360 13 b13_68_top b13_68 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_68_integral_ok :
    integralOK 360360 13 b13_68_top b13_68 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_68_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_68_top b13_68
      ⟨14534335743, 999999999999⟩ b13_68_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 2 s. -/
theorem b13_69_tabs_ok :
    tablesOK 360360 13 b13_69_top b13_69 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_69_integral_ok :
    integralOK 360360 13 b13_69_top b13_69 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_69_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_69_top b13_69
      ⟨20818828061, 999999999999⟩ b13_69_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 1 s. -/
theorem b13_70_tabs_ok :
    tablesOK 360360 13 b13_70_top b13_70 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_70_integral_ok :
    integralOK 360360 13 b13_70_top b13_70 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_70_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_70_top b13_70
      ⟨7170781847, 999999999999⟩ b13_70_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 3 s. -/
theorem b13_71_tabs_ok :
    tablesOK 360360 13 b13_71_top b13_71 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_71_integral_ok :
    integralOK 360360 13 b13_71_top b13_71 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_71_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_71_top b13_71
      ⟨10658009237, 499999999999⟩ b13_71_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 1 s. -/
theorem b13_72_tabs_ok :
    tablesOK 360360 13 b13_72_top b13_72 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_72_integral_ok :
    integralOK 360360 13 b13_72_top b13_72 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_72_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_72_top b13_72
      ⟨3502231213, 249999999999⟩ b13_72_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 1 s. -/
theorem b13_73_tabs_ok :
    tablesOK 360360 13 b13_73_top b13_73 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_73_integral_ok :
    integralOK 360360 13 b13_73_top b13_73 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_73_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_73_top b13_73
      ⟨14716259179, 999999999999⟩ b13_73_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 2 s. -/
theorem b13_74_tabs_ok :
    tablesOK 360360 13 b13_74_top b13_74 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_74_integral_ok :
    integralOK 360360 13 b13_74_top b13_74 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_74_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_74_top b13_74
      ⟨297059673, 15624999999⟩ b13_74_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 1 s. -/
theorem b13_75_tabs_ok :
    tablesOK 360360 13 b13_75_top b13_75 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_75_integral_ok :
    integralOK 360360 13 b13_75_top b13_75 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_75_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_75_top b13_75
      ⟨17478938829, 999999999999⟩ b13_75_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 1 s. -/
theorem b13_76_tabs_ok :
    tablesOK 360360 13 b13_76_top b13_76 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_76_integral_ok :
    integralOK 360360 13 b13_76_top b13_76 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_76_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_76_top b13_76
      ⟨6214507309, 499999999999⟩ b13_76_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 1 s. -/
theorem b13_77_tabs_ok :
    tablesOK 360360 13 b13_77_top b13_77 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_77_integral_ok :
    integralOK 360360 13 b13_77_top b13_77 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_77_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_77_top b13_77
      ⟨8687427123, 499999999999⟩ b13_77_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 1 s. -/
theorem b13_78_tabs_ok :
    tablesOK 360360 13 b13_78_top b13_78 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_78_integral_ok :
    integralOK 360360 13 b13_78_top b13_78 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_78_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_78_top b13_78
      ⟨2748606053, 249999999999⟩ b13_78_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 3 s. -/
theorem b13_79_tabs_ok :
    tablesOK 360360 13 b13_79_top b13_79 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_79_integral_ok :
    integralOK 360360 13 b13_79_top b13_79 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_79_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_79_top b13_79
      ⟨2634198219, 124999999999⟩ b13_79_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 1 s. -/
theorem b13_80_tabs_ok :
    tablesOK 360360 13 b13_80_top b13_80 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_80_integral_ok :
    integralOK 360360 13 b13_80_top b13_80 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_80_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_80_top b13_80
      ⟨17300229509, 999999999999⟩ b13_80_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 1 s. -/
theorem b13_81_tabs_ok :
    tablesOK 360360 13 b13_81_top b13_81 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_81_integral_ok :
    integralOK 360360 13 b13_81_top b13_81 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_81_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_81_top b13_81
      ⟨20654457461, 999999999999⟩ b13_81_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 1 s. -/
theorem b13_82_tabs_ok :
    tablesOK 360360 13 b13_82_top b13_82 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_82_integral_ok :
    integralOK 360360 13 b13_82_top b13_82 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_82_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_82_top b13_82
      ⟨15347448407, 999999999999⟩ b13_82_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 1 s. -/
theorem b13_83_tabs_ok :
    tablesOK 360360 13 b13_83_top b13_83 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_83_integral_ok :
    integralOK 360360 13 b13_83_top b13_83 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_83_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_83_top b13_83
      ⟨16573227939, 999999999999⟩ b13_83_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 3 s. -/
theorem b13_84_tabs_ok :
    tablesOK 360360 13 b13_84_top b13_84 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_84_integral_ok :
    integralOK 360360 13 b13_84_top b13_84 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_84_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_84_top b13_84
      ⟨206192637, 9999999999⟩ b13_84_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 1 s. -/
theorem b13_85_tabs_ok :
    tablesOK 360360 13 b13_85_top b13_85 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_85_integral_ok :
    integralOK 360360 13 b13_85_top b13_85 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_85_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_85_top b13_85
      ⟨2639010267, 199999999999⟩ b13_85_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 1 s. -/
theorem b13_86_tabs_ok :
    tablesOK 360360 13 b13_86_top b13_86 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_86_integral_ok :
    integralOK 360360 13 b13_86_top b13_86 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_86_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_86_top b13_86
      ⟨3697928311, 499999999999⟩ b13_86_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 1 s. -/
theorem b13_87_tabs_ok :
    tablesOK 360360 13 b13_87_top b13_87 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_87_integral_ok :
    integralOK 360360 13 b13_87_top b13_87 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_87_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_87_top b13_87
      ⟨14741224067, 999999999999⟩ b13_87_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 1 s. -/
theorem b13_88_tabs_ok :
    tablesOK 360360 13 b13_88_top b13_88 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_88_integral_ok :
    integralOK 360360 13 b13_88_top b13_88 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_88_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_88_top b13_88
      ⟨4817642901, 249999999999⟩ b13_88_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 2 s. -/
theorem b13_89_tabs_ok :
    tablesOK 360360 13 b13_89_top b13_89 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_89_integral_ok :
    integralOK 360360 13 b13_89_top b13_89 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_89_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_89_top b13_89
      ⟨5154082719, 249999999999⟩ b13_89_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 3 s. -/
theorem b13_90_tabs_ok :
    tablesOK 360360 13 b13_90_top b13_90 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_90_integral_ok :
    integralOK 360360 13 b13_90_top b13_90 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_90_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_90_top b13_90
      ⟨2732153851, 124999999999⟩ b13_90_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 1 s. -/
theorem b13_91_tabs_ok :
    tablesOK 360360 13 b13_91_top b13_91 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_91_integral_ok :
    integralOK 360360 13 b13_91_top b13_91 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_91_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_91_top b13_91
      ⟨15775634891, 999999999999⟩ b13_91_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 1 s. -/
theorem b13_92_tabs_ok :
    tablesOK 360360 13 b13_92_top b13_92 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_92_integral_ok :
    integralOK 360360 13 b13_92_top b13_92 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_92_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_92_top b13_92
      ⟨14534335743, 999999999999⟩ b13_92_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 1 s. -/
theorem b13_93_tabs_ok :
    tablesOK 360360 13 b13_93_top b13_93 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_93_integral_ok :
    integralOK 360360 13 b13_93_top b13_93 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_93_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_93_top b13_93
      ⟨14094927457, 999999999999⟩ b13_93_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 1 s. -/
theorem b13_94_tabs_ok :
    tablesOK 360360 13 b13_94_top b13_94 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_94_integral_ok :
    integralOK 360360 13 b13_94_top b13_94 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_94_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_94_top b13_94
      ⟨196787157, 12499999999⟩ b13_94_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 1 s. -/
theorem b13_95_tabs_ok :
    tablesOK 360360 13 b13_95_top b13_95 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_95_integral_ok :
    integralOK 360360 13 b13_95_top b13_95 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_95_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_95_top b13_95
      ⟨139126733, 7812499999⟩ b13_95_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 1 s. -/
theorem b13_96_tabs_ok :
    tablesOK 360360 13 b13_96_top b13_96 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_96_integral_ok :
    integralOK 360360 13 b13_96_top b13_96 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_96_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_96_top b13_96
      ⟨11271367459, 999999999999⟩ b13_96_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 1 s. -/
theorem b13_97_tabs_ok :
    tablesOK 360360 13 b13_97_top b13_97 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_97_integral_ok :
    integralOK 360360 13 b13_97_top b13_97 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_97_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_97_top b13_97
      ⟨7184847643, 499999999999⟩ b13_97_c0 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 3 s. -/
theorem b13_98_tabs_ok :
    tablesOK 360360 13 b13_98_top b13_98 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_98_integral_ok :
    integralOK 360360 13 b13_98_top b13_98 = true := by
  decide +kernel

/-- A kernel check of band 13, estimated 0 s. -/
theorem b13_98_c0_ok :
    cellsOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_98_top b13_98
      ⟨10870813711, 499999999999⟩ b13_98_c0 = true := by
  decide +kernel

end Erdos361.Certificates.BandsCoupled
