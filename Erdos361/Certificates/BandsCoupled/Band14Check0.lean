module

public import Erdos361.Certificates.BandsCoupled.Band14Data

/-! # Kernel checks 0 of band 14 -/

@[expose] public section

namespace Erdos361.Certificates.BandsCoupled

/-- A kernel check of band 14, estimated 4 s. -/
theorem b14_0_tabs_ok :
    tablesOK 360360 14 b14_0_top b14_0 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_0_integral_ok :
    integralOK 360360 14 b14_0_top b14_0 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 1 s. -/
theorem b14_0_c0_ok :
    cellsOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_0_top b14_0
      ⟨1419298897, 499999999999⟩ b14_0_c0 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 3 s. -/
theorem b14_1_tabs_ok :
    tablesOK 360360 14 b14_1_top b14_1 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_1_integral_ok :
    integralOK 360360 14 b14_1_top b14_1 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 20 s. -/
theorem b14_1_c0_ok :
    cellsOK 360360 14 ⟨1139, 2693375⟩ b14_1_top b14_1
      ⟨360100857, 999999999999⟩ b14_1_c0 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 20 s. -/
theorem b14_1_c1_ok :
    cellsOK 360360 14 ⟨4573, 8683199⟩ b14_1_top b14_1
      ⟨1139, 2693375⟩ b14_1_c1 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 20 s. -/
theorem b14_1_c2_ok :
    cellsOK 360360 14 ⟨221, 304191⟩ b14_1_top b14_1
      ⟨4573, 8683199⟩ b14_1_c2 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 20 s. -/
theorem b14_1_c3_ok :
    cellsOK 360360 14 ⟨17, 13439⟩ b14_1_top b14_1
      ⟨221, 304191⟩ b14_1_c3 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 14 s. -/
theorem b14_1_c4_ok :
    cellsOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_1_top b14_1
      ⟨17, 13439⟩ b14_1_c4 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 1 s. -/
theorem b14_2_tabs_ok :
    tablesOK 360360 14 b14_2_top b14_2 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_2_integral_ok :
    integralOK 360360 14 b14_2_top b14_2 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_2_c0_ok :
    cellsOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_2_top b14_2
      ⟨3250197653, 249999999999⟩ b14_2_c0 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 1 s. -/
theorem b14_3_tabs_ok :
    tablesOK 360360 14 b14_3_top b14_3 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_3_integral_ok :
    integralOK 360360 14 b14_3_top b14_3 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_3_c0_ok :
    cellsOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_3_top b14_3
      ⟨8346963679, 999999999999⟩ b14_3_c0 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 1 s. -/
theorem b14_4_tabs_ok :
    tablesOK 360360 14 b14_4_top b14_4 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_4_integral_ok :
    integralOK 360360 14 b14_4_top b14_4 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_4_c0_ok :
    cellsOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_4_top b14_4
      ⟨14288570383, 999999999999⟩ b14_4_c0 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 1 s. -/
theorem b14_5_tabs_ok :
    tablesOK 360360 14 b14_5_top b14_5 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_5_integral_ok :
    integralOK 360360 14 b14_5_top b14_5 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_5_c0_ok :
    cellsOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_5_top b14_5
      ⟨6617551897, 499999999999⟩ b14_5_c0 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 1 s. -/
theorem b14_6_tabs_ok :
    tablesOK 360360 14 b14_6_top b14_6 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_6_integral_ok :
    integralOK 360360 14 b14_6_top b14_6 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_6_c0_ok :
    cellsOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_6_top b14_6
      ⟨5572415281, 499999999999⟩ b14_6_c0 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 1 s. -/
theorem b14_7_tabs_ok :
    tablesOK 360360 14 b14_7_top b14_7 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_7_integral_ok :
    integralOK 360360 14 b14_7_top b14_7 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_7_c0_ok :
    cellsOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_7_top b14_7
      ⟨3315425567, 199999999999⟩ b14_7_c0 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 1 s. -/
theorem b14_8_tabs_ok :
    tablesOK 360360 14 b14_8_top b14_8 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_8_integral_ok :
    integralOK 360360 14 b14_8_top b14_8 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_8_c0_ok :
    cellsOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_8_top b14_8
      ⟨8263336221, 999999999999⟩ b14_8_c0 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 1 s. -/
theorem b14_9_tabs_ok :
    tablesOK 360360 14 b14_9_top b14_9 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_9_integral_ok :
    integralOK 360360 14 b14_9_top b14_9 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_9_c0_ok :
    cellsOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_9_top b14_9
      ⟨8091368351, 999999999999⟩ b14_9_c0 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 1 s. -/
theorem b14_10_tabs_ok :
    tablesOK 360360 14 b14_10_top b14_10 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_10_integral_ok :
    integralOK 360360 14 b14_10_top b14_10 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_10_c0_ok :
    cellsOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_10_top b14_10
      ⟨2957541311, 199999999999⟩ b14_10_c0 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 1 s. -/
theorem b14_11_tabs_ok :
    tablesOK 360360 14 b14_11_top b14_11 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_11_integral_ok :
    integralOK 360360 14 b14_11_top b14_11 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_11_c0_ok :
    cellsOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_11_top b14_11
      ⟨7827133829, 499999999999⟩ b14_11_c0 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 1 s. -/
theorem b14_12_tabs_ok :
    tablesOK 360360 14 b14_12_top b14_12 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_12_integral_ok :
    integralOK 360360 14 b14_12_top b14_12 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_12_c0_ok :
    cellsOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_12_top b14_12
      ⟨10721911589, 999999999999⟩ b14_12_c0 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 1 s. -/
theorem b14_13_tabs_ok :
    tablesOK 360360 14 b14_13_top b14_13 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_13_integral_ok :
    integralOK 360360 14 b14_13_top b14_13 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_13_c0_ok :
    cellsOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_13_top b14_13
      ⟨10521670179, 999999999999⟩ b14_13_c0 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 1 s. -/
theorem b14_14_tabs_ok :
    tablesOK 360360 14 b14_14_top b14_14 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_14_integral_ok :
    integralOK 360360 14 b14_14_top b14_14 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_14_c0_ok :
    cellsOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_14_top b14_14
      ⟨18249403949, 999999999999⟩ b14_14_c0 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 2 s. -/
theorem b14_15_tabs_ok :
    tablesOK 360360 14 b14_15_top b14_15 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_15_integral_ok :
    integralOK 360360 14 b14_15_top b14_15 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_15_c0_ok :
    cellsOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_15_top b14_15
      ⟨1636401651, 99999999999⟩ b14_15_c0 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 1 s. -/
theorem b14_16_tabs_ok :
    tablesOK 360360 14 b14_16_top b14_16 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_16_integral_ok :
    integralOK 360360 14 b14_16_top b14_16 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_16_c0_ok :
    cellsOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_16_top b14_16
      ⟨5779072639, 499999999999⟩ b14_16_c0 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 1 s. -/
theorem b14_17_tabs_ok :
    tablesOK 360360 14 b14_17_top b14_17 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_17_integral_ok :
    integralOK 360360 14 b14_17_top b14_17 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_17_c0_ok :
    cellsOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_17_top b14_17
      ⟨13047676327, 999999999999⟩ b14_17_c0 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 1 s. -/
theorem b14_18_tabs_ok :
    tablesOK 360360 14 b14_18_top b14_18 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_18_integral_ok :
    integralOK 360360 14 b14_18_top b14_18 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_18_c0_ok :
    cellsOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_18_top b14_18
      ⟨2219177153, 199999999999⟩ b14_18_c0 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 1 s. -/
theorem b14_19_tabs_ok :
    tablesOK 360360 14 b14_19_top b14_19 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_19_integral_ok :
    integralOK 360360 14 b14_19_top b14_19 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_19_c0_ok :
    cellsOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_19_top b14_19
      ⟨230162513, 12499999999⟩ b14_19_c0 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 1 s. -/
theorem b14_20_tabs_ok :
    tablesOK 360360 14 b14_20_top b14_20 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_20_integral_ok :
    integralOK 360360 14 b14_20_top b14_20 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_20_c0_ok :
    cellsOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_20_top b14_20
      ⟨5881707059, 499999999999⟩ b14_20_c0 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_21_tabs_ok :
    tablesOK 360360 14 b14_21_top b14_21 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_21_integral_ok :
    integralOK 360360 14 b14_21_top b14_21 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_21_c0_ok :
    cellsOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_21_top b14_21
      ⟨8537978169, 999999999999⟩ b14_21_c0 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 1 s. -/
theorem b14_22_tabs_ok :
    tablesOK 360360 14 b14_22_top b14_22 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_22_integral_ok :
    integralOK 360360 14 b14_22_top b14_22 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_22_c0_ok :
    cellsOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_22_top b14_22
      ⟨13835132707, 999999999999⟩ b14_22_c0 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 1 s. -/
theorem b14_23_tabs_ok :
    tablesOK 360360 14 b14_23_top b14_23 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_23_integral_ok :
    integralOK 360360 14 b14_23_top b14_23 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_23_c0_ok :
    cellsOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_23_top b14_23
      ⟨384944909, 39999999999⟩ b14_23_c0 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 2 s. -/
theorem b14_24_tabs_ok :
    tablesOK 360360 14 b14_24_top b14_24 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_24_integral_ok :
    integralOK 360360 14 b14_24_top b14_24 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_24_c0_ok :
    cellsOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_24_top b14_24
      ⟨18036965773, 999999999999⟩ b14_24_c0 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 1 s. -/
theorem b14_25_tabs_ok :
    tablesOK 360360 14 b14_25_top b14_25 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_25_integral_ok :
    integralOK 360360 14 b14_25_top b14_25 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_25_c0_ok :
    cellsOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_25_top b14_25
      ⟨3801035433, 249999999999⟩ b14_25_c0 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 1 s. -/
theorem b14_26_tabs_ok :
    tablesOK 360360 14 b14_26_top b14_26 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_26_integral_ok :
    integralOK 360360 14 b14_26_top b14_26 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_26_c0_ok :
    cellsOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_26_top b14_26
      ⟨6551908609, 499999999999⟩ b14_26_c0 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 1 s. -/
theorem b14_27_tabs_ok :
    tablesOK 360360 14 b14_27_top b14_27 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_27_integral_ok :
    integralOK 360360 14 b14_27_top b14_27 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_27_c0_ok :
    cellsOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_27_top b14_27
      ⟨4316903849, 249999999999⟩ b14_27_c0 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 2 s. -/
theorem b14_28_tabs_ok :
    tablesOK 360360 14 b14_28_top b14_28 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_28_integral_ok :
    integralOK 360360 14 b14_28_top b14_28 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_28_c0_ok :
    cellsOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_28_top b14_28
      ⟨6351027047, 499999999999⟩ b14_28_c0 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 2 s. -/
theorem b14_29_tabs_ok :
    tablesOK 360360 14 b14_29_top b14_29 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_29_integral_ok :
    integralOK 360360 14 b14_29_top b14_29 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_29_c0_ok :
    cellsOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_29_top b14_29
      ⟨9026856161, 499999999999⟩ b14_29_c0 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 1 s. -/
theorem b14_30_tabs_ok :
    tablesOK 360360 14 b14_30_top b14_30 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_30_integral_ok :
    integralOK 360360 14 b14_30_top b14_30 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_30_c0_ok :
    cellsOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_30_top b14_30
      ⟨5572415281, 499999999999⟩ b14_30_c0 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 2 s. -/
theorem b14_31_tabs_ok :
    tablesOK 360360 14 b14_31_top b14_31 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_31_integral_ok :
    integralOK 360360 14 b14_31_top b14_31 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_31_c0_ok :
    cellsOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_31_top b14_31
      ⟨18597515401, 999999999999⟩ b14_31_c0 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 1 s. -/
theorem b14_32_tabs_ok :
    tablesOK 360360 14 b14_32_top b14_32 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_32_integral_ok :
    integralOK 360360 14 b14_32_top b14_32 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_32_c0_ok :
    cellsOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_32_top b14_32
      ⟨3315425567, 199999999999⟩ b14_32_c0 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 2 s. -/
theorem b14_33_tabs_ok :
    tablesOK 360360 14 b14_33_top b14_33 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_33_integral_ok :
    integralOK 360360 14 b14_33_top b14_33 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_33_c0_ok :
    cellsOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_33_top b14_33
      ⟨19278545601, 999999999999⟩ b14_33_c0 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 1 s. -/
theorem b14_34_tabs_ok :
    tablesOK 360360 14 b14_34_top b14_34 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_34_integral_ok :
    integralOK 360360 14 b14_34_top b14_34 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_34_c0_ok :
    cellsOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_34_top b14_34
      ⟨8263336221, 999999999999⟩ b14_34_c0 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 1 s. -/
theorem b14_35_tabs_ok :
    tablesOK 360360 14 b14_35_top b14_35 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_35_integral_ok :
    integralOK 360360 14 b14_35_top b14_35 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_35_c0_ok :
    cellsOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_35_top b14_35
      ⟨2219177153, 199999999999⟩ b14_35_c0 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 1 s. -/
theorem b14_36_tabs_ok :
    tablesOK 360360 14 b14_36_top b14_36 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_36_integral_ok :
    integralOK 360360 14 b14_36_top b14_36 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_36_c0_ok :
    cellsOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_36_top b14_36
      ⟨3959369923, 249999999999⟩ b14_36_c0 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 1 s. -/
theorem b14_37_tabs_ok :
    tablesOK 360360 14 b14_37_top b14_37 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_37_integral_ok :
    integralOK 360360 14 b14_37_top b14_37 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_37_c0_ok :
    cellsOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_37_top b14_37
      ⟨10542975349, 999999999999⟩ b14_37_c0 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 1 s. -/
theorem b14_38_tabs_ok :
    tablesOK 360360 14 b14_38_top b14_38 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_38_integral_ok :
    integralOK 360360 14 b14_38_top b14_38 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_38_c0_ok :
    cellsOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_38_top b14_38
      ⟨17495474151, 999999999999⟩ b14_38_c0 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 1 s. -/
theorem b14_39_tabs_ok :
    tablesOK 360360 14 b14_39_top b14_39 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_39_integral_ok :
    integralOK 360360 14 b14_39_top b14_39 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_39_c0_ok :
    cellsOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_39_top b14_39
      ⟨13911982323, 999999999999⟩ b14_39_c0 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 3 s. -/
theorem b14_40_tabs_ok :
    tablesOK 360360 14 b14_40_top b14_40 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_40_integral_ok :
    integralOK 360360 14 b14_40_top b14_40 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_40_c0_ok :
    cellsOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_40_top b14_40
      ⟨9886773267, 499999999999⟩ b14_40_c0 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 1 s. -/
theorem b14_41_tabs_ok :
    tablesOK 360360 14 b14_41_top b14_41 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_41_integral_ok :
    integralOK 360360 14 b14_41_top b14_41 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_41_c0_ok :
    cellsOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_41_top b14_41
      ⟨10521670179, 999999999999⟩ b14_41_c0 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 1 s. -/
theorem b14_42_tabs_ok :
    tablesOK 360360 14 b14_42_top b14_42 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_42_integral_ok :
    integralOK 360360 14 b14_42_top b14_42 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_42_c0_ok :
    cellsOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_42_top b14_42
      ⟨15120975523, 999999999999⟩ b14_42_c0 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 2 s. -/
theorem b14_43_tabs_ok :
    tablesOK 360360 14 b14_43_top b14_43 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_43_integral_ok :
    integralOK 360360 14 b14_43_top b14_43 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_43_c0_ok :
    cellsOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_43_top b14_43
      ⟨1207818263, 62499999999⟩ b14_43_c0 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 1 s. -/
theorem b14_44_tabs_ok :
    tablesOK 360360 14 b14_44_top b14_44 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_44_integral_ok :
    integralOK 360360 14 b14_44_top b14_44 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_44_c0_ok :
    cellsOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_44_top b14_44
      ⟨3192799619, 199999999999⟩ b14_44_c0 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 1 s. -/
theorem b14_45_tabs_ok :
    tablesOK 360360 14 b14_45_top b14_45 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_45_integral_ok :
    integralOK 360360 14 b14_45_top b14_45 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_45_c0_ok :
    cellsOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_45_top b14_45
      ⟨18249403949, 999999999999⟩ b14_45_c0 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 1 s. -/
theorem b14_46_tabs_ok :
    tablesOK 360360 14 b14_46_top b14_46 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_46_integral_ok :
    integralOK 360360 14 b14_46_top b14_46 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_46_c0_ok :
    cellsOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_46_top b14_46
      ⟨7781820219, 999999999999⟩ b14_46_c0 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 1 s. -/
theorem b14_47_tabs_ok :
    tablesOK 360360 14 b14_47_top b14_47 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_47_integral_ok :
    integralOK 360360 14 b14_47_top b14_47 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_47_c0_ok :
    cellsOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_47_top b14_47
      ⟨17527759881, 999999999999⟩ b14_47_c0 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 1 s. -/
theorem b14_48_tabs_ok :
    tablesOK 360360 14 b14_48_top b14_48 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_48_integral_ok :
    integralOK 360360 14 b14_48_top b14_48 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_48_c0_ok :
    cellsOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_48_top b14_48
      ⟨10851331583, 999999999999⟩ b14_48_c0 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 1 s. -/
theorem b14_49_tabs_ok :
    tablesOK 360360 14 b14_49_top b14_49 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_49_integral_ok :
    integralOK 360360 14 b14_49_top b14_49 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_49_c0_ok :
    cellsOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_49_top b14_49
      ⟨11155877099, 999999999999⟩ b14_49_c0 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 2 s. -/
theorem b14_50_tabs_ok :
    tablesOK 360360 14 b14_50_top b14_50 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_50_integral_ok :
    integralOK 360360 14 b14_50_top b14_50 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_50_c0_ok :
    cellsOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_50_top b14_50
      ⟨18645203533, 999999999999⟩ b14_50_c0 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 2 s. -/
theorem b14_51_tabs_ok :
    tablesOK 360360 14 b14_51_top b14_51 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_51_integral_ok :
    integralOK 360360 14 b14_51_top b14_51 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_51_c0_ok :
    cellsOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_51_top b14_51
      ⟨8606340991, 499999999999⟩ b14_51_c0 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 1 s. -/
theorem b14_52_tabs_ok :
    tablesOK 360360 14 b14_52_top b14_52 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_52_integral_ok :
    integralOK 360360 14 b14_52_top b14_52 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_52_c0_ok :
    cellsOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_52_top b14_52
      ⟨15391848567, 999999999999⟩ b14_52_c0 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 3 s. -/
theorem b14_53_tabs_ok :
    tablesOK 360360 14 b14_53_top b14_53 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_53_integral_ok :
    integralOK 360360 14 b14_53_top b14_53 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_53_c0_ok :
    cellsOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_53_top b14_53
      ⟨19466255639, 999999999999⟩ b14_53_c0 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 1 s. -/
theorem b14_54_tabs_ok :
    tablesOK 360360 14 b14_54_top b14_54 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_54_integral_ok :
    integralOK 360360 14 b14_54_top b14_54 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_54_c0_ok :
    cellsOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_54_top b14_54
      ⟨230162513, 12499999999⟩ b14_54_c0 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 1 s. -/
theorem b14_55_tabs_ok :
    tablesOK 360360 14 b14_55_top b14_55 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_55_integral_ok :
    integralOK 360360 14 b14_55_top b14_55 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_55_c0_ok :
    cellsOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_55_top b14_55
      ⟨3315425567, 199999999999⟩ b14_55_c0 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 1 s. -/
theorem b14_56_tabs_ok :
    tablesOK 360360 14 b14_56_top b14_56 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_56_integral_ok :
    integralOK 360360 14 b14_56_top b14_56 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_56_c0_ok :
    cellsOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_56_top b14_56
      ⟨5881707059, 499999999999⟩ b14_56_c0 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 2 s. -/
theorem b14_57_tabs_ok :
    tablesOK 360360 14 b14_57_top b14_57 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_57_integral_ok :
    integralOK 360360 14 b14_57_top b14_57 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_57_c0_ok :
    cellsOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_57_top b14_57
      ⟨17999708413, 999999999999⟩ b14_57_c0 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 1 s. -/
theorem b14_58_tabs_ok :
    tablesOK 360360 14 b14_58_top b14_58 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_58_integral_ok :
    integralOK 360360 14 b14_58_top b14_58 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_58_c0_ok :
    cellsOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_58_top b14_58
      ⟨8263336221, 999999999999⟩ b14_58_c0 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 1 s. -/
theorem b14_59_tabs_ok :
    tablesOK 360360 14 b14_59_top b14_59 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_59_integral_ok :
    integralOK 360360 14 b14_59_top b14_59 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_59_c0_ok :
    cellsOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_59_top b14_59
      ⟨3027401749, 249999999999⟩ b14_59_c0 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 1 s. -/
theorem b14_60_tabs_ok :
    tablesOK 360360 14 b14_60_top b14_60 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_60_integral_ok :
    integralOK 360360 14 b14_60_top b14_60 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_60_c0_ok :
    cellsOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_60_top b14_60
      ⟨1808807893, 124999999999⟩ b14_60_c0 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 1 s. -/
theorem b14_61_tabs_ok :
    tablesOK 360360 14 b14_61_top b14_61 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_61_integral_ok :
    integralOK 360360 14 b14_61_top b14_61 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_61_c0_ok :
    cellsOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_61_top b14_61
      ⟨7917666317, 499999999999⟩ b14_61_c0 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 3 s. -/
theorem b14_62_tabs_ok :
    tablesOK 360360 14 b14_62_top b14_62 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_62_integral_ok :
    integralOK 360360 14 b14_62_top b14_62 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_62_c0_ok :
    cellsOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_62_top b14_62
      ⟨4989145849, 249999999999⟩ b14_62_c0 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 1 s. -/
theorem b14_63_tabs_ok :
    tablesOK 360360 14 b14_63_top b14_63 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_63_integral_ok :
    integralOK 360360 14 b14_63_top b14_63 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_63_c0_ok :
    cellsOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_63_top b14_63
      ⟨11593664063, 999999999999⟩ b14_63_c0 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 2 s. -/
theorem b14_64_tabs_ok :
    tablesOK 360360 14 b14_64_top b14_64 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_64_integral_ok :
    integralOK 360360 14 b14_64_top b14_64 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_64_c0_ok :
    cellsOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_64_top b14_64
      ⟨4237623299, 249999999999⟩ b14_64_c0 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 1 s. -/
theorem b14_65_tabs_ok :
    tablesOK 360360 14 b14_65_top b14_65 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_65_integral_ok :
    integralOK 360360 14 b14_65_top b14_65 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_65_c0_ok :
    cellsOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_65_top b14_65
      ⟨1495461857, 99999999999⟩ b14_65_c0 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 1 s. -/
theorem b14_66_tabs_ok :
    tablesOK 360360 14 b14_66_top b14_66 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_66_integral_ok :
    integralOK 360360 14 b14_66_top b14_66 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_66_c0_ok :
    cellsOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_66_top b14_66
      ⟨1470235763, 99999999999⟩ b14_66_c0 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 1 s. -/
theorem b14_67_tabs_ok :
    tablesOK 360360 14 b14_67_top b14_67 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_67_integral_ok :
    integralOK 360360 14 b14_67_top b14_67 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_67_c0_ok :
    cellsOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_67_top b14_67
      ⟨6551908609, 499999999999⟩ b14_67_c0 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 1 s. -/
theorem b14_68_tabs_ok :
    tablesOK 360360 14 b14_68_top b14_68 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_68_integral_ok :
    integralOK 360360 14 b14_68_top b14_68 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_68_c0_ok :
    cellsOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_68_top b14_68
      ⟨3524966333, 249999999999⟩ b14_68_c0 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 1 s. -/
theorem b14_69_tabs_ok :
    tablesOK 360360 14 b14_69_top b14_69 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_69_integral_ok :
    integralOK 360360 14 b14_69_top b14_69 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_69_c0_ok :
    cellsOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_69_top b14_69
      ⟨4316903849, 249999999999⟩ b14_69_c0 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 1 s. -/
theorem b14_70_tabs_ok :
    tablesOK 360360 14 b14_70_top b14_70 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_70_integral_ok :
    integralOK 360360 14 b14_70_top b14_70 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_70_c0_ok :
    cellsOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_70_top b14_70
      ⟨4102346043, 499999999999⟩ b14_70_c0 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 3 s. -/
theorem b14_71_tabs_ok :
    tablesOK 360360 14 b14_71_top b14_71 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_71_integral_ok :
    integralOK 360360 14 b14_71_top b14_71 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_71_c0_ok :
    cellsOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_71_top b14_71
      ⟨1003035027, 49999999999⟩ b14_71_c0 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 1 s. -/
theorem b14_72_tabs_ok :
    tablesOK 360360 14 b14_72_top b14_72 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_72_integral_ok :
    integralOK 360360 14 b14_72_top b14_72 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_72_c0_ok :
    cellsOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_72_top b14_72
      ⟨3009109123, 199999999999⟩ b14_72_c0 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 1 s. -/
theorem b14_73_tabs_ok :
    tablesOK 360360 14 b14_73_top b14_73 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_73_integral_ok :
    integralOK 360360 14 b14_73_top b14_73 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_73_c0_ok :
    cellsOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_73_top b14_73
      ⟨18249403949, 999999999999⟩ b14_73_c0 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 2 s. -/
theorem b14_74_tabs_ok :
    tablesOK 360360 14 b14_74_top b14_74 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_74_integral_ok :
    integralOK 360360 14 b14_74_top b14_74 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_74_c0_ok :
    cellsOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_74_top b14_74
      ⟨19762972249, 999999999999⟩ b14_74_c0 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 1 s. -/
theorem b14_75_tabs_ok :
    tablesOK 360360 14 b14_75_top b14_75 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_75_integral_ok :
    integralOK 360360 14 b14_75_top b14_75 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_75_c0_ok :
    cellsOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_75_top b14_75
      ⟨3315425567, 199999999999⟩ b14_75_c0 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 1 s. -/
theorem b14_76_tabs_ok :
    tablesOK 360360 14 b14_76_top b14_76 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_76_integral_ok :
    integralOK 360360 14 b14_76_top b14_76 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_76_c0_ok :
    cellsOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_76_top b14_76
      ⟨18362160907, 999999999999⟩ b14_76_c0 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 2 s. -/
theorem b14_77_tabs_ok :
    tablesOK 360360 14 b14_77_top b14_77 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_77_integral_ok :
    integralOK 360360 14 b14_77_top b14_77 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_77_c0_ok :
    cellsOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_77_top b14_77
      ⟨19278545601, 999999999999⟩ b14_77_c0 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 1 s. -/
theorem b14_78_tabs_ok :
    tablesOK 360360 14 b14_78_top b14_78 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_78_integral_ok :
    integralOK 360360 14 b14_78_top b14_78 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_78_c0_ok :
    cellsOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_78_top b14_78
      ⟨8144961771, 499999999999⟩ b14_78_c0 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 1 s. -/
theorem b14_79_tabs_ok :
    tablesOK 360360 14 b14_79_top b14_79 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_79_integral_ok :
    integralOK 360360 14 b14_79_top b14_79 = true := by
  decide +kernel

/-- A kernel check of band 14, estimated 0 s. -/
theorem b14_79_c0_ok :
    cellsOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_79_top b14_79
      ⟨330628293, 49999999999⟩ b14_79_c0 = true := by
  decide +kernel

end Erdos361.Certificates.BandsCoupled
