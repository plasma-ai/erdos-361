module

public import Erdos361.Certificates.BandsCoupled.BranchSound
public import Erdos361.Certificates.BandsCoupled.Band13Check0
public import Erdos361.Certificates.BandsCoupled.Band13Check1
public import Erdos361.Certificates.BandsCoupled.Band13Check2
public import Erdos361.Certificates.BandsCoupled.Band13Check3

/-! # The coupled certificate of band 13 -/

@[expose] public section

namespace Erdos361.Certificates.BandsCoupled

/-- Branch `b13_0` passes up to the trim. -/
theorem b13_0_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_0_top b13_0 = true :=
  branchOK_of_parts b13_0_tabs_ok
    rfl
    b13_0_integral_ok
    b13_0_c0_ok

/-- Branch `b13_1` passes up to the trim. -/
theorem b13_1_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_1_top b13_1 = true :=
  branchOK_of_parts b13_1_tabs_ok
    rfl
    b13_1_integral_ok
    (cellsOK_append (mid := ⟨158, 245734⟩) b13_1_c0_ok rfl
      (cellsOK_append (mid := ⟨31, 28174⟩) b13_1_c1_ok rfl
      b13_1_c2_ok))

/-- Branch `b13_2` passes up to the trim. -/
theorem b13_2_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_2_top b13_2 = true :=
  branchOK_of_parts b13_2_tabs_ok
    rfl
    b13_2_integral_ok
    b13_2_c0_ok

/-- Branch `b13_3` passes up to the trim. -/
theorem b13_3_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_3_top b13_3 = true :=
  branchOK_of_parts b13_3_tabs_ok
    rfl
    b13_3_integral_ok
    b13_3_c0_ok

/-- Branch `b13_4` passes up to the trim. -/
theorem b13_4_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_4_top b13_4 = true :=
  branchOK_of_parts b13_4_tabs_ok
    rfl
    b13_4_integral_ok
    b13_4_c0_ok

/-- Branch `b13_5` passes up to the trim. -/
theorem b13_5_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_5_top b13_5 = true :=
  branchOK_of_parts b13_5_tabs_ok
    rfl
    b13_5_integral_ok
    b13_5_c0_ok

/-- Branch `b13_6` passes up to the trim. -/
theorem b13_6_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_6_top b13_6 = true :=
  branchOK_of_parts b13_6_tabs_ok
    rfl
    b13_6_integral_ok
    b13_6_c0_ok

/-- Branch `b13_7` passes up to the trim. -/
theorem b13_7_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_7_top b13_7 = true :=
  branchOK_of_parts b13_7_tabs_ok
    rfl
    b13_7_integral_ok
    b13_7_c0_ok

/-- Branch `b13_8` passes up to the trim. -/
theorem b13_8_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_8_top b13_8 = true :=
  branchOK_of_parts b13_8_tabs_ok
    rfl
    b13_8_integral_ok
    b13_8_c0_ok

/-- Branch `b13_9` passes up to the trim. -/
theorem b13_9_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_9_top b13_9 = true :=
  branchOK_of_parts b13_9_tabs_ok
    rfl
    b13_9_integral_ok
    b13_9_c0_ok

/-- Branch `b13_10` passes up to the trim. -/
theorem b13_10_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_10_top b13_10 = true :=
  branchOK_of_parts b13_10_tabs_ok
    rfl
    b13_10_integral_ok
    b13_10_c0_ok

/-- Branch `b13_11` passes up to the trim. -/
theorem b13_11_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_11_top b13_11 = true :=
  branchOK_of_parts b13_11_tabs_ok
    rfl
    b13_11_integral_ok
    b13_11_c0_ok

/-- Branch `b13_12` passes up to the trim. -/
theorem b13_12_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_12_top b13_12 = true :=
  branchOK_of_parts b13_12_tabs_ok
    rfl
    b13_12_integral_ok
    b13_12_c0_ok

/-- Branch `b13_13` passes up to the trim. -/
theorem b13_13_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_13_top b13_13 = true :=
  branchOK_of_parts b13_13_tabs_ok
    rfl
    b13_13_integral_ok
    b13_13_c0_ok

/-- Branch `b13_14` passes up to the trim. -/
theorem b13_14_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_14_top b13_14 = true :=
  branchOK_of_parts b13_14_tabs_ok
    rfl
    b13_14_integral_ok
    b13_14_c0_ok

/-- Branch `b13_15` passes up to the trim. -/
theorem b13_15_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_15_top b13_15 = true :=
  branchOK_of_parts b13_15_tabs_ok
    rfl
    b13_15_integral_ok
    b13_15_c0_ok

/-- Branch `b13_16` passes up to the trim. -/
theorem b13_16_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_16_top b13_16 = true :=
  branchOK_of_parts b13_16_tabs_ok
    rfl
    b13_16_integral_ok
    b13_16_c0_ok

/-- Branch `b13_17` passes up to the trim. -/
theorem b13_17_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_17_top b13_17 = true :=
  branchOK_of_parts b13_17_tabs_ok
    rfl
    b13_17_integral_ok
    b13_17_c0_ok

/-- Branch `b13_18` passes up to the trim. -/
theorem b13_18_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_18_top b13_18 = true :=
  branchOK_of_parts b13_18_tabs_ok
    rfl
    b13_18_integral_ok
    b13_18_c0_ok

/-- Branch `b13_19` passes up to the trim. -/
theorem b13_19_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_19_top b13_19 = true :=
  branchOK_of_parts b13_19_tabs_ok
    rfl
    b13_19_integral_ok
    b13_19_c0_ok

/-- Branch `b13_20` passes up to the trim. -/
theorem b13_20_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_20_top b13_20 = true :=
  branchOK_of_parts b13_20_tabs_ok
    rfl
    b13_20_integral_ok
    b13_20_c0_ok

/-- Branch `b13_21` passes up to the trim. -/
theorem b13_21_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_21_top b13_21 = true :=
  branchOK_of_parts b13_21_tabs_ok
    rfl
    b13_21_integral_ok
    b13_21_c0_ok

/-- Branch `b13_22` passes up to the trim. -/
theorem b13_22_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_22_top b13_22 = true :=
  branchOK_of_parts b13_22_tabs_ok
    rfl
    b13_22_integral_ok
    b13_22_c0_ok

/-- Branch `b13_23` passes up to the trim. -/
theorem b13_23_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_23_top b13_23 = true :=
  branchOK_of_parts b13_23_tabs_ok
    rfl
    b13_23_integral_ok
    b13_23_c0_ok

/-- Branch `b13_24` passes up to the trim. -/
theorem b13_24_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_24_top b13_24 = true :=
  branchOK_of_parts b13_24_tabs_ok
    rfl
    b13_24_integral_ok
    b13_24_c0_ok

/-- Branch `b13_25` passes up to the trim. -/
theorem b13_25_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_25_top b13_25 = true :=
  branchOK_of_parts b13_25_tabs_ok
    rfl
    b13_25_integral_ok
    b13_25_c0_ok

/-- Branch `b13_26` passes up to the trim. -/
theorem b13_26_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_26_top b13_26 = true :=
  branchOK_of_parts b13_26_tabs_ok
    rfl
    b13_26_integral_ok
    b13_26_c0_ok

/-- Branch `b13_27` passes up to the trim. -/
theorem b13_27_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_27_top b13_27 = true :=
  branchOK_of_parts b13_27_tabs_ok
    rfl
    b13_27_integral_ok
    b13_27_c0_ok

/-- Branch `b13_28` passes up to the trim. -/
theorem b13_28_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_28_top b13_28 = true :=
  branchOK_of_parts b13_28_tabs_ok
    rfl
    b13_28_integral_ok
    b13_28_c0_ok

/-- Branch `b13_29` passes up to the trim. -/
theorem b13_29_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_29_top b13_29 = true :=
  branchOK_of_parts b13_29_tabs_ok
    rfl
    b13_29_integral_ok
    b13_29_c0_ok

/-- Branch `b13_30` passes up to the trim. -/
theorem b13_30_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_30_top b13_30 = true :=
  branchOK_of_parts b13_30_tabs_ok
    rfl
    b13_30_integral_ok
    b13_30_c0_ok

/-- Branch `b13_31` passes up to the trim. -/
theorem b13_31_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_31_top b13_31 = true :=
  branchOK_of_parts b13_31_tabs_ok
    rfl
    b13_31_integral_ok
    b13_31_c0_ok

/-- Branch `b13_32` passes up to the trim. -/
theorem b13_32_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_32_top b13_32 = true :=
  branchOK_of_parts b13_32_tabs_ok
    rfl
    b13_32_integral_ok
    b13_32_c0_ok

/-- Branch `b13_33` passes up to the trim. -/
theorem b13_33_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_33_top b13_33 = true :=
  branchOK_of_parts b13_33_tabs_ok
    rfl
    b13_33_integral_ok
    b13_33_c0_ok

/-- Branch `b13_34` passes up to the trim. -/
theorem b13_34_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_34_top b13_34 = true :=
  branchOK_of_parts b13_34_tabs_ok
    rfl
    b13_34_integral_ok
    b13_34_c0_ok

/-- Branch `b13_35` passes up to the trim. -/
theorem b13_35_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_35_top b13_35 = true :=
  branchOK_of_parts b13_35_tabs_ok
    rfl
    b13_35_integral_ok
    b13_35_c0_ok

/-- Branch `b13_36` passes up to the trim. -/
theorem b13_36_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_36_top b13_36 = true :=
  branchOK_of_parts b13_36_tabs_ok
    rfl
    b13_36_integral_ok
    b13_36_c0_ok

/-- Branch `b13_37` passes up to the trim. -/
theorem b13_37_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_37_top b13_37 = true :=
  branchOK_of_parts b13_37_tabs_ok
    rfl
    b13_37_integral_ok
    b13_37_c0_ok

/-- Branch `b13_38` passes up to the trim. -/
theorem b13_38_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_38_top b13_38 = true :=
  branchOK_of_parts b13_38_tabs_ok
    rfl
    b13_38_integral_ok
    b13_38_c0_ok

/-- Branch `b13_39` passes up to the trim. -/
theorem b13_39_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_39_top b13_39 = true :=
  branchOK_of_parts b13_39_tabs_ok
    rfl
    b13_39_integral_ok
    b13_39_c0_ok

/-- Branch `b13_40` passes up to the trim. -/
theorem b13_40_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_40_top b13_40 = true :=
  branchOK_of_parts b13_40_tabs_ok
    rfl
    b13_40_integral_ok
    b13_40_c0_ok

/-- Branch `b13_41` passes up to the trim. -/
theorem b13_41_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_41_top b13_41 = true :=
  branchOK_of_parts b13_41_tabs_ok
    rfl
    b13_41_integral_ok
    b13_41_c0_ok

/-- Branch `b13_42` passes up to the trim. -/
theorem b13_42_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_42_top b13_42 = true :=
  branchOK_of_parts b13_42_tabs_ok
    rfl
    b13_42_integral_ok
    b13_42_c0_ok

/-- Branch `b13_43` passes up to the trim. -/
theorem b13_43_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_43_top b13_43 = true :=
  branchOK_of_parts b13_43_tabs_ok
    rfl
    b13_43_integral_ok
    b13_43_c0_ok

/-- Branch `b13_44` passes up to the trim. -/
theorem b13_44_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_44_top b13_44 = true :=
  branchOK_of_parts b13_44_tabs_ok
    rfl
    b13_44_integral_ok
    b13_44_c0_ok

/-- Branch `b13_45` passes up to the trim. -/
theorem b13_45_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_45_top b13_45 = true :=
  branchOK_of_parts b13_45_tabs_ok
    rfl
    b13_45_integral_ok
    b13_45_c0_ok

/-- Branch `b13_46` passes up to the trim. -/
theorem b13_46_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_46_top b13_46 = true :=
  branchOK_of_parts b13_46_tabs_ok
    rfl
    b13_46_integral_ok
    b13_46_c0_ok

/-- Branch `b13_47` passes up to the trim. -/
theorem b13_47_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_47_top b13_47 = true :=
  branchOK_of_parts b13_47_tabs_ok
    rfl
    b13_47_integral_ok
    b13_47_c0_ok

/-- Branch `b13_48` passes up to the trim. -/
theorem b13_48_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_48_top b13_48 = true :=
  branchOK_of_parts b13_48_tabs_ok
    rfl
    b13_48_integral_ok
    b13_48_c0_ok

/-- Branch `b13_49` passes up to the trim. -/
theorem b13_49_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_49_top b13_49 = true :=
  branchOK_of_parts b13_49_tabs_ok
    rfl
    b13_49_integral_ok
    b13_49_c0_ok

/-- Branch `b13_50` passes up to the trim. -/
theorem b13_50_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_50_top b13_50 = true :=
  branchOK_of_parts b13_50_tabs_ok
    rfl
    b13_50_integral_ok
    b13_50_c0_ok

/-- Branch `b13_51` passes up to the trim. -/
theorem b13_51_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_51_top b13_51 = true :=
  branchOK_of_parts b13_51_tabs_ok
    rfl
    b13_51_integral_ok
    b13_51_c0_ok

/-- Branch `b13_52` passes up to the trim. -/
theorem b13_52_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_52_top b13_52 = true :=
  branchOK_of_parts b13_52_tabs_ok
    rfl
    b13_52_integral_ok
    b13_52_c0_ok

/-- Branch `b13_53` passes up to the trim. -/
theorem b13_53_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_53_top b13_53 = true :=
  branchOK_of_parts b13_53_tabs_ok
    rfl
    b13_53_integral_ok
    b13_53_c0_ok

/-- Branch `b13_54` passes up to the trim. -/
theorem b13_54_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_54_top b13_54 = true :=
  branchOK_of_parts b13_54_tabs_ok
    rfl
    b13_54_integral_ok
    b13_54_c0_ok

/-- Branch `b13_55` passes up to the trim. -/
theorem b13_55_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_55_top b13_55 = true :=
  branchOK_of_parts b13_55_tabs_ok
    rfl
    b13_55_integral_ok
    b13_55_c0_ok

/-- Branch `b13_56` passes up to the trim. -/
theorem b13_56_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_56_top b13_56 = true :=
  branchOK_of_parts b13_56_tabs_ok
    rfl
    b13_56_integral_ok
    b13_56_c0_ok

/-- Branch `b13_57` passes up to the trim. -/
theorem b13_57_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_57_top b13_57 = true :=
  branchOK_of_parts b13_57_tabs_ok
    rfl
    b13_57_integral_ok
    b13_57_c0_ok

/-- Branch `b13_58` passes up to the trim. -/
theorem b13_58_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_58_top b13_58 = true :=
  branchOK_of_parts b13_58_tabs_ok
    rfl
    b13_58_integral_ok
    b13_58_c0_ok

/-- Branch `b13_59` passes up to the trim. -/
theorem b13_59_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_59_top b13_59 = true :=
  branchOK_of_parts b13_59_tabs_ok
    rfl
    b13_59_integral_ok
    b13_59_c0_ok

/-- Branch `b13_60` passes up to the trim. -/
theorem b13_60_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_60_top b13_60 = true :=
  branchOK_of_parts b13_60_tabs_ok
    rfl
    b13_60_integral_ok
    b13_60_c0_ok

/-- Branch `b13_61` passes up to the trim. -/
theorem b13_61_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_61_top b13_61 = true :=
  branchOK_of_parts b13_61_tabs_ok
    rfl
    b13_61_integral_ok
    b13_61_c0_ok

/-- Branch `b13_62` passes up to the trim. -/
theorem b13_62_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_62_top b13_62 = true :=
  branchOK_of_parts b13_62_tabs_ok
    rfl
    b13_62_integral_ok
    b13_62_c0_ok

/-- Branch `b13_63` passes up to the trim. -/
theorem b13_63_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_63_top b13_63 = true :=
  branchOK_of_parts b13_63_tabs_ok
    rfl
    b13_63_integral_ok
    b13_63_c0_ok

/-- Branch `b13_64` passes up to the trim. -/
theorem b13_64_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_64_top b13_64 = true :=
  branchOK_of_parts b13_64_tabs_ok
    rfl
    b13_64_integral_ok
    b13_64_c0_ok

/-- Branch `b13_65` passes up to the trim. -/
theorem b13_65_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_65_top b13_65 = true :=
  branchOK_of_parts b13_65_tabs_ok
    rfl
    b13_65_integral_ok
    b13_65_c0_ok

/-- Branch `b13_66` passes up to the trim. -/
theorem b13_66_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_66_top b13_66 = true :=
  branchOK_of_parts b13_66_tabs_ok
    rfl
    b13_66_integral_ok
    b13_66_c0_ok

/-- Branch `b13_67` passes up to the trim. -/
theorem b13_67_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_67_top b13_67 = true :=
  branchOK_of_parts b13_67_tabs_ok
    rfl
    b13_67_integral_ok
    b13_67_c0_ok

/-- Branch `b13_68` passes up to the trim. -/
theorem b13_68_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_68_top b13_68 = true :=
  branchOK_of_parts b13_68_tabs_ok
    rfl
    b13_68_integral_ok
    b13_68_c0_ok

/-- Branch `b13_69` passes up to the trim. -/
theorem b13_69_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_69_top b13_69 = true :=
  branchOK_of_parts b13_69_tabs_ok
    rfl
    b13_69_integral_ok
    b13_69_c0_ok

/-- Branch `b13_70` passes up to the trim. -/
theorem b13_70_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_70_top b13_70 = true :=
  branchOK_of_parts b13_70_tabs_ok
    rfl
    b13_70_integral_ok
    b13_70_c0_ok

/-- Branch `b13_71` passes up to the trim. -/
theorem b13_71_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_71_top b13_71 = true :=
  branchOK_of_parts b13_71_tabs_ok
    rfl
    b13_71_integral_ok
    b13_71_c0_ok

/-- Branch `b13_72` passes up to the trim. -/
theorem b13_72_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_72_top b13_72 = true :=
  branchOK_of_parts b13_72_tabs_ok
    rfl
    b13_72_integral_ok
    b13_72_c0_ok

/-- Branch `b13_73` passes up to the trim. -/
theorem b13_73_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_73_top b13_73 = true :=
  branchOK_of_parts b13_73_tabs_ok
    rfl
    b13_73_integral_ok
    b13_73_c0_ok

/-- Branch `b13_74` passes up to the trim. -/
theorem b13_74_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_74_top b13_74 = true :=
  branchOK_of_parts b13_74_tabs_ok
    rfl
    b13_74_integral_ok
    b13_74_c0_ok

/-- Branch `b13_75` passes up to the trim. -/
theorem b13_75_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_75_top b13_75 = true :=
  branchOK_of_parts b13_75_tabs_ok
    rfl
    b13_75_integral_ok
    b13_75_c0_ok

/-- Branch `b13_76` passes up to the trim. -/
theorem b13_76_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_76_top b13_76 = true :=
  branchOK_of_parts b13_76_tabs_ok
    rfl
    b13_76_integral_ok
    b13_76_c0_ok

/-- Branch `b13_77` passes up to the trim. -/
theorem b13_77_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_77_top b13_77 = true :=
  branchOK_of_parts b13_77_tabs_ok
    rfl
    b13_77_integral_ok
    b13_77_c0_ok

/-- Branch `b13_78` passes up to the trim. -/
theorem b13_78_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_78_top b13_78 = true :=
  branchOK_of_parts b13_78_tabs_ok
    rfl
    b13_78_integral_ok
    b13_78_c0_ok

/-- Branch `b13_79` passes up to the trim. -/
theorem b13_79_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_79_top b13_79 = true :=
  branchOK_of_parts b13_79_tabs_ok
    rfl
    b13_79_integral_ok
    b13_79_c0_ok

/-- Branch `b13_80` passes up to the trim. -/
theorem b13_80_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_80_top b13_80 = true :=
  branchOK_of_parts b13_80_tabs_ok
    rfl
    b13_80_integral_ok
    b13_80_c0_ok

/-- Branch `b13_81` passes up to the trim. -/
theorem b13_81_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_81_top b13_81 = true :=
  branchOK_of_parts b13_81_tabs_ok
    rfl
    b13_81_integral_ok
    b13_81_c0_ok

/-- Branch `b13_82` passes up to the trim. -/
theorem b13_82_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_82_top b13_82 = true :=
  branchOK_of_parts b13_82_tabs_ok
    rfl
    b13_82_integral_ok
    b13_82_c0_ok

/-- Branch `b13_83` passes up to the trim. -/
theorem b13_83_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_83_top b13_83 = true :=
  branchOK_of_parts b13_83_tabs_ok
    rfl
    b13_83_integral_ok
    b13_83_c0_ok

/-- Branch `b13_84` passes up to the trim. -/
theorem b13_84_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_84_top b13_84 = true :=
  branchOK_of_parts b13_84_tabs_ok
    rfl
    b13_84_integral_ok
    b13_84_c0_ok

/-- Branch `b13_85` passes up to the trim. -/
theorem b13_85_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_85_top b13_85 = true :=
  branchOK_of_parts b13_85_tabs_ok
    rfl
    b13_85_integral_ok
    b13_85_c0_ok

/-- Branch `b13_86` passes up to the trim. -/
theorem b13_86_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_86_top b13_86 = true :=
  branchOK_of_parts b13_86_tabs_ok
    rfl
    b13_86_integral_ok
    b13_86_c0_ok

/-- Branch `b13_87` passes up to the trim. -/
theorem b13_87_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_87_top b13_87 = true :=
  branchOK_of_parts b13_87_tabs_ok
    rfl
    b13_87_integral_ok
    b13_87_c0_ok

/-- Branch `b13_88` passes up to the trim. -/
theorem b13_88_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_88_top b13_88 = true :=
  branchOK_of_parts b13_88_tabs_ok
    rfl
    b13_88_integral_ok
    b13_88_c0_ok

/-- Branch `b13_89` passes up to the trim. -/
theorem b13_89_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_89_top b13_89 = true :=
  branchOK_of_parts b13_89_tabs_ok
    rfl
    b13_89_integral_ok
    b13_89_c0_ok

/-- Branch `b13_90` passes up to the trim. -/
theorem b13_90_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_90_top b13_90 = true :=
  branchOK_of_parts b13_90_tabs_ok
    rfl
    b13_90_integral_ok
    b13_90_c0_ok

/-- Branch `b13_91` passes up to the trim. -/
theorem b13_91_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_91_top b13_91 = true :=
  branchOK_of_parts b13_91_tabs_ok
    rfl
    b13_91_integral_ok
    b13_91_c0_ok

/-- Branch `b13_92` passes up to the trim. -/
theorem b13_92_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_92_top b13_92 = true :=
  branchOK_of_parts b13_92_tabs_ok
    rfl
    b13_92_integral_ok
    b13_92_c0_ok

/-- Branch `b13_93` passes up to the trim. -/
theorem b13_93_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_93_top b13_93 = true :=
  branchOK_of_parts b13_93_tabs_ok
    rfl
    b13_93_integral_ok
    b13_93_c0_ok

/-- Branch `b13_94` passes up to the trim. -/
theorem b13_94_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_94_top b13_94 = true :=
  branchOK_of_parts b13_94_tabs_ok
    rfl
    b13_94_integral_ok
    b13_94_c0_ok

/-- Branch `b13_95` passes up to the trim. -/
theorem b13_95_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_95_top b13_95 = true :=
  branchOK_of_parts b13_95_tabs_ok
    rfl
    b13_95_integral_ok
    b13_95_c0_ok

/-- Branch `b13_96` passes up to the trim. -/
theorem b13_96_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_96_top b13_96 = true :=
  branchOK_of_parts b13_96_tabs_ok
    rfl
    b13_96_integral_ok
    b13_96_c0_ok

/-- Branch `b13_97` passes up to the trim. -/
theorem b13_97_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_97_top b13_97 = true :=
  branchOK_of_parts b13_97_tabs_ok
    rfl
    b13_97_integral_ok
    b13_97_c0_ok

/-- Branch `b13_98` passes up to the trim. -/
theorem b13_98_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_98_top b13_98 = true :=
  branchOK_of_parts b13_98_tabs_ok
    rfl
    b13_98_integral_ok
    b13_98_c0_ok

/-- Branch `b13_99` passes up to the trim. -/
theorem b13_99_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_99_top b13_99 = true :=
  branchOK_of_parts b13_99_tabs_ok
    rfl
    b13_99_integral_ok
    b13_99_c0_ok

/-- Branch `b13_100` passes up to the trim. -/
theorem b13_100_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_100_top b13_100 = true :=
  branchOK_of_parts b13_100_tabs_ok
    rfl
    b13_100_integral_ok
    b13_100_c0_ok

/-- Branch `b13_101` passes up to the trim. -/
theorem b13_101_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_101_top b13_101 = true :=
  branchOK_of_parts b13_101_tabs_ok
    rfl
    b13_101_integral_ok
    b13_101_c0_ok

/-- Branch `b13_102` passes up to the trim. -/
theorem b13_102_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_102_top b13_102 = true :=
  branchOK_of_parts b13_102_tabs_ok
    rfl
    b13_102_integral_ok
    b13_102_c0_ok

/-- Branch `b13_103` passes up to the trim. -/
theorem b13_103_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_103_top b13_103 = true :=
  branchOK_of_parts b13_103_tabs_ok
    rfl
    b13_103_integral_ok
    b13_103_c0_ok

/-- Branch `b13_104` passes up to the trim. -/
theorem b13_104_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_104_top b13_104 = true :=
  branchOK_of_parts b13_104_tabs_ok
    rfl
    b13_104_integral_ok
    b13_104_c0_ok

/-- Branch `b13_105` passes up to the trim. -/
theorem b13_105_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_105_top b13_105 = true :=
  branchOK_of_parts b13_105_tabs_ok
    rfl
    b13_105_integral_ok
    b13_105_c0_ok

/-- Branch `b13_106` passes up to the trim. -/
theorem b13_106_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_106_top b13_106 = true :=
  branchOK_of_parts b13_106_tabs_ok
    rfl
    b13_106_integral_ok
    b13_106_c0_ok

/-- Branch `b13_107` passes up to the trim. -/
theorem b13_107_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_107_top b13_107 = true :=
  branchOK_of_parts b13_107_tabs_ok
    rfl
    b13_107_integral_ok
    b13_107_c0_ok

/-- Branch `b13_108` passes up to the trim. -/
theorem b13_108_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_108_top b13_108 = true :=
  branchOK_of_parts b13_108_tabs_ok
    rfl
    b13_108_integral_ok
    b13_108_c0_ok

/-- Branch `b13_109` passes up to the trim. -/
theorem b13_109_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_109_top b13_109 = true :=
  branchOK_of_parts b13_109_tabs_ok
    rfl
    b13_109_integral_ok
    b13_109_c0_ok

/-- Branch `b13_110` passes up to the trim. -/
theorem b13_110_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_110_top b13_110 = true :=
  branchOK_of_parts b13_110_tabs_ok
    rfl
    b13_110_integral_ok
    b13_110_c0_ok

/-- Branch `b13_111` passes up to the trim. -/
theorem b13_111_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_111_top b13_111 = true :=
  branchOK_of_parts b13_111_tabs_ok
    rfl
    b13_111_integral_ok
    b13_111_c0_ok

/-- Branch `b13_112` passes up to the trim. -/
theorem b13_112_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_112_top b13_112 = true :=
  branchOK_of_parts b13_112_tabs_ok
    rfl
    b13_112_integral_ok
    b13_112_c0_ok

/-- Branch `b13_113` passes up to the trim. -/
theorem b13_113_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_113_top b13_113 = true :=
  branchOK_of_parts b13_113_tabs_ok
    rfl
    b13_113_integral_ok
    b13_113_c0_ok

/-- Branch `b13_114` passes up to the trim. -/
theorem b13_114_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_114_top b13_114 = true :=
  branchOK_of_parts b13_114_tabs_ok
    rfl
    b13_114_integral_ok
    b13_114_c0_ok

/-- Branch `b13_115` passes up to the trim. -/
theorem b13_115_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_115_top b13_115 = true :=
  branchOK_of_parts b13_115_tabs_ok
    rfl
    b13_115_integral_ok
    b13_115_c0_ok

/-- Branch `b13_116` passes up to the trim. -/
theorem b13_116_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_116_top b13_116 = true :=
  branchOK_of_parts b13_116_tabs_ok
    rfl
    b13_116_integral_ok
    b13_116_c0_ok

/-- Branch `b13_117` passes up to the trim. -/
theorem b13_117_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_117_top b13_117 = true :=
  branchOK_of_parts b13_117_tabs_ok
    rfl
    b13_117_integral_ok
    b13_117_c0_ok

/-- Branch `b13_118` passes up to the trim. -/
theorem b13_118_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_118_top b13_118 = true :=
  branchOK_of_parts b13_118_tabs_ok
    rfl
    b13_118_integral_ok
    b13_118_c0_ok

/-- Branch `b13_119` passes up to the trim. -/
theorem b13_119_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_119_top b13_119 = true :=
  branchOK_of_parts b13_119_tabs_ok
    rfl
    b13_119_integral_ok
    b13_119_c0_ok

/-- Branch `b13_120` passes up to the trim. -/
theorem b13_120_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_120_top b13_120 = true :=
  branchOK_of_parts b13_120_tabs_ok
    rfl
    b13_120_integral_ok
    b13_120_c0_ok

/-- Branch `b13_121` passes up to the trim. -/
theorem b13_121_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_121_top b13_121 = true :=
  branchOK_of_parts b13_121_tabs_ok
    rfl
    b13_121_integral_ok
    b13_121_c0_ok

/-- Branch `b13_122` passes up to the trim. -/
theorem b13_122_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_122_top b13_122 = true :=
  branchOK_of_parts b13_122_tabs_ok
    rfl
    b13_122_integral_ok
    b13_122_c0_ok

/-- Branch `b13_123` passes up to the trim. -/
theorem b13_123_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_123_top b13_123 = true :=
  branchOK_of_parts b13_123_tabs_ok
    rfl
    b13_123_integral_ok
    b13_123_c0_ok

/-- Branch `b13_124` passes up to the trim. -/
theorem b13_124_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_124_top b13_124 = true :=
  branchOK_of_parts b13_124_tabs_ok
    rfl
    b13_124_integral_ok
    b13_124_c0_ok

/-- Branch `b13_125` passes up to the trim. -/
theorem b13_125_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_125_top b13_125 = true :=
  branchOK_of_parts b13_125_tabs_ok
    rfl
    b13_125_integral_ok
    b13_125_c0_ok

/-- Branch `b13_126` passes up to the trim. -/
theorem b13_126_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_126_top b13_126 = true :=
  branchOK_of_parts b13_126_tabs_ok
    rfl
    b13_126_integral_ok
    b13_126_c0_ok

/-- Branch `b13_127` passes up to the trim. -/
theorem b13_127_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_127_top b13_127 = true :=
  branchOK_of_parts b13_127_tabs_ok
    rfl
    b13_127_integral_ok
    b13_127_c0_ok

/-- Branch `b13_128` passes up to the trim. -/
theorem b13_128_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_128_top b13_128 = true :=
  branchOK_of_parts b13_128_tabs_ok
    rfl
    b13_128_integral_ok
    b13_128_c0_ok

/-- Branch `b13_129` passes up to the trim. -/
theorem b13_129_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_129_top b13_129 = true :=
  branchOK_of_parts b13_129_tabs_ok
    rfl
    b13_129_integral_ok
    b13_129_c0_ok

/-- Branch `b13_130` passes up to the trim. -/
theorem b13_130_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_130_top b13_130 = true :=
  branchOK_of_parts b13_130_tabs_ok
    rfl
    b13_130_integral_ok
    b13_130_c0_ok

/-- Branch `b13_131` passes up to the trim. -/
theorem b13_131_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_131_top b13_131 = true :=
  branchOK_of_parts b13_131_tabs_ok
    rfl
    b13_131_integral_ok
    b13_131_c0_ok

/-- Branch `b13_132` passes up to the trim. -/
theorem b13_132_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_132_top b13_132 = true :=
  branchOK_of_parts b13_132_tabs_ok
    rfl
    b13_132_integral_ok
    b13_132_c0_ok

/-- Branch `b13_133` passes up to the trim. -/
theorem b13_133_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_133_top b13_133 = true :=
  branchOK_of_parts b13_133_tabs_ok
    rfl
    b13_133_integral_ok
    b13_133_c0_ok

/-- Branch `b13_134` passes up to the trim. -/
theorem b13_134_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_134_top b13_134 = true :=
  branchOK_of_parts b13_134_tabs_ok
    rfl
    b13_134_integral_ok
    b13_134_c0_ok

/-- Branch `b13_135` passes up to the trim. -/
theorem b13_135_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_135_top b13_135 = true :=
  branchOK_of_parts b13_135_tabs_ok
    rfl
    b13_135_integral_ok
    b13_135_c0_ok

/-- Branch `b13_136` passes up to the trim. -/
theorem b13_136_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_136_top b13_136 = true :=
  branchOK_of_parts b13_136_tabs_ok
    rfl
    b13_136_integral_ok
    b13_136_c0_ok

/-- Branch `b13_137` passes up to the trim. -/
theorem b13_137_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_137_top b13_137 = true :=
  branchOK_of_parts b13_137_tabs_ok
    rfl
    b13_137_integral_ok
    b13_137_c0_ok

/-- Branch `b13_138` passes up to the trim. -/
theorem b13_138_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_138_top b13_138 = true :=
  branchOK_of_parts b13_138_tabs_ok
    rfl
    b13_138_integral_ok
    b13_138_c0_ok

/-- Branch `b13_139` passes up to the trim. -/
theorem b13_139_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_139_top b13_139 = true :=
  branchOK_of_parts b13_139_tabs_ok
    rfl
    b13_139_integral_ok
    b13_139_c0_ok

/-- Branch `b13_140` passes up to the trim. -/
theorem b13_140_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_140_top b13_140 = true :=
  branchOK_of_parts b13_140_tabs_ok
    rfl
    b13_140_integral_ok
    b13_140_c0_ok

/-- Branch `b13_141` passes up to the trim. -/
theorem b13_141_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_141_top b13_141 = true :=
  branchOK_of_parts b13_141_tabs_ok
    rfl
    b13_141_integral_ok
    b13_141_c0_ok

/-- Branch `b13_142` passes up to the trim. -/
theorem b13_142_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_142_top b13_142 = true :=
  branchOK_of_parts b13_142_tabs_ok
    rfl
    b13_142_integral_ok
    b13_142_c0_ok

/-- Branch `b13_143` passes up to the trim. -/
theorem b13_143_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_143_top b13_143 = true :=
  branchOK_of_parts b13_143_tabs_ok
    rfl
    b13_143_integral_ok
    b13_143_c0_ok

/-- Branch `b13_144` passes up to the trim. -/
theorem b13_144_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_144_top b13_144 = true :=
  branchOK_of_parts b13_144_tabs_ok
    rfl
    b13_144_integral_ok
    b13_144_c0_ok

/-- Branch `b13_145` passes up to the trim. -/
theorem b13_145_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_145_top b13_145 = true :=
  branchOK_of_parts b13_145_tabs_ok
    rfl
    b13_145_integral_ok
    b13_145_c0_ok

/-- Branch `b13_146` passes up to the trim. -/
theorem b13_146_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_146_top b13_146 = true :=
  branchOK_of_parts b13_146_tabs_ok
    rfl
    b13_146_integral_ok
    b13_146_c0_ok

/-- Branch `b13_147` passes up to the trim. -/
theorem b13_147_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_147_top b13_147 = true :=
  branchOK_of_parts b13_147_tabs_ok
    rfl
    b13_147_integral_ok
    b13_147_c0_ok

/-- Branch `b13_148` passes up to the trim. -/
theorem b13_148_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_148_top b13_148 = true :=
  branchOK_of_parts b13_148_tabs_ok
    rfl
    b13_148_integral_ok
    b13_148_c0_ok

/-- Branch `b13_149` passes up to the trim. -/
theorem b13_149_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_149_top b13_149 = true :=
  branchOK_of_parts b13_149_tabs_ok
    rfl
    b13_149_integral_ok
    b13_149_c0_ok

/-- Branch `b13_150` passes up to the trim. -/
theorem b13_150_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_150_top b13_150 = true :=
  branchOK_of_parts b13_150_tabs_ok
    rfl
    b13_150_integral_ok
    b13_150_c0_ok

/-- Branch `b13_151` passes up to the trim. -/
theorem b13_151_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_151_top b13_151 = true :=
  branchOK_of_parts b13_151_tabs_ok
    rfl
    b13_151_integral_ok
    b13_151_c0_ok

/-- Branch `b13_152` passes up to the trim. -/
theorem b13_152_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_152_top b13_152 = true :=
  branchOK_of_parts b13_152_tabs_ok
    rfl
    b13_152_integral_ok
    b13_152_c0_ok

/-- Branch `b13_153` passes up to the trim. -/
theorem b13_153_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_153_top b13_153 = true :=
  branchOK_of_parts b13_153_tabs_ok
    rfl
    b13_153_integral_ok
    b13_153_c0_ok

/-- Branch `b13_154` passes up to the trim. -/
theorem b13_154_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_154_top b13_154 = true :=
  branchOK_of_parts b13_154_tabs_ok
    rfl
    b13_154_integral_ok
    b13_154_c0_ok

/-- Branch `b13_155` passes up to the trim. -/
theorem b13_155_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_155_top b13_155 = true :=
  branchOK_of_parts b13_155_tabs_ok
    rfl
    b13_155_integral_ok
    b13_155_c0_ok

/-- Branch `b13_156` passes up to the trim. -/
theorem b13_156_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_156_top b13_156 = true :=
  branchOK_of_parts b13_156_tabs_ok
    rfl
    b13_156_integral_ok
    b13_156_c0_ok

/-- Branch `b13_157` passes up to the trim. -/
theorem b13_157_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_157_top b13_157 = true :=
  branchOK_of_parts b13_157_tabs_ok
    rfl
    b13_157_integral_ok
    b13_157_c0_ok

/-- Branch `b13_158` passes up to the trim. -/
theorem b13_158_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_158_top b13_158 = true :=
  branchOK_of_parts b13_158_tabs_ok
    rfl
    b13_158_integral_ok
    b13_158_c0_ok

/-- Branch `b13_159` passes up to the trim. -/
theorem b13_159_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_159_top b13_159 = true :=
  branchOK_of_parts b13_159_tabs_ok
    rfl
    b13_159_integral_ok
    b13_159_c0_ok

/-- Branch `b13_160` passes up to the trim. -/
theorem b13_160_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_160_top b13_160 = true :=
  branchOK_of_parts b13_160_tabs_ok
    rfl
    b13_160_integral_ok
    b13_160_c0_ok

/-- Branch `b13_161` passes up to the trim. -/
theorem b13_161_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_161_top b13_161 = true :=
  branchOK_of_parts b13_161_tabs_ok
    rfl
    b13_161_integral_ok
    b13_161_c0_ok

/-- Branch `b13_162` passes up to the trim. -/
theorem b13_162_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_162_top b13_162 = true :=
  branchOK_of_parts b13_162_tabs_ok
    rfl
    b13_162_integral_ok
    b13_162_c0_ok

/-- Branch `b13_163` passes up to the trim. -/
theorem b13_163_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_163_top b13_163 = true :=
  branchOK_of_parts b13_163_tabs_ok
    rfl
    b13_163_integral_ok
    b13_163_c0_ok

/-- Branch `b13_164` passes up to the trim. -/
theorem b13_164_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_164_top b13_164 = true :=
  branchOK_of_parts b13_164_tabs_ok
    rfl
    b13_164_integral_ok
    b13_164_c0_ok

/-- Branch `b13_165` passes up to the trim. -/
theorem b13_165_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_165_top b13_165 = true :=
  branchOK_of_parts b13_165_tabs_ok
    rfl
    b13_165_integral_ok
    b13_165_c0_ok

/-- Branch `b13_166` passes up to the trim. -/
theorem b13_166_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_166_top b13_166 = true :=
  branchOK_of_parts b13_166_tabs_ok
    rfl
    b13_166_integral_ok
    b13_166_c0_ok

/-- Branch `b13_167` passes up to the trim. -/
theorem b13_167_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_167_top b13_167 = true :=
  branchOK_of_parts b13_167_tabs_ok
    rfl
    b13_167_integral_ok
    b13_167_c0_ok

/-- Branch `b13_168` passes up to the trim. -/
theorem b13_168_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_168_top b13_168 = true :=
  branchOK_of_parts b13_168_tabs_ok
    rfl
    b13_168_integral_ok
    b13_168_c0_ok

/-- Branch `b13_169` passes up to the trim. -/
theorem b13_169_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_169_top b13_169 = true :=
  branchOK_of_parts b13_169_tabs_ok
    rfl
    b13_169_integral_ok
    b13_169_c0_ok

/-- Branch `b13_170` passes up to the trim. -/
theorem b13_170_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_170_top b13_170 = true :=
  branchOK_of_parts b13_170_tabs_ok
    rfl
    b13_170_integral_ok
    b13_170_c0_ok

/-- Branch `b13_171` passes up to the trim. -/
theorem b13_171_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_171_top b13_171 = true :=
  branchOK_of_parts b13_171_tabs_ok
    rfl
    b13_171_integral_ok
    b13_171_c0_ok

/-- Branch `b13_172` passes up to the trim. -/
theorem b13_172_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_172_top b13_172 = true :=
  branchOK_of_parts b13_172_tabs_ok
    rfl
    b13_172_integral_ok
    b13_172_c0_ok

/-- Branch `b13_173` passes up to the trim. -/
theorem b13_173_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_173_top b13_173 = true :=
  branchOK_of_parts b13_173_tabs_ok
    rfl
    b13_173_integral_ok
    b13_173_c0_ok

/-- Branch `b13_174` passes up to the trim. -/
theorem b13_174_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_174_top b13_174 = true :=
  branchOK_of_parts b13_174_tabs_ok
    rfl
    b13_174_integral_ok
    b13_174_c0_ok

/-- Branch `b13_175` passes up to the trim. -/
theorem b13_175_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_175_top b13_175 = true :=
  branchOK_of_parts b13_175_tabs_ok
    rfl
    b13_175_integral_ok
    b13_175_c0_ok

/-- Branch `b13_176` passes up to the trim. -/
theorem b13_176_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_176_top b13_176 = true :=
  branchOK_of_parts b13_176_tabs_ok
    rfl
    b13_176_integral_ok
    b13_176_c0_ok

/-- Branch `b13_177` passes up to the trim. -/
theorem b13_177_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_177_top b13_177 = true :=
  branchOK_of_parts b13_177_tabs_ok
    rfl
    b13_177_integral_ok
    b13_177_c0_ok

/-- Branch `b13_178` passes up to the trim. -/
theorem b13_178_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_178_top b13_178 = true :=
  branchOK_of_parts b13_178_tabs_ok
    rfl
    b13_178_integral_ok
    b13_178_c0_ok

/-- Branch `b13_179` passes up to the trim. -/
theorem b13_179_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_179_top b13_179 = true :=
  branchOK_of_parts b13_179_tabs_ok
    rfl
    b13_179_integral_ok
    b13_179_c0_ok

/-- Branch `b13_180` passes up to the trim. -/
theorem b13_180_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_180_top b13_180 = true :=
  branchOK_of_parts b13_180_tabs_ok
    rfl
    b13_180_integral_ok
    b13_180_c0_ok

/-- Branch `b13_181` passes up to the trim. -/
theorem b13_181_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_181_top b13_181 = true :=
  branchOK_of_parts b13_181_tabs_ok
    rfl
    b13_181_integral_ok
    b13_181_c0_ok

/-- Branch `b13_182` passes up to the trim. -/
theorem b13_182_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_182_top b13_182 = true :=
  branchOK_of_parts b13_182_tabs_ok
    rfl
    b13_182_integral_ok
    b13_182_c0_ok

/-- Branch `b13_183` passes up to the trim. -/
theorem b13_183_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_183_top b13_183 = true :=
  branchOK_of_parts b13_183_tabs_ok
    rfl
    b13_183_integral_ok
    b13_183_c0_ok

/-- Branch `b13_184` passes up to the trim. -/
theorem b13_184_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_184_top b13_184 = true :=
  branchOK_of_parts b13_184_tabs_ok
    rfl
    b13_184_integral_ok
    b13_184_c0_ok

/-- Branch `b13_185` passes up to the trim. -/
theorem b13_185_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_185_top b13_185 = true :=
  branchOK_of_parts b13_185_tabs_ok
    rfl
    b13_185_integral_ok
    b13_185_c0_ok

/-- Branch `b13_186` passes up to the trim. -/
theorem b13_186_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_186_top b13_186 = true :=
  branchOK_of_parts b13_186_tabs_ok
    rfl
    b13_186_integral_ok
    b13_186_c0_ok

/-- Branch `b13_187` passes up to the trim. -/
theorem b13_187_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_187_top b13_187 = true :=
  branchOK_of_parts b13_187_tabs_ok
    rfl
    b13_187_integral_ok
    b13_187_c0_ok

/-- Branch `b13_188` passes up to the trim. -/
theorem b13_188_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_188_top b13_188 = true :=
  branchOK_of_parts b13_188_tabs_ok
    rfl
    b13_188_integral_ok
    b13_188_c0_ok

/-- Branch `b13_189` passes up to the trim. -/
theorem b13_189_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_189_top b13_189 = true :=
  branchOK_of_parts b13_189_tabs_ok
    rfl
    b13_189_integral_ok
    b13_189_c0_ok

/-- Branch `b13_190` passes up to the trim. -/
theorem b13_190_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_190_top b13_190 = true :=
  branchOK_of_parts b13_190_tabs_ok
    rfl
    b13_190_integral_ok
    b13_190_c0_ok

/-- Branch `b13_191` passes up to the trim. -/
theorem b13_191_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_191_top b13_191 = true :=
  branchOK_of_parts b13_191_tabs_ok
    rfl
    b13_191_integral_ok
    b13_191_c0_ok

/-- Branch `b13_192` passes up to the trim. -/
theorem b13_192_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_192_top b13_192 = true :=
  branchOK_of_parts b13_192_tabs_ok
    rfl
    b13_192_integral_ok
    b13_192_c0_ok

/-- Branch `b13_193` passes up to the trim. -/
theorem b13_193_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_193_top b13_193 = true :=
  branchOK_of_parts b13_193_tabs_ok
    rfl
    b13_193_integral_ok
    b13_193_c0_ok

/-- Branch `b13_194` passes up to the trim. -/
theorem b13_194_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_194_top b13_194 = true :=
  branchOK_of_parts b13_194_tabs_ok
    rfl
    b13_194_integral_ok
    b13_194_c0_ok

/-- Branch `b13_195` passes up to the trim. -/
theorem b13_195_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_195_top b13_195 = true :=
  branchOK_of_parts b13_195_tabs_ok
    rfl
    b13_195_integral_ok
    b13_195_c0_ok

/-- Branch `b13_196` passes up to the trim. -/
theorem b13_196_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_196_top b13_196 = true :=
  branchOK_of_parts b13_196_tabs_ok
    rfl
    b13_196_integral_ok
    b13_196_c0_ok

/-- Branch `b13_197` passes up to the trim. -/
theorem b13_197_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_197_top b13_197 = true :=
  branchOK_of_parts b13_197_tabs_ok
    rfl
    b13_197_integral_ok
    b13_197_c0_ok

/-- Branch `b13_198` passes up to the trim. -/
theorem b13_198_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_198_top b13_198 = true :=
  branchOK_of_parts b13_198_tabs_ok
    rfl
    b13_198_integral_ok
    b13_198_c0_ok

/-- Branch `b13_199` passes up to the trim. -/
theorem b13_199_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_199_top b13_199 = true :=
  branchOK_of_parts b13_199_tabs_ok
    rfl
    b13_199_integral_ok
    b13_199_c0_ok

/-- Branch `b13_200` passes up to the trim. -/
theorem b13_200_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_200_top b13_200 = true :=
  branchOK_of_parts b13_200_tabs_ok
    rfl
    b13_200_integral_ok
    b13_200_c0_ok

/-- Branch `b13_201` passes up to the trim. -/
theorem b13_201_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_201_top b13_201 = true :=
  branchOK_of_parts b13_201_tabs_ok
    rfl
    b13_201_integral_ok
    b13_201_c0_ok

/-- Branch `b13_202` passes up to the trim. -/
theorem b13_202_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_202_top b13_202 = true :=
  branchOK_of_parts b13_202_tabs_ok
    rfl
    b13_202_integral_ok
    b13_202_c0_ok

/-- Branch `b13_203` passes up to the trim. -/
theorem b13_203_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_203_top b13_203 = true :=
  branchOK_of_parts b13_203_tabs_ok
    rfl
    b13_203_integral_ok
    b13_203_c0_ok

/-- Branch `b13_204` passes up to the trim. -/
theorem b13_204_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_204_top b13_204 = true :=
  branchOK_of_parts b13_204_tabs_ok
    rfl
    b13_204_integral_ok
    b13_204_c0_ok

/-- Branch `b13_205` passes up to the trim. -/
theorem b13_205_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_205_top b13_205 = true :=
  branchOK_of_parts b13_205_tabs_ok
    rfl
    b13_205_integral_ok
    b13_205_c0_ok

/-- Branch `b13_206` passes up to the trim. -/
theorem b13_206_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_206_top b13_206 = true :=
  branchOK_of_parts b13_206_tabs_ok
    rfl
    b13_206_integral_ok
    b13_206_c0_ok

/-- Branch `b13_207` passes up to the trim. -/
theorem b13_207_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_207_top b13_207 = true :=
  branchOK_of_parts b13_207_tabs_ok
    rfl
    b13_207_integral_ok
    b13_207_c0_ok

/-- Branch `b13_208` passes up to the trim. -/
theorem b13_208_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_208_top b13_208 = true :=
  branchOK_of_parts b13_208_tabs_ok
    rfl
    b13_208_integral_ok
    b13_208_c0_ok

/-- Branch `b13_209` passes up to the trim. -/
theorem b13_209_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_209_top b13_209 = true :=
  branchOK_of_parts b13_209_tabs_ok
    rfl
    b13_209_integral_ok
    b13_209_c0_ok

/-- Branch `b13_210` passes up to the trim. -/
theorem b13_210_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_210_top b13_210 = true :=
  branchOK_of_parts b13_210_tabs_ok
    rfl
    b13_210_integral_ok
    b13_210_c0_ok

/-- Branch `b13_211` passes up to the trim. -/
theorem b13_211_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_211_top b13_211 = true :=
  branchOK_of_parts b13_211_tabs_ok
    rfl
    b13_211_integral_ok
    b13_211_c0_ok

/-- Branch `b13_212` passes up to the trim. -/
theorem b13_212_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_212_top b13_212 = true :=
  branchOK_of_parts b13_212_tabs_ok
    rfl
    b13_212_integral_ok
    b13_212_c0_ok

/-- Branch `b13_213` passes up to the trim. -/
theorem b13_213_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_213_top b13_213 = true :=
  branchOK_of_parts b13_213_tabs_ok
    rfl
    b13_213_integral_ok
    b13_213_c0_ok

/-- Branch `b13_214` passes up to the trim. -/
theorem b13_214_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_214_top b13_214 = true :=
  branchOK_of_parts b13_214_tabs_ok
    rfl
    b13_214_integral_ok
    b13_214_c0_ok

/-- Branch `b13_215` passes up to the trim. -/
theorem b13_215_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_215_top b13_215 = true :=
  branchOK_of_parts b13_215_tabs_ok
    rfl
    b13_215_integral_ok
    b13_215_c0_ok

/-- Branch `b13_216` passes up to the trim. -/
theorem b13_216_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_216_top b13_216 = true :=
  branchOK_of_parts b13_216_tabs_ok
    rfl
    b13_216_integral_ok
    b13_216_c0_ok

/-- Branch `b13_217` passes up to the trim. -/
theorem b13_217_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_217_top b13_217 = true :=
  branchOK_of_parts b13_217_tabs_ok
    rfl
    b13_217_integral_ok
    b13_217_c0_ok

/-- Branch `b13_218` passes up to the trim. -/
theorem b13_218_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_218_top b13_218 = true :=
  branchOK_of_parts b13_218_tabs_ok
    rfl
    b13_218_integral_ok
    b13_218_c0_ok

/-- Branch `b13_219` passes up to the trim. -/
theorem b13_219_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_219_top b13_219 = true :=
  branchOK_of_parts b13_219_tabs_ok
    rfl
    b13_219_integral_ok
    b13_219_c0_ok

/-- Branch `b13_220` passes up to the trim. -/
theorem b13_220_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_220_top b13_220 = true :=
  branchOK_of_parts b13_220_tabs_ok
    rfl
    b13_220_integral_ok
    b13_220_c0_ok

/-- Branch `b13_221` passes up to the trim. -/
theorem b13_221_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_221_top b13_221 = true :=
  branchOK_of_parts b13_221_tabs_ok
    rfl
    b13_221_integral_ok
    b13_221_c0_ok

/-- Branch `b13_222` passes up to the trim. -/
theorem b13_222_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_222_top b13_222 = true :=
  branchOK_of_parts b13_222_tabs_ok
    rfl
    b13_222_integral_ok
    b13_222_c0_ok

/-- Branch `b13_223` passes up to the trim. -/
theorem b13_223_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_223_top b13_223 = true :=
  branchOK_of_parts b13_223_tabs_ok
    rfl
    b13_223_integral_ok
    b13_223_c0_ok

/-- Branch `b13_224` passes up to the trim. -/
theorem b13_224_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_224_top b13_224 = true :=
  branchOK_of_parts b13_224_tabs_ok
    rfl
    b13_224_integral_ok
    b13_224_c0_ok

/-- Branch `b13_225` passes up to the trim. -/
theorem b13_225_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_225_top b13_225 = true :=
  branchOK_of_parts b13_225_tabs_ok
    rfl
    b13_225_integral_ok
    b13_225_c0_ok

/-- Branch `b13_226` passes up to the trim. -/
theorem b13_226_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_226_top b13_226 = true :=
  branchOK_of_parts b13_226_tabs_ok
    rfl
    b13_226_integral_ok
    b13_226_c0_ok

/-- Branch `b13_227` passes up to the trim. -/
theorem b13_227_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_227_top b13_227 = true :=
  branchOK_of_parts b13_227_tabs_ok
    rfl
    b13_227_integral_ok
    b13_227_c0_ok

/-- Branch `b13_228` passes up to the trim. -/
theorem b13_228_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_228_top b13_228 = true :=
  branchOK_of_parts b13_228_tabs_ok
    rfl
    b13_228_integral_ok
    b13_228_c0_ok

/-- Branch `b13_229` passes up to the trim. -/
theorem b13_229_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_229_top b13_229 = true :=
  branchOK_of_parts b13_229_tabs_ok
    rfl
    b13_229_integral_ok
    b13_229_c0_ok

/-- Branch `b13_230` passes up to the trim. -/
theorem b13_230_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_230_top b13_230 = true :=
  branchOK_of_parts b13_230_tabs_ok
    rfl
    b13_230_integral_ok
    b13_230_c0_ok

/-- Branch `b13_231` passes up to the trim. -/
theorem b13_231_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_231_top b13_231 = true :=
  branchOK_of_parts b13_231_tabs_ok
    rfl
    b13_231_integral_ok
    b13_231_c0_ok

/-- Branch `b13_232` passes up to the trim. -/
theorem b13_232_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_232_top b13_232 = true :=
  branchOK_of_parts b13_232_tabs_ok
    rfl
    b13_232_integral_ok
    b13_232_c0_ok

/-- Branch `b13_233` passes up to the trim. -/
theorem b13_233_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_233_top b13_233 = true :=
  branchOK_of_parts b13_233_tabs_ok
    rfl
    b13_233_integral_ok
    b13_233_c0_ok

/-- Branch `b13_234` passes up to the trim. -/
theorem b13_234_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_234_top b13_234 = true :=
  branchOK_of_parts b13_234_tabs_ok
    rfl
    b13_234_integral_ok
    b13_234_c0_ok

/-- Branch `b13_235` passes up to the trim. -/
theorem b13_235_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_235_top b13_235 = true :=
  branchOK_of_parts b13_235_tabs_ok
    rfl
    b13_235_integral_ok
    b13_235_c0_ok

/-- Branch `b13_236` passes up to the trim. -/
theorem b13_236_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_236_top b13_236 = true :=
  branchOK_of_parts b13_236_tabs_ok
    rfl
    b13_236_integral_ok
    b13_236_c0_ok

/-- Branch `b13_237` passes up to the trim. -/
theorem b13_237_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_237_top b13_237 = true :=
  branchOK_of_parts b13_237_tabs_ok
    rfl
    b13_237_integral_ok
    b13_237_c0_ok

/-- Branch `b13_238` passes up to the trim. -/
theorem b13_238_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_238_top b13_238 = true :=
  branchOK_of_parts b13_238_tabs_ok
    rfl
    b13_238_integral_ok
    b13_238_c0_ok

/-- Branch `b13_239` passes up to the trim. -/
theorem b13_239_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_239_top b13_239 = true :=
  branchOK_of_parts b13_239_tabs_ok
    rfl
    b13_239_integral_ok
    b13_239_c0_ok

/-- Branch `b13_240` passes up to the trim. -/
theorem b13_240_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_240_top b13_240 = true :=
  branchOK_of_parts b13_240_tabs_ok
    rfl
    b13_240_integral_ok
    b13_240_c0_ok

/-- Branch `b13_241` passes up to the trim. -/
theorem b13_241_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_241_top b13_241 = true :=
  branchOK_of_parts b13_241_tabs_ok
    rfl
    b13_241_integral_ok
    b13_241_c0_ok

/-- Branch `b13_242` passes up to the trim. -/
theorem b13_242_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_242_top b13_242 = true :=
  branchOK_of_parts b13_242_tabs_ok
    rfl
    b13_242_integral_ok
    b13_242_c0_ok

/-- Branch `b13_243` passes up to the trim. -/
theorem b13_243_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_243_top b13_243 = true :=
  branchOK_of_parts b13_243_tabs_ok
    rfl
    b13_243_integral_ok
    b13_243_c0_ok

/-- Branch `b13_244` passes up to the trim. -/
theorem b13_244_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_244_top b13_244 = true :=
  branchOK_of_parts b13_244_tabs_ok
    rfl
    b13_244_integral_ok
    b13_244_c0_ok

/-- Branch `b13_245` passes up to the trim. -/
theorem b13_245_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_245_top b13_245 = true :=
  branchOK_of_parts b13_245_tabs_ok
    rfl
    b13_245_integral_ok
    b13_245_c0_ok

/-- Branch `b13_246` passes up to the trim. -/
theorem b13_246_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_246_top b13_246 = true :=
  branchOK_of_parts b13_246_tabs_ok
    rfl
    b13_246_integral_ok
    b13_246_c0_ok

/-- Branch `b13_247` passes up to the trim. -/
theorem b13_247_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_247_top b13_247 = true :=
  branchOK_of_parts b13_247_tabs_ok
    rfl
    b13_247_integral_ok
    b13_247_c0_ok

/-- Branch `b13_248` passes up to the trim. -/
theorem b13_248_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_248_top b13_248 = true :=
  branchOK_of_parts b13_248_tabs_ok
    rfl
    b13_248_integral_ok
    b13_248_c0_ok

/-- Branch `b13_249` passes up to the trim. -/
theorem b13_249_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_249_top b13_249 = true :=
  branchOK_of_parts b13_249_tabs_ok
    rfl
    b13_249_integral_ok
    b13_249_c0_ok

/-- Branch `b13_250` passes up to the trim. -/
theorem b13_250_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_250_top b13_250 = true :=
  branchOK_of_parts b13_250_tabs_ok
    rfl
    b13_250_integral_ok
    b13_250_c0_ok

/-- Branch `b13_251` passes up to the trim. -/
theorem b13_251_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_251_top b13_251 = true :=
  branchOK_of_parts b13_251_tabs_ok
    rfl
    b13_251_integral_ok
    b13_251_c0_ok

/-- Branch `b13_252` passes up to the trim. -/
theorem b13_252_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_252_top b13_252 = true :=
  branchOK_of_parts b13_252_tabs_ok
    rfl
    b13_252_integral_ok
    b13_252_c0_ok

/-- Branch `b13_253` passes up to the trim. -/
theorem b13_253_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_253_top b13_253 = true :=
  branchOK_of_parts b13_253_tabs_ok
    rfl
    b13_253_integral_ok
    b13_253_c0_ok

/-- Branch `b13_254` passes up to the trim. -/
theorem b13_254_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_254_top b13_254 = true :=
  branchOK_of_parts b13_254_tabs_ok
    rfl
    b13_254_integral_ok
    b13_254_c0_ok

/-- Branch `b13_255` passes up to the trim. -/
theorem b13_255_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_255_top b13_255 = true :=
  branchOK_of_parts b13_255_tabs_ok
    rfl
    b13_255_integral_ok
    b13_255_c0_ok

/-- Branch `b13_256` passes up to the trim. -/
theorem b13_256_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_256_top b13_256 = true :=
  branchOK_of_parts b13_256_tabs_ok
    rfl
    b13_256_integral_ok
    b13_256_c0_ok

/-- Branch `b13_257` passes up to the trim. -/
theorem b13_257_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_257_top b13_257 = true :=
  branchOK_of_parts b13_257_tabs_ok
    rfl
    b13_257_integral_ok
    b13_257_c0_ok

/-- Branch `b13_258` passes up to the trim. -/
theorem b13_258_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_258_top b13_258 = true :=
  branchOK_of_parts b13_258_tabs_ok
    rfl
    b13_258_integral_ok
    b13_258_c0_ok

/-- Branch `b13_259` passes up to the trim. -/
theorem b13_259_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_259_top b13_259 = true :=
  branchOK_of_parts b13_259_tabs_ok
    rfl
    b13_259_integral_ok
    b13_259_c0_ok

/-- Branch `b13_260` passes up to the trim. -/
theorem b13_260_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_260_top b13_260 = true :=
  branchOK_of_parts b13_260_tabs_ok
    rfl
    b13_260_integral_ok
    b13_260_c0_ok

/-- Branch `b13_261` passes up to the trim. -/
theorem b13_261_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_261_top b13_261 = true :=
  branchOK_of_parts b13_261_tabs_ok
    rfl
    b13_261_integral_ok
    b13_261_c0_ok

/-- Branch `b13_262` passes up to the trim. -/
theorem b13_262_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_262_top b13_262 = true :=
  branchOK_of_parts b13_262_tabs_ok
    rfl
    b13_262_integral_ok
    b13_262_c0_ok

/-- Branch `b13_263` passes up to the trim. -/
theorem b13_263_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_263_top b13_263 = true :=
  branchOK_of_parts b13_263_tabs_ok
    rfl
    b13_263_integral_ok
    b13_263_c0_ok

/-- Branch `b13_264` passes up to the trim. -/
theorem b13_264_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_264_top b13_264 = true :=
  branchOK_of_parts b13_264_tabs_ok
    rfl
    b13_264_integral_ok
    b13_264_c0_ok

/-- Branch `b13_265` passes up to the trim. -/
theorem b13_265_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_265_top b13_265 = true :=
  branchOK_of_parts b13_265_tabs_ok
    rfl
    b13_265_integral_ok
    b13_265_c0_ok

/-- Branch `b13_266` passes up to the trim. -/
theorem b13_266_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_266_top b13_266 = true :=
  branchOK_of_parts b13_266_tabs_ok
    rfl
    b13_266_integral_ok
    b13_266_c0_ok

/-- Branch `b13_267` passes up to the trim. -/
theorem b13_267_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_267_top b13_267 = true :=
  branchOK_of_parts b13_267_tabs_ok
    rfl
    b13_267_integral_ok
    b13_267_c0_ok

/-- Branch `b13_268` passes up to the trim. -/
theorem b13_268_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_268_top b13_268 = true :=
  branchOK_of_parts b13_268_tabs_ok
    rfl
    b13_268_integral_ok
    b13_268_c0_ok

/-- Branch `b13_269` passes up to the trim. -/
theorem b13_269_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_269_top b13_269 = true :=
  branchOK_of_parts b13_269_tabs_ok
    rfl
    b13_269_integral_ok
    b13_269_c0_ok

/-- Branch `b13_270` passes up to the trim. -/
theorem b13_270_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_270_top b13_270 = true :=
  branchOK_of_parts b13_270_tabs_ok
    rfl
    b13_270_integral_ok
    b13_270_c0_ok

/-- Branch `b13_271` passes up to the trim. -/
theorem b13_271_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_271_top b13_271 = true :=
  branchOK_of_parts b13_271_tabs_ok
    rfl
    b13_271_integral_ok
    b13_271_c0_ok

/-- Branch `b13_272` passes up to the trim. -/
theorem b13_272_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_272_top b13_272 = true :=
  branchOK_of_parts b13_272_tabs_ok
    rfl
    b13_272_integral_ok
    b13_272_c0_ok

/-- Branch `b13_273` passes up to the trim. -/
theorem b13_273_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_273_top b13_273 = true :=
  branchOK_of_parts b13_273_tabs_ok
    rfl
    b13_273_integral_ok
    b13_273_c0_ok

/-- Branch `b13_274` passes up to the trim. -/
theorem b13_274_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_274_top b13_274 = true :=
  branchOK_of_parts b13_274_tabs_ok
    rfl
    b13_274_integral_ok
    b13_274_c0_ok

/-- Branch `b13_275` passes up to the trim. -/
theorem b13_275_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_275_top b13_275 = true :=
  branchOK_of_parts b13_275_tabs_ok
    rfl
    b13_275_integral_ok
    b13_275_c0_ok

/-- Branch `b13_276` passes up to the trim. -/
theorem b13_276_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_276_top b13_276 = true :=
  branchOK_of_parts b13_276_tabs_ok
    rfl
    b13_276_integral_ok
    b13_276_c0_ok

/-- Branch `b13_277` passes up to the trim. -/
theorem b13_277_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_277_top b13_277 = true :=
  branchOK_of_parts b13_277_tabs_ok
    rfl
    b13_277_integral_ok
    b13_277_c0_ok

/-- Branch `b13_278` passes up to the trim. -/
theorem b13_278_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_278_top b13_278 = true :=
  branchOK_of_parts b13_278_tabs_ok
    rfl
    b13_278_integral_ok
    b13_278_c0_ok

/-- Branch `b13_279` passes up to the trim. -/
theorem b13_279_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_279_top b13_279 = true :=
  branchOK_of_parts b13_279_tabs_ok
    rfl
    b13_279_integral_ok
    b13_279_c0_ok

/-- Branch `b13_280` passes up to the trim. -/
theorem b13_280_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_280_top b13_280 = true :=
  branchOK_of_parts b13_280_tabs_ok
    rfl
    b13_280_integral_ok
    b13_280_c0_ok

/-- Branch `b13_281` passes up to the trim. -/
theorem b13_281_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_281_top b13_281 = true :=
  branchOK_of_parts b13_281_tabs_ok
    rfl
    b13_281_integral_ok
    b13_281_c0_ok

/-- Branch `b13_282` passes up to the trim. -/
theorem b13_282_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_282_top b13_282 = true :=
  branchOK_of_parts b13_282_tabs_ok
    rfl
    b13_282_integral_ok
    b13_282_c0_ok

/-- Branch `b13_283` passes up to the trim. -/
theorem b13_283_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_283_top b13_283 = true :=
  branchOK_of_parts b13_283_tabs_ok
    rfl
    b13_283_integral_ok
    b13_283_c0_ok

/-- Branch `b13_284` passes up to the trim. -/
theorem b13_284_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_284_top b13_284 = true :=
  branchOK_of_parts b13_284_tabs_ok
    rfl
    b13_284_integral_ok
    b13_284_c0_ok

/-- Branch `b13_285` passes up to the trim. -/
theorem b13_285_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_285_top b13_285 = true :=
  branchOK_of_parts b13_285_tabs_ok
    rfl
    b13_285_integral_ok
    b13_285_c0_ok

/-- Branch `b13_286` passes up to the trim. -/
theorem b13_286_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_286_top b13_286 = true :=
  branchOK_of_parts b13_286_tabs_ok
    rfl
    b13_286_integral_ok
    b13_286_c0_ok

/-- Branch `b13_287` passes up to the trim. -/
theorem b13_287_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_287_top b13_287 = true :=
  branchOK_of_parts b13_287_tabs_ok
    rfl
    b13_287_integral_ok
    b13_287_c0_ok

/-- Branch `b13_288` passes up to the trim. -/
theorem b13_288_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_288_top b13_288 = true :=
  branchOK_of_parts b13_288_tabs_ok
    rfl
    b13_288_integral_ok
    b13_288_c0_ok

/-- Branch `b13_289` passes up to the trim. -/
theorem b13_289_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_289_top b13_289 = true :=
  branchOK_of_parts b13_289_tabs_ok
    rfl
    b13_289_integral_ok
    b13_289_c0_ok

/-- Branch `b13_290` passes up to the trim. -/
theorem b13_290_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_290_top b13_290 = true :=
  branchOK_of_parts b13_290_tabs_ok
    rfl
    b13_290_integral_ok
    b13_290_c0_ok

/-- Branch `b13_291` passes up to the trim. -/
theorem b13_291_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_291_top b13_291 = true :=
  branchOK_of_parts b13_291_tabs_ok
    rfl
    b13_291_integral_ok
    b13_291_c0_ok

/-- Branch `b13_292` passes up to the trim. -/
theorem b13_292_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_292_top b13_292 = true :=
  branchOK_of_parts b13_292_tabs_ok
    rfl
    b13_292_integral_ok
    b13_292_c0_ok

/-- Branch `b13_293` passes up to the trim. -/
theorem b13_293_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_293_top b13_293 = true :=
  branchOK_of_parts b13_293_tabs_ok
    rfl
    b13_293_integral_ok
    b13_293_c0_ok

/-- Branch `b13_294` passes up to the trim. -/
theorem b13_294_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_294_top b13_294 = true :=
  branchOK_of_parts b13_294_tabs_ok
    rfl
    b13_294_integral_ok
    b13_294_c0_ok

/-- Branch `b13_295` passes up to the trim. -/
theorem b13_295_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_295_top b13_295 = true :=
  branchOK_of_parts b13_295_tabs_ok
    rfl
    b13_295_integral_ok
    b13_295_c0_ok

/-- Branch `b13_296` passes up to the trim. -/
theorem b13_296_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_296_top b13_296 = true :=
  branchOK_of_parts b13_296_tabs_ok
    rfl
    b13_296_integral_ok
    b13_296_c0_ok

/-- Branch `b13_297` passes up to the trim. -/
theorem b13_297_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_297_top b13_297 = true :=
  branchOK_of_parts b13_297_tabs_ok
    rfl
    b13_297_integral_ok
    b13_297_c0_ok

/-- Branch `b13_298` passes up to the trim. -/
theorem b13_298_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_298_top b13_298 = true :=
  branchOK_of_parts b13_298_tabs_ok
    rfl
    b13_298_integral_ok
    b13_298_c0_ok

/-- Branch `b13_299` passes up to the trim. -/
theorem b13_299_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_299_top b13_299 = true :=
  branchOK_of_parts b13_299_tabs_ok
    rfl
    b13_299_integral_ok
    b13_299_c0_ok

/-- Branch `b13_300` passes up to the trim. -/
theorem b13_300_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_300_top b13_300 = true :=
  branchOK_of_parts b13_300_tabs_ok
    rfl
    b13_300_integral_ok
    b13_300_c0_ok

/-- Branch `b13_301` passes up to the trim. -/
theorem b13_301_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_301_top b13_301 = true :=
  branchOK_of_parts b13_301_tabs_ok
    rfl
    b13_301_integral_ok
    b13_301_c0_ok

/-- Branch `b13_302` passes up to the trim. -/
theorem b13_302_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_302_top b13_302 = true :=
  branchOK_of_parts b13_302_tabs_ok
    rfl
    b13_302_integral_ok
    b13_302_c0_ok

/-- Branch `b13_303` passes up to the trim. -/
theorem b13_303_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_303_top b13_303 = true :=
  branchOK_of_parts b13_303_tabs_ok
    rfl
    b13_303_integral_ok
    b13_303_c0_ok

/-- Branch `b13_304` passes up to the trim. -/
theorem b13_304_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_304_top b13_304 = true :=
  branchOK_of_parts b13_304_tabs_ok
    rfl
    b13_304_integral_ok
    b13_304_c0_ok

/-- Branch `b13_305` passes up to the trim. -/
theorem b13_305_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_305_top b13_305 = true :=
  branchOK_of_parts b13_305_tabs_ok
    rfl
    b13_305_integral_ok
    b13_305_c0_ok

/-- Branch `b13_306` passes up to the trim. -/
theorem b13_306_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_306_top b13_306 = true :=
  branchOK_of_parts b13_306_tabs_ok
    rfl
    b13_306_integral_ok
    b13_306_c0_ok

/-- Branch `b13_307` passes up to the trim. -/
theorem b13_307_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_307_top b13_307 = true :=
  branchOK_of_parts b13_307_tabs_ok
    rfl
    b13_307_integral_ok
    b13_307_c0_ok

/-- Branch `b13_308` passes up to the trim. -/
theorem b13_308_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_308_top b13_308 = true :=
  branchOK_of_parts b13_308_tabs_ok
    rfl
    b13_308_integral_ok
    b13_308_c0_ok

/-- Branch `b13_309` passes up to the trim. -/
theorem b13_309_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_309_top b13_309 = true :=
  branchOK_of_parts b13_309_tabs_ok
    rfl
    b13_309_integral_ok
    b13_309_c0_ok

/-- Branch `b13_310` passes up to the trim. -/
theorem b13_310_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_310_top b13_310 = true :=
  branchOK_of_parts b13_310_tabs_ok
    rfl
    b13_310_integral_ok
    b13_310_c0_ok

/-- Branch `b13_311` passes up to the trim. -/
theorem b13_311_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_311_top b13_311 = true :=
  branchOK_of_parts b13_311_tabs_ok
    rfl
    b13_311_integral_ok
    b13_311_c0_ok

/-- Branch `b13_312` passes up to the trim. -/
theorem b13_312_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_312_top b13_312 = true :=
  branchOK_of_parts b13_312_tabs_ok
    rfl
    b13_312_integral_ok
    b13_312_c0_ok

/-- Branch `b13_313` passes up to the trim. -/
theorem b13_313_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_313_top b13_313 = true :=
  branchOK_of_parts b13_313_tabs_ok
    rfl
    b13_313_integral_ok
    b13_313_c0_ok

/-- Branch `b13_314` passes up to the trim. -/
theorem b13_314_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_314_top b13_314 = true :=
  branchOK_of_parts b13_314_tabs_ok
    rfl
    b13_314_integral_ok
    b13_314_c0_ok

/-- Branch `b13_315` passes up to the trim. -/
theorem b13_315_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_315_top b13_315 = true :=
  branchOK_of_parts b13_315_tabs_ok
    rfl
    b13_315_integral_ok
    b13_315_c0_ok

/-- Branch `b13_316` passes up to the trim. -/
theorem b13_316_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_316_top b13_316 = true :=
  branchOK_of_parts b13_316_tabs_ok
    rfl
    b13_316_integral_ok
    b13_316_c0_ok

/-- Branch `b13_317` passes up to the trim. -/
theorem b13_317_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_317_top b13_317 = true :=
  branchOK_of_parts b13_317_tabs_ok
    rfl
    b13_317_integral_ok
    b13_317_c0_ok

/-- Branch `b13_318` passes up to the trim. -/
theorem b13_318_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_318_top b13_318 = true :=
  branchOK_of_parts b13_318_tabs_ok
    rfl
    b13_318_integral_ok
    b13_318_c0_ok

/-- Branch `b13_319` passes up to the trim. -/
theorem b13_319_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_319_top b13_319 = true :=
  branchOK_of_parts b13_319_tabs_ok
    rfl
    b13_319_integral_ok
    b13_319_c0_ok

/-- Branch `b13_320` passes up to the trim. -/
theorem b13_320_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_320_top b13_320 = true :=
  branchOK_of_parts b13_320_tabs_ok
    rfl
    b13_320_integral_ok
    b13_320_c0_ok

/-- Branch `b13_321` passes up to the trim. -/
theorem b13_321_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_321_top b13_321 = true :=
  branchOK_of_parts b13_321_tabs_ok
    rfl
    b13_321_integral_ok
    b13_321_c0_ok

/-- Branch `b13_322` passes up to the trim. -/
theorem b13_322_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_322_top b13_322 = true :=
  branchOK_of_parts b13_322_tabs_ok
    rfl
    b13_322_integral_ok
    b13_322_c0_ok

/-- Branch `b13_323` passes up to the trim. -/
theorem b13_323_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_323_top b13_323 = true :=
  branchOK_of_parts b13_323_tabs_ok
    rfl
    b13_323_integral_ok
    b13_323_c0_ok

/-- Branch `b13_324` passes up to the trim. -/
theorem b13_324_ok :
    branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ b13_324_top b13_324 = true :=
  branchOK_of_parts b13_324_tabs_ok
    rfl
    b13_324_integral_ok
    b13_324_c0_ok

/-- Top alternatives and branches 0 of band 13. -/
def band13Pairs0 : List (Spec × Branch) := [
  (b13_0_top, b13_0),
  (b13_1_top, b13_1),
  (b13_2_top, b13_2),
  (b13_3_top, b13_3),
  (b13_4_top, b13_4),
  (b13_5_top, b13_5),
  (b13_6_top, b13_6),
  (b13_7_top, b13_7),
  (b13_8_top, b13_8),
  (b13_9_top, b13_9),
  (b13_10_top, b13_10),
  (b13_11_top, b13_11),
  (b13_12_top, b13_12),
  (b13_13_top, b13_13),
  (b13_14_top, b13_14),
  (b13_15_top, b13_15),
  (b13_16_top, b13_16),
  (b13_17_top, b13_17),
  (b13_18_top, b13_18),
  (b13_19_top, b13_19),
  (b13_20_top, b13_20),
  (b13_21_top, b13_21),
  (b13_22_top, b13_22),
  (b13_23_top, b13_23),
  (b13_24_top, b13_24),
  (b13_25_top, b13_25),
  (b13_26_top, b13_26),
  (b13_27_top, b13_27),
  (b13_28_top, b13_28),
  (b13_29_top, b13_29),
  (b13_30_top, b13_30),
  (b13_31_top, b13_31)]

/-- The branches 0 of band 13 pass up to the trim. -/
theorem band13Pairs0_ok :
    ∀ q ∈ band13Pairs0, branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ q.1 q.2 = true :=
  List.forall_mem_cons.mpr <| And.intro b13_0_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_1_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_2_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_3_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_4_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_5_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_6_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_7_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_8_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_9_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_10_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_11_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_12_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_13_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_14_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_15_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_16_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_17_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_18_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_19_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_20_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_21_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_22_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_23_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_24_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_25_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_26_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_27_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_28_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_29_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_30_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_31_ok <|
    List.forall_mem_nil _

/-- Top alternatives and branches 1 of band 13. -/
def band13Pairs1 : List (Spec × Branch) := [
  (b13_32_top, b13_32),
  (b13_33_top, b13_33),
  (b13_34_top, b13_34),
  (b13_35_top, b13_35),
  (b13_36_top, b13_36),
  (b13_37_top, b13_37),
  (b13_38_top, b13_38),
  (b13_39_top, b13_39),
  (b13_40_top, b13_40),
  (b13_41_top, b13_41),
  (b13_42_top, b13_42),
  (b13_43_top, b13_43),
  (b13_44_top, b13_44),
  (b13_45_top, b13_45),
  (b13_46_top, b13_46),
  (b13_47_top, b13_47),
  (b13_48_top, b13_48),
  (b13_49_top, b13_49),
  (b13_50_top, b13_50),
  (b13_51_top, b13_51),
  (b13_52_top, b13_52),
  (b13_53_top, b13_53),
  (b13_54_top, b13_54),
  (b13_55_top, b13_55),
  (b13_56_top, b13_56),
  (b13_57_top, b13_57),
  (b13_58_top, b13_58),
  (b13_59_top, b13_59),
  (b13_60_top, b13_60),
  (b13_61_top, b13_61),
  (b13_62_top, b13_62),
  (b13_63_top, b13_63)]

/-- The branches 1 of band 13 pass up to the trim. -/
theorem band13Pairs1_ok :
    ∀ q ∈ band13Pairs1, branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ q.1 q.2 = true :=
  List.forall_mem_cons.mpr <| And.intro b13_32_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_33_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_34_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_35_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_36_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_37_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_38_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_39_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_40_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_41_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_42_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_43_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_44_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_45_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_46_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_47_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_48_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_49_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_50_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_51_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_52_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_53_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_54_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_55_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_56_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_57_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_58_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_59_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_60_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_61_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_62_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_63_ok <|
    List.forall_mem_nil _

/-- Top alternatives and branches 2 of band 13. -/
def band13Pairs2 : List (Spec × Branch) := [
  (b13_64_top, b13_64),
  (b13_65_top, b13_65),
  (b13_66_top, b13_66),
  (b13_67_top, b13_67),
  (b13_68_top, b13_68),
  (b13_69_top, b13_69),
  (b13_70_top, b13_70),
  (b13_71_top, b13_71),
  (b13_72_top, b13_72),
  (b13_73_top, b13_73),
  (b13_74_top, b13_74),
  (b13_75_top, b13_75),
  (b13_76_top, b13_76),
  (b13_77_top, b13_77),
  (b13_78_top, b13_78),
  (b13_79_top, b13_79),
  (b13_80_top, b13_80),
  (b13_81_top, b13_81),
  (b13_82_top, b13_82),
  (b13_83_top, b13_83),
  (b13_84_top, b13_84),
  (b13_85_top, b13_85),
  (b13_86_top, b13_86),
  (b13_87_top, b13_87),
  (b13_88_top, b13_88),
  (b13_89_top, b13_89),
  (b13_90_top, b13_90),
  (b13_91_top, b13_91),
  (b13_92_top, b13_92),
  (b13_93_top, b13_93),
  (b13_94_top, b13_94),
  (b13_95_top, b13_95)]

/-- The branches 2 of band 13 pass up to the trim. -/
theorem band13Pairs2_ok :
    ∀ q ∈ band13Pairs2, branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ q.1 q.2 = true :=
  List.forall_mem_cons.mpr <| And.intro b13_64_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_65_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_66_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_67_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_68_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_69_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_70_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_71_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_72_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_73_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_74_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_75_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_76_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_77_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_78_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_79_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_80_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_81_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_82_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_83_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_84_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_85_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_86_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_87_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_88_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_89_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_90_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_91_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_92_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_93_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_94_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_95_ok <|
    List.forall_mem_nil _

/-- Top alternatives and branches 3 of band 13. -/
def band13Pairs3 : List (Spec × Branch) := [
  (b13_96_top, b13_96),
  (b13_97_top, b13_97),
  (b13_98_top, b13_98),
  (b13_99_top, b13_99),
  (b13_100_top, b13_100),
  (b13_101_top, b13_101),
  (b13_102_top, b13_102),
  (b13_103_top, b13_103),
  (b13_104_top, b13_104),
  (b13_105_top, b13_105),
  (b13_106_top, b13_106),
  (b13_107_top, b13_107),
  (b13_108_top, b13_108),
  (b13_109_top, b13_109),
  (b13_110_top, b13_110),
  (b13_111_top, b13_111),
  (b13_112_top, b13_112),
  (b13_113_top, b13_113),
  (b13_114_top, b13_114),
  (b13_115_top, b13_115),
  (b13_116_top, b13_116),
  (b13_117_top, b13_117),
  (b13_118_top, b13_118),
  (b13_119_top, b13_119),
  (b13_120_top, b13_120),
  (b13_121_top, b13_121),
  (b13_122_top, b13_122),
  (b13_123_top, b13_123),
  (b13_124_top, b13_124),
  (b13_125_top, b13_125),
  (b13_126_top, b13_126),
  (b13_127_top, b13_127)]

/-- The branches 3 of band 13 pass up to the trim. -/
theorem band13Pairs3_ok :
    ∀ q ∈ band13Pairs3, branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ q.1 q.2 = true :=
  List.forall_mem_cons.mpr <| And.intro b13_96_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_97_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_98_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_99_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_100_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_101_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_102_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_103_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_104_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_105_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_106_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_107_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_108_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_109_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_110_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_111_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_112_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_113_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_114_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_115_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_116_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_117_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_118_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_119_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_120_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_121_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_122_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_123_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_124_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_125_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_126_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_127_ok <|
    List.forall_mem_nil _

/-- Top alternatives and branches 4 of band 13. -/
def band13Pairs4 : List (Spec × Branch) := [
  (b13_128_top, b13_128),
  (b13_129_top, b13_129),
  (b13_130_top, b13_130),
  (b13_131_top, b13_131),
  (b13_132_top, b13_132),
  (b13_133_top, b13_133),
  (b13_134_top, b13_134),
  (b13_135_top, b13_135),
  (b13_136_top, b13_136),
  (b13_137_top, b13_137),
  (b13_138_top, b13_138),
  (b13_139_top, b13_139),
  (b13_140_top, b13_140),
  (b13_141_top, b13_141),
  (b13_142_top, b13_142),
  (b13_143_top, b13_143),
  (b13_144_top, b13_144),
  (b13_145_top, b13_145),
  (b13_146_top, b13_146),
  (b13_147_top, b13_147),
  (b13_148_top, b13_148),
  (b13_149_top, b13_149),
  (b13_150_top, b13_150),
  (b13_151_top, b13_151),
  (b13_152_top, b13_152),
  (b13_153_top, b13_153),
  (b13_154_top, b13_154),
  (b13_155_top, b13_155),
  (b13_156_top, b13_156),
  (b13_157_top, b13_157),
  (b13_158_top, b13_158),
  (b13_159_top, b13_159)]

/-- The branches 4 of band 13 pass up to the trim. -/
theorem band13Pairs4_ok :
    ∀ q ∈ band13Pairs4, branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ q.1 q.2 = true :=
  List.forall_mem_cons.mpr <| And.intro b13_128_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_129_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_130_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_131_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_132_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_133_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_134_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_135_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_136_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_137_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_138_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_139_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_140_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_141_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_142_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_143_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_144_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_145_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_146_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_147_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_148_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_149_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_150_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_151_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_152_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_153_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_154_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_155_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_156_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_157_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_158_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_159_ok <|
    List.forall_mem_nil _

/-- Top alternatives and branches 5 of band 13. -/
def band13Pairs5 : List (Spec × Branch) := [
  (b13_160_top, b13_160),
  (b13_161_top, b13_161),
  (b13_162_top, b13_162),
  (b13_163_top, b13_163),
  (b13_164_top, b13_164),
  (b13_165_top, b13_165),
  (b13_166_top, b13_166),
  (b13_167_top, b13_167),
  (b13_168_top, b13_168),
  (b13_169_top, b13_169),
  (b13_170_top, b13_170),
  (b13_171_top, b13_171),
  (b13_172_top, b13_172),
  (b13_173_top, b13_173),
  (b13_174_top, b13_174),
  (b13_175_top, b13_175),
  (b13_176_top, b13_176),
  (b13_177_top, b13_177),
  (b13_178_top, b13_178),
  (b13_179_top, b13_179),
  (b13_180_top, b13_180),
  (b13_181_top, b13_181),
  (b13_182_top, b13_182),
  (b13_183_top, b13_183),
  (b13_184_top, b13_184),
  (b13_185_top, b13_185),
  (b13_186_top, b13_186),
  (b13_187_top, b13_187),
  (b13_188_top, b13_188),
  (b13_189_top, b13_189),
  (b13_190_top, b13_190),
  (b13_191_top, b13_191)]

/-- The branches 5 of band 13 pass up to the trim. -/
theorem band13Pairs5_ok :
    ∀ q ∈ band13Pairs5, branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ q.1 q.2 = true :=
  List.forall_mem_cons.mpr <| And.intro b13_160_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_161_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_162_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_163_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_164_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_165_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_166_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_167_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_168_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_169_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_170_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_171_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_172_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_173_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_174_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_175_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_176_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_177_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_178_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_179_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_180_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_181_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_182_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_183_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_184_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_185_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_186_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_187_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_188_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_189_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_190_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_191_ok <|
    List.forall_mem_nil _

/-- Top alternatives and branches 6 of band 13. -/
def band13Pairs6 : List (Spec × Branch) := [
  (b13_192_top, b13_192),
  (b13_193_top, b13_193),
  (b13_194_top, b13_194),
  (b13_195_top, b13_195),
  (b13_196_top, b13_196),
  (b13_197_top, b13_197),
  (b13_198_top, b13_198),
  (b13_199_top, b13_199),
  (b13_200_top, b13_200),
  (b13_201_top, b13_201),
  (b13_202_top, b13_202),
  (b13_203_top, b13_203),
  (b13_204_top, b13_204),
  (b13_205_top, b13_205),
  (b13_206_top, b13_206),
  (b13_207_top, b13_207),
  (b13_208_top, b13_208),
  (b13_209_top, b13_209),
  (b13_210_top, b13_210),
  (b13_211_top, b13_211),
  (b13_212_top, b13_212),
  (b13_213_top, b13_213),
  (b13_214_top, b13_214),
  (b13_215_top, b13_215),
  (b13_216_top, b13_216),
  (b13_217_top, b13_217),
  (b13_218_top, b13_218),
  (b13_219_top, b13_219),
  (b13_220_top, b13_220),
  (b13_221_top, b13_221),
  (b13_222_top, b13_222),
  (b13_223_top, b13_223)]

/-- The branches 6 of band 13 pass up to the trim. -/
theorem band13Pairs6_ok :
    ∀ q ∈ band13Pairs6, branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ q.1 q.2 = true :=
  List.forall_mem_cons.mpr <| And.intro b13_192_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_193_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_194_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_195_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_196_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_197_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_198_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_199_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_200_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_201_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_202_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_203_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_204_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_205_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_206_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_207_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_208_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_209_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_210_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_211_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_212_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_213_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_214_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_215_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_216_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_217_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_218_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_219_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_220_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_221_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_222_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_223_ok <|
    List.forall_mem_nil _

/-- Top alternatives and branches 7 of band 13. -/
def band13Pairs7 : List (Spec × Branch) := [
  (b13_224_top, b13_224),
  (b13_225_top, b13_225),
  (b13_226_top, b13_226),
  (b13_227_top, b13_227),
  (b13_228_top, b13_228),
  (b13_229_top, b13_229),
  (b13_230_top, b13_230),
  (b13_231_top, b13_231),
  (b13_232_top, b13_232),
  (b13_233_top, b13_233),
  (b13_234_top, b13_234),
  (b13_235_top, b13_235),
  (b13_236_top, b13_236),
  (b13_237_top, b13_237),
  (b13_238_top, b13_238),
  (b13_239_top, b13_239),
  (b13_240_top, b13_240),
  (b13_241_top, b13_241),
  (b13_242_top, b13_242),
  (b13_243_top, b13_243),
  (b13_244_top, b13_244),
  (b13_245_top, b13_245),
  (b13_246_top, b13_246),
  (b13_247_top, b13_247),
  (b13_248_top, b13_248),
  (b13_249_top, b13_249),
  (b13_250_top, b13_250),
  (b13_251_top, b13_251),
  (b13_252_top, b13_252),
  (b13_253_top, b13_253),
  (b13_254_top, b13_254),
  (b13_255_top, b13_255)]

/-- The branches 7 of band 13 pass up to the trim. -/
theorem band13Pairs7_ok :
    ∀ q ∈ band13Pairs7, branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ q.1 q.2 = true :=
  List.forall_mem_cons.mpr <| And.intro b13_224_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_225_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_226_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_227_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_228_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_229_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_230_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_231_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_232_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_233_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_234_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_235_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_236_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_237_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_238_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_239_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_240_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_241_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_242_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_243_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_244_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_245_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_246_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_247_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_248_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_249_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_250_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_251_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_252_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_253_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_254_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_255_ok <|
    List.forall_mem_nil _

/-- Top alternatives and branches 8 of band 13. -/
def band13Pairs8 : List (Spec × Branch) := [
  (b13_256_top, b13_256),
  (b13_257_top, b13_257),
  (b13_258_top, b13_258),
  (b13_259_top, b13_259),
  (b13_260_top, b13_260),
  (b13_261_top, b13_261),
  (b13_262_top, b13_262),
  (b13_263_top, b13_263),
  (b13_264_top, b13_264),
  (b13_265_top, b13_265),
  (b13_266_top, b13_266),
  (b13_267_top, b13_267),
  (b13_268_top, b13_268),
  (b13_269_top, b13_269),
  (b13_270_top, b13_270),
  (b13_271_top, b13_271),
  (b13_272_top, b13_272),
  (b13_273_top, b13_273),
  (b13_274_top, b13_274),
  (b13_275_top, b13_275),
  (b13_276_top, b13_276),
  (b13_277_top, b13_277),
  (b13_278_top, b13_278),
  (b13_279_top, b13_279),
  (b13_280_top, b13_280),
  (b13_281_top, b13_281),
  (b13_282_top, b13_282),
  (b13_283_top, b13_283),
  (b13_284_top, b13_284),
  (b13_285_top, b13_285),
  (b13_286_top, b13_286),
  (b13_287_top, b13_287)]

/-- The branches 8 of band 13 pass up to the trim. -/
theorem band13Pairs8_ok :
    ∀ q ∈ band13Pairs8, branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ q.1 q.2 = true :=
  List.forall_mem_cons.mpr <| And.intro b13_256_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_257_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_258_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_259_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_260_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_261_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_262_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_263_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_264_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_265_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_266_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_267_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_268_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_269_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_270_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_271_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_272_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_273_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_274_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_275_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_276_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_277_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_278_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_279_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_280_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_281_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_282_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_283_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_284_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_285_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_286_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_287_ok <|
    List.forall_mem_nil _

/-- Top alternatives and branches 9 of band 13. -/
def band13Pairs9 : List (Spec × Branch) := [
  (b13_288_top, b13_288),
  (b13_289_top, b13_289),
  (b13_290_top, b13_290),
  (b13_291_top, b13_291),
  (b13_292_top, b13_292),
  (b13_293_top, b13_293),
  (b13_294_top, b13_294),
  (b13_295_top, b13_295),
  (b13_296_top, b13_296),
  (b13_297_top, b13_297),
  (b13_298_top, b13_298),
  (b13_299_top, b13_299),
  (b13_300_top, b13_300),
  (b13_301_top, b13_301),
  (b13_302_top, b13_302),
  (b13_303_top, b13_303),
  (b13_304_top, b13_304),
  (b13_305_top, b13_305),
  (b13_306_top, b13_306),
  (b13_307_top, b13_307),
  (b13_308_top, b13_308),
  (b13_309_top, b13_309),
  (b13_310_top, b13_310),
  (b13_311_top, b13_311),
  (b13_312_top, b13_312),
  (b13_313_top, b13_313),
  (b13_314_top, b13_314),
  (b13_315_top, b13_315),
  (b13_316_top, b13_316),
  (b13_317_top, b13_317),
  (b13_318_top, b13_318),
  (b13_319_top, b13_319)]

/-- The branches 9 of band 13 pass up to the trim. -/
theorem band13Pairs9_ok :
    ∀ q ∈ band13Pairs9, branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ q.1 q.2 = true :=
  List.forall_mem_cons.mpr <| And.intro b13_288_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_289_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_290_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_291_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_292_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_293_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_294_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_295_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_296_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_297_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_298_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_299_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_300_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_301_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_302_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_303_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_304_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_305_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_306_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_307_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_308_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_309_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_310_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_311_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_312_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_313_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_314_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_315_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_316_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_317_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_318_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_319_ok <|
    List.forall_mem_nil _

/-- Top alternatives and branches 10 of band 13. -/
def band13Pairs10 : List (Spec × Branch) := [
  (b13_320_top, b13_320),
  (b13_321_top, b13_321),
  (b13_322_top, b13_322),
  (b13_323_top, b13_323),
  (b13_324_top, b13_324)]

/-- The branches 10 of band 13 pass up to the trim. -/
theorem band13Pairs10_ok :
    ∀ q ∈ band13Pairs10, branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ q.1 q.2 = true :=
  List.forall_mem_cons.mpr <| And.intro b13_320_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_321_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_322_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_323_ok <|
    List.forall_mem_cons.mpr <| And.intro b13_324_ok <|
    List.forall_mem_nil _

/-- The top alternatives and branches of band 13. -/
def band13Pairs : List (Spec × Branch) :=
  band13Pairs0 ++
  (band13Pairs1 ++
  (band13Pairs2 ++
  (band13Pairs3 ++
  (band13Pairs4 ++
  (band13Pairs5 ++
  (band13Pairs6 ++
  (band13Pairs7 ++
  (band13Pairs8 ++
  (band13Pairs9 ++
  band13Pairs10)))))))))

/-- The listed tops of band 13 are its top alternatives. -/
theorem band13_tops :
    specsSame (topSpecs 360360 13) (band13Pairs.map Prod.fst) = true := by
  decide +kernel

/-- Every top alternative of band 13 has a branch passing up to the trim. -/
theorem band13_branches :
    ∀ tp ∈ topSpecs 360360 13,
      ∃ b, branchOK 360360 13 ⟨42367060056321, 999999999999999⟩ tp b = true :=
  exists_branchOK band13_tops
    (List.forall_mem_append.mpr <| And.intro band13Pairs0_ok <|
    List.forall_mem_append.mpr <| And.intro band13Pairs1_ok <|
    List.forall_mem_append.mpr <| And.intro band13Pairs2_ok <|
    List.forall_mem_append.mpr <| And.intro band13Pairs3_ok <|
    List.forall_mem_append.mpr <| And.intro band13Pairs4_ok <|
    List.forall_mem_append.mpr <| And.intro band13Pairs5_ok <|
    List.forall_mem_append.mpr <| And.intro band13Pairs6_ok <|
    List.forall_mem_append.mpr <| And.intro band13Pairs7_ok <|
    List.forall_mem_append.mpr <| And.intro band13Pairs8_ok <|
    List.forall_mem_append.mpr <| And.intro band13Pairs9_ok <|
    band13Pairs10_ok)

end Erdos361.Certificates.BandsCoupled
