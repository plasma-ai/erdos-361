module

public import Erdos361.Certificates.BandsCoupled.BranchSound
public import Erdos361.Certificates.BandsCoupled.Band14Check0
public import Erdos361.Certificates.BandsCoupled.Band14Check1

/-! # The coupled certificate of band 14 -/

@[expose] public section

namespace Erdos361.Certificates.BandsCoupled

/-- Branch `b14_0` passes up to the trim. -/
theorem b14_0_ok :
    branchOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_0_top b14_0 = true :=
  branchOK_of_parts b14_0_tabs_ok
    rfl
    b14_0_integral_ok
    b14_0_c0_ok

/-- Branch `b14_1` passes up to the trim. -/
theorem b14_1_ok :
    branchOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_1_top b14_1 = true :=
  branchOK_of_parts b14_1_tabs_ok
    rfl
    b14_1_integral_ok
    (cellsOK_append (mid := ⟨1139, 2693375⟩) b14_1_c0_ok rfl
      (cellsOK_append (mid := ⟨4573, 8683199⟩) b14_1_c1_ok rfl
      (cellsOK_append (mid := ⟨221, 304191⟩) b14_1_c2_ok rfl
      (cellsOK_append (mid := ⟨17, 13439⟩) b14_1_c3_ok rfl
      b14_1_c4_ok))))

/-- Branch `b14_2` passes up to the trim. -/
theorem b14_2_ok :
    branchOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_2_top b14_2 = true :=
  branchOK_of_parts b14_2_tabs_ok
    rfl
    b14_2_integral_ok
    b14_2_c0_ok

/-- Branch `b14_3` passes up to the trim. -/
theorem b14_3_ok :
    branchOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_3_top b14_3 = true :=
  branchOK_of_parts b14_3_tabs_ok
    rfl
    b14_3_integral_ok
    b14_3_c0_ok

/-- Branch `b14_4` passes up to the trim. -/
theorem b14_4_ok :
    branchOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_4_top b14_4 = true :=
  branchOK_of_parts b14_4_tabs_ok
    rfl
    b14_4_integral_ok
    b14_4_c0_ok

/-- Branch `b14_5` passes up to the trim. -/
theorem b14_5_ok :
    branchOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_5_top b14_5 = true :=
  branchOK_of_parts b14_5_tabs_ok
    rfl
    b14_5_integral_ok
    b14_5_c0_ok

/-- Branch `b14_6` passes up to the trim. -/
theorem b14_6_ok :
    branchOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_6_top b14_6 = true :=
  branchOK_of_parts b14_6_tabs_ok
    rfl
    b14_6_integral_ok
    b14_6_c0_ok

/-- Branch `b14_7` passes up to the trim. -/
theorem b14_7_ok :
    branchOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_7_top b14_7 = true :=
  branchOK_of_parts b14_7_tabs_ok
    rfl
    b14_7_integral_ok
    b14_7_c0_ok

/-- Branch `b14_8` passes up to the trim. -/
theorem b14_8_ok :
    branchOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_8_top b14_8 = true :=
  branchOK_of_parts b14_8_tabs_ok
    rfl
    b14_8_integral_ok
    b14_8_c0_ok

/-- Branch `b14_9` passes up to the trim. -/
theorem b14_9_ok :
    branchOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_9_top b14_9 = true :=
  branchOK_of_parts b14_9_tabs_ok
    rfl
    b14_9_integral_ok
    b14_9_c0_ok

/-- Branch `b14_10` passes up to the trim. -/
theorem b14_10_ok :
    branchOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_10_top b14_10 = true :=
  branchOK_of_parts b14_10_tabs_ok
    rfl
    b14_10_integral_ok
    b14_10_c0_ok

/-- Branch `b14_11` passes up to the trim. -/
theorem b14_11_ok :
    branchOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_11_top b14_11 = true :=
  branchOK_of_parts b14_11_tabs_ok
    rfl
    b14_11_integral_ok
    b14_11_c0_ok

/-- Branch `b14_12` passes up to the trim. -/
theorem b14_12_ok :
    branchOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_12_top b14_12 = true :=
  branchOK_of_parts b14_12_tabs_ok
    rfl
    b14_12_integral_ok
    b14_12_c0_ok

/-- Branch `b14_13` passes up to the trim. -/
theorem b14_13_ok :
    branchOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_13_top b14_13 = true :=
  branchOK_of_parts b14_13_tabs_ok
    rfl
    b14_13_integral_ok
    b14_13_c0_ok

/-- Branch `b14_14` passes up to the trim. -/
theorem b14_14_ok :
    branchOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_14_top b14_14 = true :=
  branchOK_of_parts b14_14_tabs_ok
    rfl
    b14_14_integral_ok
    b14_14_c0_ok

/-- Branch `b14_15` passes up to the trim. -/
theorem b14_15_ok :
    branchOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_15_top b14_15 = true :=
  branchOK_of_parts b14_15_tabs_ok
    rfl
    b14_15_integral_ok
    b14_15_c0_ok

/-- Branch `b14_16` passes up to the trim. -/
theorem b14_16_ok :
    branchOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_16_top b14_16 = true :=
  branchOK_of_parts b14_16_tabs_ok
    rfl
    b14_16_integral_ok
    b14_16_c0_ok

/-- Branch `b14_17` passes up to the trim. -/
theorem b14_17_ok :
    branchOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_17_top b14_17 = true :=
  branchOK_of_parts b14_17_tabs_ok
    rfl
    b14_17_integral_ok
    b14_17_c0_ok

/-- Branch `b14_18` passes up to the trim. -/
theorem b14_18_ok :
    branchOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_18_top b14_18 = true :=
  branchOK_of_parts b14_18_tabs_ok
    rfl
    b14_18_integral_ok
    b14_18_c0_ok

/-- Branch `b14_19` passes up to the trim. -/
theorem b14_19_ok :
    branchOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_19_top b14_19 = true :=
  branchOK_of_parts b14_19_tabs_ok
    rfl
    b14_19_integral_ok
    b14_19_c0_ok

/-- Branch `b14_20` passes up to the trim. -/
theorem b14_20_ok :
    branchOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_20_top b14_20 = true :=
  branchOK_of_parts b14_20_tabs_ok
    rfl
    b14_20_integral_ok
    b14_20_c0_ok

/-- Branch `b14_21` passes up to the trim. -/
theorem b14_21_ok :
    branchOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_21_top b14_21 = true :=
  branchOK_of_parts b14_21_tabs_ok
    rfl
    b14_21_integral_ok
    b14_21_c0_ok

/-- Branch `b14_22` passes up to the trim. -/
theorem b14_22_ok :
    branchOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_22_top b14_22 = true :=
  branchOK_of_parts b14_22_tabs_ok
    rfl
    b14_22_integral_ok
    b14_22_c0_ok

/-- Branch `b14_23` passes up to the trim. -/
theorem b14_23_ok :
    branchOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_23_top b14_23 = true :=
  branchOK_of_parts b14_23_tabs_ok
    rfl
    b14_23_integral_ok
    b14_23_c0_ok

/-- Branch `b14_24` passes up to the trim. -/
theorem b14_24_ok :
    branchOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_24_top b14_24 = true :=
  branchOK_of_parts b14_24_tabs_ok
    rfl
    b14_24_integral_ok
    b14_24_c0_ok

/-- Branch `b14_25` passes up to the trim. -/
theorem b14_25_ok :
    branchOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_25_top b14_25 = true :=
  branchOK_of_parts b14_25_tabs_ok
    rfl
    b14_25_integral_ok
    b14_25_c0_ok

/-- Branch `b14_26` passes up to the trim. -/
theorem b14_26_ok :
    branchOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_26_top b14_26 = true :=
  branchOK_of_parts b14_26_tabs_ok
    rfl
    b14_26_integral_ok
    b14_26_c0_ok

/-- Branch `b14_27` passes up to the trim. -/
theorem b14_27_ok :
    branchOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_27_top b14_27 = true :=
  branchOK_of_parts b14_27_tabs_ok
    rfl
    b14_27_integral_ok
    b14_27_c0_ok

/-- Branch `b14_28` passes up to the trim. -/
theorem b14_28_ok :
    branchOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_28_top b14_28 = true :=
  branchOK_of_parts b14_28_tabs_ok
    rfl
    b14_28_integral_ok
    b14_28_c0_ok

/-- Branch `b14_29` passes up to the trim. -/
theorem b14_29_ok :
    branchOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_29_top b14_29 = true :=
  branchOK_of_parts b14_29_tabs_ok
    rfl
    b14_29_integral_ok
    b14_29_c0_ok

/-- Branch `b14_30` passes up to the trim. -/
theorem b14_30_ok :
    branchOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_30_top b14_30 = true :=
  branchOK_of_parts b14_30_tabs_ok
    rfl
    b14_30_integral_ok
    b14_30_c0_ok

/-- Branch `b14_31` passes up to the trim. -/
theorem b14_31_ok :
    branchOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_31_top b14_31 = true :=
  branchOK_of_parts b14_31_tabs_ok
    rfl
    b14_31_integral_ok
    b14_31_c0_ok

/-- Branch `b14_32` passes up to the trim. -/
theorem b14_32_ok :
    branchOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_32_top b14_32 = true :=
  branchOK_of_parts b14_32_tabs_ok
    rfl
    b14_32_integral_ok
    b14_32_c0_ok

/-- Branch `b14_33` passes up to the trim. -/
theorem b14_33_ok :
    branchOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_33_top b14_33 = true :=
  branchOK_of_parts b14_33_tabs_ok
    rfl
    b14_33_integral_ok
    b14_33_c0_ok

/-- Branch `b14_34` passes up to the trim. -/
theorem b14_34_ok :
    branchOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_34_top b14_34 = true :=
  branchOK_of_parts b14_34_tabs_ok
    rfl
    b14_34_integral_ok
    b14_34_c0_ok

/-- Branch `b14_35` passes up to the trim. -/
theorem b14_35_ok :
    branchOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_35_top b14_35 = true :=
  branchOK_of_parts b14_35_tabs_ok
    rfl
    b14_35_integral_ok
    b14_35_c0_ok

/-- Branch `b14_36` passes up to the trim. -/
theorem b14_36_ok :
    branchOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_36_top b14_36 = true :=
  branchOK_of_parts b14_36_tabs_ok
    rfl
    b14_36_integral_ok
    b14_36_c0_ok

/-- Branch `b14_37` passes up to the trim. -/
theorem b14_37_ok :
    branchOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_37_top b14_37 = true :=
  branchOK_of_parts b14_37_tabs_ok
    rfl
    b14_37_integral_ok
    b14_37_c0_ok

/-- Branch `b14_38` passes up to the trim. -/
theorem b14_38_ok :
    branchOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_38_top b14_38 = true :=
  branchOK_of_parts b14_38_tabs_ok
    rfl
    b14_38_integral_ok
    b14_38_c0_ok

/-- Branch `b14_39` passes up to the trim. -/
theorem b14_39_ok :
    branchOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_39_top b14_39 = true :=
  branchOK_of_parts b14_39_tabs_ok
    rfl
    b14_39_integral_ok
    b14_39_c0_ok

/-- Branch `b14_40` passes up to the trim. -/
theorem b14_40_ok :
    branchOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_40_top b14_40 = true :=
  branchOK_of_parts b14_40_tabs_ok
    rfl
    b14_40_integral_ok
    b14_40_c0_ok

/-- Branch `b14_41` passes up to the trim. -/
theorem b14_41_ok :
    branchOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_41_top b14_41 = true :=
  branchOK_of_parts b14_41_tabs_ok
    rfl
    b14_41_integral_ok
    b14_41_c0_ok

/-- Branch `b14_42` passes up to the trim. -/
theorem b14_42_ok :
    branchOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_42_top b14_42 = true :=
  branchOK_of_parts b14_42_tabs_ok
    rfl
    b14_42_integral_ok
    b14_42_c0_ok

/-- Branch `b14_43` passes up to the trim. -/
theorem b14_43_ok :
    branchOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_43_top b14_43 = true :=
  branchOK_of_parts b14_43_tabs_ok
    rfl
    b14_43_integral_ok
    b14_43_c0_ok

/-- Branch `b14_44` passes up to the trim. -/
theorem b14_44_ok :
    branchOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_44_top b14_44 = true :=
  branchOK_of_parts b14_44_tabs_ok
    rfl
    b14_44_integral_ok
    b14_44_c0_ok

/-- Branch `b14_45` passes up to the trim. -/
theorem b14_45_ok :
    branchOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_45_top b14_45 = true :=
  branchOK_of_parts b14_45_tabs_ok
    rfl
    b14_45_integral_ok
    b14_45_c0_ok

/-- Branch `b14_46` passes up to the trim. -/
theorem b14_46_ok :
    branchOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_46_top b14_46 = true :=
  branchOK_of_parts b14_46_tabs_ok
    rfl
    b14_46_integral_ok
    b14_46_c0_ok

/-- Branch `b14_47` passes up to the trim. -/
theorem b14_47_ok :
    branchOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_47_top b14_47 = true :=
  branchOK_of_parts b14_47_tabs_ok
    rfl
    b14_47_integral_ok
    b14_47_c0_ok

/-- Branch `b14_48` passes up to the trim. -/
theorem b14_48_ok :
    branchOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_48_top b14_48 = true :=
  branchOK_of_parts b14_48_tabs_ok
    rfl
    b14_48_integral_ok
    b14_48_c0_ok

/-- Branch `b14_49` passes up to the trim. -/
theorem b14_49_ok :
    branchOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_49_top b14_49 = true :=
  branchOK_of_parts b14_49_tabs_ok
    rfl
    b14_49_integral_ok
    b14_49_c0_ok

/-- Branch `b14_50` passes up to the trim. -/
theorem b14_50_ok :
    branchOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_50_top b14_50 = true :=
  branchOK_of_parts b14_50_tabs_ok
    rfl
    b14_50_integral_ok
    b14_50_c0_ok

/-- Branch `b14_51` passes up to the trim. -/
theorem b14_51_ok :
    branchOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_51_top b14_51 = true :=
  branchOK_of_parts b14_51_tabs_ok
    rfl
    b14_51_integral_ok
    b14_51_c0_ok

/-- Branch `b14_52` passes up to the trim. -/
theorem b14_52_ok :
    branchOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_52_top b14_52 = true :=
  branchOK_of_parts b14_52_tabs_ok
    rfl
    b14_52_integral_ok
    b14_52_c0_ok

/-- Branch `b14_53` passes up to the trim. -/
theorem b14_53_ok :
    branchOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_53_top b14_53 = true :=
  branchOK_of_parts b14_53_tabs_ok
    rfl
    b14_53_integral_ok
    b14_53_c0_ok

/-- Branch `b14_54` passes up to the trim. -/
theorem b14_54_ok :
    branchOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_54_top b14_54 = true :=
  branchOK_of_parts b14_54_tabs_ok
    rfl
    b14_54_integral_ok
    b14_54_c0_ok

/-- Branch `b14_55` passes up to the trim. -/
theorem b14_55_ok :
    branchOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_55_top b14_55 = true :=
  branchOK_of_parts b14_55_tabs_ok
    rfl
    b14_55_integral_ok
    b14_55_c0_ok

/-- Branch `b14_56` passes up to the trim. -/
theorem b14_56_ok :
    branchOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_56_top b14_56 = true :=
  branchOK_of_parts b14_56_tabs_ok
    rfl
    b14_56_integral_ok
    b14_56_c0_ok

/-- Branch `b14_57` passes up to the trim. -/
theorem b14_57_ok :
    branchOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_57_top b14_57 = true :=
  branchOK_of_parts b14_57_tabs_ok
    rfl
    b14_57_integral_ok
    b14_57_c0_ok

/-- Branch `b14_58` passes up to the trim. -/
theorem b14_58_ok :
    branchOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_58_top b14_58 = true :=
  branchOK_of_parts b14_58_tabs_ok
    rfl
    b14_58_integral_ok
    b14_58_c0_ok

/-- Branch `b14_59` passes up to the trim. -/
theorem b14_59_ok :
    branchOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_59_top b14_59 = true :=
  branchOK_of_parts b14_59_tabs_ok
    rfl
    b14_59_integral_ok
    b14_59_c0_ok

/-- Branch `b14_60` passes up to the trim. -/
theorem b14_60_ok :
    branchOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_60_top b14_60 = true :=
  branchOK_of_parts b14_60_tabs_ok
    rfl
    b14_60_integral_ok
    b14_60_c0_ok

/-- Branch `b14_61` passes up to the trim. -/
theorem b14_61_ok :
    branchOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_61_top b14_61 = true :=
  branchOK_of_parts b14_61_tabs_ok
    rfl
    b14_61_integral_ok
    b14_61_c0_ok

/-- Branch `b14_62` passes up to the trim. -/
theorem b14_62_ok :
    branchOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_62_top b14_62 = true :=
  branchOK_of_parts b14_62_tabs_ok
    rfl
    b14_62_integral_ok
    b14_62_c0_ok

/-- Branch `b14_63` passes up to the trim. -/
theorem b14_63_ok :
    branchOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_63_top b14_63 = true :=
  branchOK_of_parts b14_63_tabs_ok
    rfl
    b14_63_integral_ok
    b14_63_c0_ok

/-- Branch `b14_64` passes up to the trim. -/
theorem b14_64_ok :
    branchOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_64_top b14_64 = true :=
  branchOK_of_parts b14_64_tabs_ok
    rfl
    b14_64_integral_ok
    b14_64_c0_ok

/-- Branch `b14_65` passes up to the trim. -/
theorem b14_65_ok :
    branchOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_65_top b14_65 = true :=
  branchOK_of_parts b14_65_tabs_ok
    rfl
    b14_65_integral_ok
    b14_65_c0_ok

/-- Branch `b14_66` passes up to the trim. -/
theorem b14_66_ok :
    branchOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_66_top b14_66 = true :=
  branchOK_of_parts b14_66_tabs_ok
    rfl
    b14_66_integral_ok
    b14_66_c0_ok

/-- Branch `b14_67` passes up to the trim. -/
theorem b14_67_ok :
    branchOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_67_top b14_67 = true :=
  branchOK_of_parts b14_67_tabs_ok
    rfl
    b14_67_integral_ok
    b14_67_c0_ok

/-- Branch `b14_68` passes up to the trim. -/
theorem b14_68_ok :
    branchOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_68_top b14_68 = true :=
  branchOK_of_parts b14_68_tabs_ok
    rfl
    b14_68_integral_ok
    b14_68_c0_ok

/-- Branch `b14_69` passes up to the trim. -/
theorem b14_69_ok :
    branchOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_69_top b14_69 = true :=
  branchOK_of_parts b14_69_tabs_ok
    rfl
    b14_69_integral_ok
    b14_69_c0_ok

/-- Branch `b14_70` passes up to the trim. -/
theorem b14_70_ok :
    branchOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_70_top b14_70 = true :=
  branchOK_of_parts b14_70_tabs_ok
    rfl
    b14_70_integral_ok
    b14_70_c0_ok

/-- Branch `b14_71` passes up to the trim. -/
theorem b14_71_ok :
    branchOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_71_top b14_71 = true :=
  branchOK_of_parts b14_71_tabs_ok
    rfl
    b14_71_integral_ok
    b14_71_c0_ok

/-- Branch `b14_72` passes up to the trim. -/
theorem b14_72_ok :
    branchOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_72_top b14_72 = true :=
  branchOK_of_parts b14_72_tabs_ok
    rfl
    b14_72_integral_ok
    b14_72_c0_ok

/-- Branch `b14_73` passes up to the trim. -/
theorem b14_73_ok :
    branchOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_73_top b14_73 = true :=
  branchOK_of_parts b14_73_tabs_ok
    rfl
    b14_73_integral_ok
    b14_73_c0_ok

/-- Branch `b14_74` passes up to the trim. -/
theorem b14_74_ok :
    branchOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_74_top b14_74 = true :=
  branchOK_of_parts b14_74_tabs_ok
    rfl
    b14_74_integral_ok
    b14_74_c0_ok

/-- Branch `b14_75` passes up to the trim. -/
theorem b14_75_ok :
    branchOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_75_top b14_75 = true :=
  branchOK_of_parts b14_75_tabs_ok
    rfl
    b14_75_integral_ok
    b14_75_c0_ok

/-- Branch `b14_76` passes up to the trim. -/
theorem b14_76_ok :
    branchOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_76_top b14_76 = true :=
  branchOK_of_parts b14_76_tabs_ok
    rfl
    b14_76_integral_ok
    b14_76_c0_ok

/-- Branch `b14_77` passes up to the trim. -/
theorem b14_77_ok :
    branchOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_77_top b14_77 = true :=
  branchOK_of_parts b14_77_tabs_ok
    rfl
    b14_77_integral_ok
    b14_77_c0_ok

/-- Branch `b14_78` passes up to the trim. -/
theorem b14_78_ok :
    branchOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_78_top b14_78 = true :=
  branchOK_of_parts b14_78_tabs_ok
    rfl
    b14_78_integral_ok
    b14_78_c0_ok

/-- Branch `b14_79` passes up to the trim. -/
theorem b14_79_ok :
    branchOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_79_top b14_79 = true :=
  branchOK_of_parts b14_79_tabs_ok
    rfl
    b14_79_integral_ok
    b14_79_c0_ok

/-- Branch `b14_80` passes up to the trim. -/
theorem b14_80_ok :
    branchOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_80_top b14_80 = true :=
  branchOK_of_parts b14_80_tabs_ok
    rfl
    b14_80_integral_ok
    b14_80_c0_ok

/-- Branch `b14_81` passes up to the trim. -/
theorem b14_81_ok :
    branchOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_81_top b14_81 = true :=
  branchOK_of_parts b14_81_tabs_ok
    rfl
    b14_81_integral_ok
    b14_81_c0_ok

/-- Branch `b14_82` passes up to the trim. -/
theorem b14_82_ok :
    branchOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_82_top b14_82 = true :=
  branchOK_of_parts b14_82_tabs_ok
    rfl
    b14_82_integral_ok
    b14_82_c0_ok

/-- Branch `b14_83` passes up to the trim. -/
theorem b14_83_ok :
    branchOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_83_top b14_83 = true :=
  branchOK_of_parts b14_83_tabs_ok
    rfl
    b14_83_integral_ok
    b14_83_c0_ok

/-- Branch `b14_84` passes up to the trim. -/
theorem b14_84_ok :
    branchOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_84_top b14_84 = true :=
  branchOK_of_parts b14_84_tabs_ok
    rfl
    b14_84_integral_ok
    b14_84_c0_ok

/-- Branch `b14_85` passes up to the trim. -/
theorem b14_85_ok :
    branchOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_85_top b14_85 = true :=
  branchOK_of_parts b14_85_tabs_ok
    rfl
    b14_85_integral_ok
    b14_85_c0_ok

/-- Branch `b14_86` passes up to the trim. -/
theorem b14_86_ok :
    branchOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_86_top b14_86 = true :=
  branchOK_of_parts b14_86_tabs_ok
    rfl
    b14_86_integral_ok
    b14_86_c0_ok

/-- Branch `b14_87` passes up to the trim. -/
theorem b14_87_ok :
    branchOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_87_top b14_87 = true :=
  branchOK_of_parts b14_87_tabs_ok
    rfl
    b14_87_integral_ok
    b14_87_c0_ok

/-- Branch `b14_88` passes up to the trim. -/
theorem b14_88_ok :
    branchOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_88_top b14_88 = true :=
  branchOK_of_parts b14_88_tabs_ok
    rfl
    b14_88_integral_ok
    b14_88_c0_ok

/-- Branch `b14_89` passes up to the trim. -/
theorem b14_89_ok :
    branchOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_89_top b14_89 = true :=
  branchOK_of_parts b14_89_tabs_ok
    rfl
    b14_89_integral_ok
    b14_89_c0_ok

/-- Branch `b14_90` passes up to the trim. -/
theorem b14_90_ok :
    branchOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_90_top b14_90 = true :=
  branchOK_of_parts b14_90_tabs_ok
    rfl
    b14_90_integral_ok
    b14_90_c0_ok

/-- Branch `b14_91` passes up to the trim. -/
theorem b14_91_ok :
    branchOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_91_top b14_91 = true :=
  branchOK_of_parts b14_91_tabs_ok
    rfl
    b14_91_integral_ok
    b14_91_c0_ok

/-- Branch `b14_92` passes up to the trim. -/
theorem b14_92_ok :
    branchOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_92_top b14_92 = true :=
  branchOK_of_parts b14_92_tabs_ok
    rfl
    b14_92_integral_ok
    b14_92_c0_ok

/-- Branch `b14_93` passes up to the trim. -/
theorem b14_93_ok :
    branchOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_93_top b14_93 = true :=
  branchOK_of_parts b14_93_tabs_ok
    rfl
    b14_93_integral_ok
    b14_93_c0_ok

/-- Branch `b14_94` passes up to the trim. -/
theorem b14_94_ok :
    branchOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_94_top b14_94 = true :=
  branchOK_of_parts b14_94_tabs_ok
    rfl
    b14_94_integral_ok
    b14_94_c0_ok

/-- Branch `b14_95` passes up to the trim. -/
theorem b14_95_ok :
    branchOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_95_top b14_95 = true :=
  branchOK_of_parts b14_95_tabs_ok
    rfl
    b14_95_integral_ok
    b14_95_c0_ok

/-- Branch `b14_96` passes up to the trim. -/
theorem b14_96_ok :
    branchOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_96_top b14_96 = true :=
  branchOK_of_parts b14_96_tabs_ok
    rfl
    b14_96_integral_ok
    b14_96_c0_ok

/-- Branch `b14_97` passes up to the trim. -/
theorem b14_97_ok :
    branchOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_97_top b14_97 = true :=
  branchOK_of_parts b14_97_tabs_ok
    rfl
    b14_97_integral_ok
    b14_97_c0_ok

/-- Branch `b14_98` passes up to the trim. -/
theorem b14_98_ok :
    branchOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_98_top b14_98 = true :=
  branchOK_of_parts b14_98_tabs_ok
    rfl
    b14_98_integral_ok
    b14_98_c0_ok

/-- Branch `b14_99` passes up to the trim. -/
theorem b14_99_ok :
    branchOK 360360 14 ⟨4778289865349, 124999999999999⟩ b14_99_top b14_99 = true :=
  branchOK_of_parts b14_99_tabs_ok
    rfl
    b14_99_integral_ok
    b14_99_c0_ok

/-- Top alternatives and branches 0 of band 14. -/
def band14Pairs0 : List (Spec × Branch) := [
  (b14_0_top, b14_0),
  (b14_1_top, b14_1),
  (b14_2_top, b14_2),
  (b14_3_top, b14_3),
  (b14_4_top, b14_4),
  (b14_5_top, b14_5),
  (b14_6_top, b14_6),
  (b14_7_top, b14_7),
  (b14_8_top, b14_8),
  (b14_9_top, b14_9),
  (b14_10_top, b14_10),
  (b14_11_top, b14_11),
  (b14_12_top, b14_12),
  (b14_13_top, b14_13),
  (b14_14_top, b14_14),
  (b14_15_top, b14_15),
  (b14_16_top, b14_16),
  (b14_17_top, b14_17),
  (b14_18_top, b14_18),
  (b14_19_top, b14_19),
  (b14_20_top, b14_20),
  (b14_21_top, b14_21),
  (b14_22_top, b14_22),
  (b14_23_top, b14_23),
  (b14_24_top, b14_24),
  (b14_25_top, b14_25),
  (b14_26_top, b14_26),
  (b14_27_top, b14_27),
  (b14_28_top, b14_28),
  (b14_29_top, b14_29),
  (b14_30_top, b14_30),
  (b14_31_top, b14_31)]

/-- The branches 0 of band 14 pass up to the trim. -/
theorem band14Pairs0_ok :
    ∀ q ∈ band14Pairs0, branchOK 360360 14 ⟨4778289865349, 124999999999999⟩ q.1 q.2 = true :=
  List.forall_mem_cons.mpr <| And.intro b14_0_ok <|
    List.forall_mem_cons.mpr <| And.intro b14_1_ok <|
    List.forall_mem_cons.mpr <| And.intro b14_2_ok <|
    List.forall_mem_cons.mpr <| And.intro b14_3_ok <|
    List.forall_mem_cons.mpr <| And.intro b14_4_ok <|
    List.forall_mem_cons.mpr <| And.intro b14_5_ok <|
    List.forall_mem_cons.mpr <| And.intro b14_6_ok <|
    List.forall_mem_cons.mpr <| And.intro b14_7_ok <|
    List.forall_mem_cons.mpr <| And.intro b14_8_ok <|
    List.forall_mem_cons.mpr <| And.intro b14_9_ok <|
    List.forall_mem_cons.mpr <| And.intro b14_10_ok <|
    List.forall_mem_cons.mpr <| And.intro b14_11_ok <|
    List.forall_mem_cons.mpr <| And.intro b14_12_ok <|
    List.forall_mem_cons.mpr <| And.intro b14_13_ok <|
    List.forall_mem_cons.mpr <| And.intro b14_14_ok <|
    List.forall_mem_cons.mpr <| And.intro b14_15_ok <|
    List.forall_mem_cons.mpr <| And.intro b14_16_ok <|
    List.forall_mem_cons.mpr <| And.intro b14_17_ok <|
    List.forall_mem_cons.mpr <| And.intro b14_18_ok <|
    List.forall_mem_cons.mpr <| And.intro b14_19_ok <|
    List.forall_mem_cons.mpr <| And.intro b14_20_ok <|
    List.forall_mem_cons.mpr <| And.intro b14_21_ok <|
    List.forall_mem_cons.mpr <| And.intro b14_22_ok <|
    List.forall_mem_cons.mpr <| And.intro b14_23_ok <|
    List.forall_mem_cons.mpr <| And.intro b14_24_ok <|
    List.forall_mem_cons.mpr <| And.intro b14_25_ok <|
    List.forall_mem_cons.mpr <| And.intro b14_26_ok <|
    List.forall_mem_cons.mpr <| And.intro b14_27_ok <|
    List.forall_mem_cons.mpr <| And.intro b14_28_ok <|
    List.forall_mem_cons.mpr <| And.intro b14_29_ok <|
    List.forall_mem_cons.mpr <| And.intro b14_30_ok <|
    List.forall_mem_cons.mpr <| And.intro b14_31_ok <|
    List.forall_mem_nil _

/-- Top alternatives and branches 1 of band 14. -/
def band14Pairs1 : List (Spec × Branch) := [
  (b14_32_top, b14_32),
  (b14_33_top, b14_33),
  (b14_34_top, b14_34),
  (b14_35_top, b14_35),
  (b14_36_top, b14_36),
  (b14_37_top, b14_37),
  (b14_38_top, b14_38),
  (b14_39_top, b14_39),
  (b14_40_top, b14_40),
  (b14_41_top, b14_41),
  (b14_42_top, b14_42),
  (b14_43_top, b14_43),
  (b14_44_top, b14_44),
  (b14_45_top, b14_45),
  (b14_46_top, b14_46),
  (b14_47_top, b14_47),
  (b14_48_top, b14_48),
  (b14_49_top, b14_49),
  (b14_50_top, b14_50),
  (b14_51_top, b14_51),
  (b14_52_top, b14_52),
  (b14_53_top, b14_53),
  (b14_54_top, b14_54),
  (b14_55_top, b14_55),
  (b14_56_top, b14_56),
  (b14_57_top, b14_57),
  (b14_58_top, b14_58),
  (b14_59_top, b14_59),
  (b14_60_top, b14_60),
  (b14_61_top, b14_61),
  (b14_62_top, b14_62),
  (b14_63_top, b14_63)]

/-- The branches 1 of band 14 pass up to the trim. -/
theorem band14Pairs1_ok :
    ∀ q ∈ band14Pairs1, branchOK 360360 14 ⟨4778289865349, 124999999999999⟩ q.1 q.2 = true :=
  List.forall_mem_cons.mpr <| And.intro b14_32_ok <|
    List.forall_mem_cons.mpr <| And.intro b14_33_ok <|
    List.forall_mem_cons.mpr <| And.intro b14_34_ok <|
    List.forall_mem_cons.mpr <| And.intro b14_35_ok <|
    List.forall_mem_cons.mpr <| And.intro b14_36_ok <|
    List.forall_mem_cons.mpr <| And.intro b14_37_ok <|
    List.forall_mem_cons.mpr <| And.intro b14_38_ok <|
    List.forall_mem_cons.mpr <| And.intro b14_39_ok <|
    List.forall_mem_cons.mpr <| And.intro b14_40_ok <|
    List.forall_mem_cons.mpr <| And.intro b14_41_ok <|
    List.forall_mem_cons.mpr <| And.intro b14_42_ok <|
    List.forall_mem_cons.mpr <| And.intro b14_43_ok <|
    List.forall_mem_cons.mpr <| And.intro b14_44_ok <|
    List.forall_mem_cons.mpr <| And.intro b14_45_ok <|
    List.forall_mem_cons.mpr <| And.intro b14_46_ok <|
    List.forall_mem_cons.mpr <| And.intro b14_47_ok <|
    List.forall_mem_cons.mpr <| And.intro b14_48_ok <|
    List.forall_mem_cons.mpr <| And.intro b14_49_ok <|
    List.forall_mem_cons.mpr <| And.intro b14_50_ok <|
    List.forall_mem_cons.mpr <| And.intro b14_51_ok <|
    List.forall_mem_cons.mpr <| And.intro b14_52_ok <|
    List.forall_mem_cons.mpr <| And.intro b14_53_ok <|
    List.forall_mem_cons.mpr <| And.intro b14_54_ok <|
    List.forall_mem_cons.mpr <| And.intro b14_55_ok <|
    List.forall_mem_cons.mpr <| And.intro b14_56_ok <|
    List.forall_mem_cons.mpr <| And.intro b14_57_ok <|
    List.forall_mem_cons.mpr <| And.intro b14_58_ok <|
    List.forall_mem_cons.mpr <| And.intro b14_59_ok <|
    List.forall_mem_cons.mpr <| And.intro b14_60_ok <|
    List.forall_mem_cons.mpr <| And.intro b14_61_ok <|
    List.forall_mem_cons.mpr <| And.intro b14_62_ok <|
    List.forall_mem_cons.mpr <| And.intro b14_63_ok <|
    List.forall_mem_nil _

/-- Top alternatives and branches 2 of band 14. -/
def band14Pairs2 : List (Spec × Branch) := [
  (b14_64_top, b14_64),
  (b14_65_top, b14_65),
  (b14_66_top, b14_66),
  (b14_67_top, b14_67),
  (b14_68_top, b14_68),
  (b14_69_top, b14_69),
  (b14_70_top, b14_70),
  (b14_71_top, b14_71),
  (b14_72_top, b14_72),
  (b14_73_top, b14_73),
  (b14_74_top, b14_74),
  (b14_75_top, b14_75),
  (b14_76_top, b14_76),
  (b14_77_top, b14_77),
  (b14_78_top, b14_78),
  (b14_79_top, b14_79),
  (b14_80_top, b14_80),
  (b14_81_top, b14_81),
  (b14_82_top, b14_82),
  (b14_83_top, b14_83),
  (b14_84_top, b14_84),
  (b14_85_top, b14_85),
  (b14_86_top, b14_86),
  (b14_87_top, b14_87),
  (b14_88_top, b14_88),
  (b14_89_top, b14_89),
  (b14_90_top, b14_90),
  (b14_91_top, b14_91),
  (b14_92_top, b14_92),
  (b14_93_top, b14_93),
  (b14_94_top, b14_94),
  (b14_95_top, b14_95)]

/-- The branches 2 of band 14 pass up to the trim. -/
theorem band14Pairs2_ok :
    ∀ q ∈ band14Pairs2, branchOK 360360 14 ⟨4778289865349, 124999999999999⟩ q.1 q.2 = true :=
  List.forall_mem_cons.mpr <| And.intro b14_64_ok <|
    List.forall_mem_cons.mpr <| And.intro b14_65_ok <|
    List.forall_mem_cons.mpr <| And.intro b14_66_ok <|
    List.forall_mem_cons.mpr <| And.intro b14_67_ok <|
    List.forall_mem_cons.mpr <| And.intro b14_68_ok <|
    List.forall_mem_cons.mpr <| And.intro b14_69_ok <|
    List.forall_mem_cons.mpr <| And.intro b14_70_ok <|
    List.forall_mem_cons.mpr <| And.intro b14_71_ok <|
    List.forall_mem_cons.mpr <| And.intro b14_72_ok <|
    List.forall_mem_cons.mpr <| And.intro b14_73_ok <|
    List.forall_mem_cons.mpr <| And.intro b14_74_ok <|
    List.forall_mem_cons.mpr <| And.intro b14_75_ok <|
    List.forall_mem_cons.mpr <| And.intro b14_76_ok <|
    List.forall_mem_cons.mpr <| And.intro b14_77_ok <|
    List.forall_mem_cons.mpr <| And.intro b14_78_ok <|
    List.forall_mem_cons.mpr <| And.intro b14_79_ok <|
    List.forall_mem_cons.mpr <| And.intro b14_80_ok <|
    List.forall_mem_cons.mpr <| And.intro b14_81_ok <|
    List.forall_mem_cons.mpr <| And.intro b14_82_ok <|
    List.forall_mem_cons.mpr <| And.intro b14_83_ok <|
    List.forall_mem_cons.mpr <| And.intro b14_84_ok <|
    List.forall_mem_cons.mpr <| And.intro b14_85_ok <|
    List.forall_mem_cons.mpr <| And.intro b14_86_ok <|
    List.forall_mem_cons.mpr <| And.intro b14_87_ok <|
    List.forall_mem_cons.mpr <| And.intro b14_88_ok <|
    List.forall_mem_cons.mpr <| And.intro b14_89_ok <|
    List.forall_mem_cons.mpr <| And.intro b14_90_ok <|
    List.forall_mem_cons.mpr <| And.intro b14_91_ok <|
    List.forall_mem_cons.mpr <| And.intro b14_92_ok <|
    List.forall_mem_cons.mpr <| And.intro b14_93_ok <|
    List.forall_mem_cons.mpr <| And.intro b14_94_ok <|
    List.forall_mem_cons.mpr <| And.intro b14_95_ok <|
    List.forall_mem_nil _

/-- Top alternatives and branches 3 of band 14. -/
def band14Pairs3 : List (Spec × Branch) := [
  (b14_96_top, b14_96),
  (b14_97_top, b14_97),
  (b14_98_top, b14_98),
  (b14_99_top, b14_99)]

/-- The branches 3 of band 14 pass up to the trim. -/
theorem band14Pairs3_ok :
    ∀ q ∈ band14Pairs3, branchOK 360360 14 ⟨4778289865349, 124999999999999⟩ q.1 q.2 = true :=
  List.forall_mem_cons.mpr <| And.intro b14_96_ok <|
    List.forall_mem_cons.mpr <| And.intro b14_97_ok <|
    List.forall_mem_cons.mpr <| And.intro b14_98_ok <|
    List.forall_mem_cons.mpr <| And.intro b14_99_ok <|
    List.forall_mem_nil _

/-- The top alternatives and branches of band 14. -/
def band14Pairs : List (Spec × Branch) :=
  band14Pairs0 ++
  (band14Pairs1 ++
  (band14Pairs2 ++
  band14Pairs3))

/-- The listed tops of band 14 are its top alternatives. -/
theorem band14_tops :
    specsSame (topSpecs 360360 14) (band14Pairs.map Prod.fst) = true := by
  decide +kernel

/-- Every top alternative of band 14 has a branch passing up to the trim. -/
theorem band14_branches :
    ∀ tp ∈ topSpecs 360360 14,
      ∃ b, branchOK 360360 14 ⟨4778289865349, 124999999999999⟩ tp b = true :=
  exists_branchOK band14_tops
    (List.forall_mem_append.mpr <| And.intro band14Pairs0_ok <|
    List.forall_mem_append.mpr <| And.intro band14Pairs1_ok <|
    List.forall_mem_append.mpr <| And.intro band14Pairs2_ok <|
    band14Pairs3_ok)

end Erdos361.Certificates.BandsCoupled
