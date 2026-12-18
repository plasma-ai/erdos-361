module

public import Erdos361.Certificates.BandsCoupled.BranchSound
public import Erdos361.Certificates.BandsCoupled.Band11Check0
public import Erdos361.Certificates.BandsCoupled.Band11Check1
public import Erdos361.Certificates.BandsCoupled.Band11Check2
public import Erdos361.Certificates.BandsCoupled.Band11Check3
public import Erdos361.Certificates.BandsCoupled.Band11Check4
public import Erdos361.Certificates.BandsCoupled.Band11Check5

/-! # The coupled certificate of band 11 -/

@[expose] public section

namespace Erdos361.Certificates.BandsCoupled

/-- Branch `b11_0` passes up to the trim. -/
theorem b11_0_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_0_top b11_0 = true :=
  branchOK_of_parts b11_0_tabs_ok
    (anchorsOK_cons_of (anchorsOK_single b11_0_a0_h_ok (n := 61) (by decide +kernel)
      (altsOK_append (lo := 0) (n₁ := 26) (n₂ := 35)
        b11_0_a0_s0_ok <|
      altsOK_append (lo := 26) (n₁ := 21) (n₂ := 14)
        b11_0_a0_s1_ok <|
      altsOK_append (lo := 47) (n₁ := 13) (n₂ := 1)
        b11_0_a0_s2_ok <|
      b11_0_a0_s3_ok))
    (anchorsOK_cons_of (anchorsOK_single b11_0_a1_h_ok (n := 65) (by decide +kernel)
      (altsOK_append (lo := 0) (n₁ := 24) (n₂ := 41)
        b11_0_a1_s0_ok <|
      altsOK_append (lo := 24) (n₁ := 21) (n₂ := 20)
        b11_0_a1_s1_ok <|
      altsOK_append (lo := 45) (n₁ := 18) (n₂ := 2)
        b11_0_a1_s2_ok <|
      b11_0_a1_s3_ok))
    (anchorsOK_cons_of (anchorsOK_single b11_0_a2_h_ok (n := 68) (by decide +kernel)
      (altsOK_append (lo := 0) (n₁ := 30) (n₂ := 38)
        b11_0_a2_s0_ok <|
      altsOK_append (lo := 30) (n₁ := 24) (n₂ := 14)
        b11_0_a2_s1_ok <|
      b11_0_a2_s2_ok))
    (anchorsOK_cons_of (anchorsOK_single b11_0_a3_h_ok (n := 59) (by decide +kernel)
      (altsOK_append (lo := 0) (n₁ := 20) (n₂ := 39)
        b11_0_a3_s0_ok <|
      altsOK_append (lo := 20) (n₁ := 16) (n₂ := 23)
        b11_0_a3_s1_ok <|
      altsOK_append (lo := 36) (n₁ := 13) (n₂ := 10)
        b11_0_a3_s2_ok <|
      b11_0_a3_s3_ok))
    rfl))))
    b11_0_integral_ok
    b11_0_c0_ok

/-- Branch `b11_1` passes up to the trim. -/
theorem b11_1_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_1_top b11_1 = true :=
  branchOK_of_parts b11_1_tabs_ok
    (anchorsOK_cons_of (anchorsOK_single b11_1_a0_h_ok (n := 61) (by decide +kernel)
      (altsOK_append (lo := 0) (n₁ := 26) (n₂ := 35)
        b11_1_a0_s0_ok <|
      altsOK_append (lo := 26) (n₁ := 21) (n₂ := 14)
        b11_1_a0_s1_ok <|
      altsOK_append (lo := 47) (n₁ := 13) (n₂ := 1)
        b11_1_a0_s2_ok <|
      b11_1_a0_s3_ok))
    (anchorsOK_cons_of (anchorsOK_single b11_1_a1_h_ok (n := 65) (by decide +kernel)
      (altsOK_append (lo := 0) (n₁ := 25) (n₂ := 40)
        b11_1_a1_s0_ok <|
      altsOK_append (lo := 25) (n₁ := 21) (n₂ := 19)
        b11_1_a1_s1_ok <|
      altsOK_append (lo := 46) (n₁ := 17) (n₂ := 2)
        b11_1_a1_s2_ok <|
      b11_1_a1_s3_ok))
    (anchorsOK_cons_of (anchorsOK_single b11_1_a2_h_ok (n := 59) (by decide +kernel)
      (altsOK_append (lo := 0) (n₁ := 20) (n₂ := 39)
        b11_1_a2_s0_ok <|
      altsOK_append (lo := 20) (n₁ := 16) (n₂ := 23)
        b11_1_a2_s1_ok <|
      altsOK_append (lo := 36) (n₁ := 13) (n₂ := 10)
        b11_1_a2_s2_ok <|
      b11_1_a2_s3_ok))
    rfl)))
    b11_1_integral_ok
    b11_1_c0_ok

/-- Branch `b11_2` passes up to the trim. -/
theorem b11_2_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_2_top b11_2 = true :=
  branchOK_of_parts b11_2_tabs_ok
    rfl
    b11_2_integral_ok
    b11_2_c0_ok

/-- Branch `b11_3` passes up to the trim. -/
theorem b11_3_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_3_top b11_3 = true :=
  branchOK_of_parts b11_3_tabs_ok
    rfl
    b11_3_integral_ok
    b11_3_c0_ok

/-- Branch `b11_4` passes up to the trim. -/
theorem b11_4_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_4_top b11_4 = true :=
  branchOK_of_parts b11_4_tabs_ok
    rfl
    b11_4_integral_ok
    b11_4_c0_ok

/-- Branch `b11_5` passes up to the trim. -/
theorem b11_5_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_5_top b11_5 = true :=
  branchOK_of_parts b11_5_tabs_ok
    rfl
    b11_5_integral_ok
    b11_5_c0_ok

/-- Branch `b11_6` passes up to the trim. -/
theorem b11_6_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_6_top b11_6 = true :=
  branchOK_of_parts b11_6_tabs_ok
    rfl
    b11_6_integral_ok
    b11_6_c0_ok

/-- Branch `b11_7` passes up to the trim. -/
theorem b11_7_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_7_top b11_7 = true :=
  branchOK_of_parts b11_7_tabs_ok
    (anchorsOK_cons_of (anchorsOK_single b11_7_a0_h_ok (n := 65) (by decide +kernel)
      (altsOK_append (lo := 0) (n₁ := 6) (n₂ := 59)
        b11_7_a0_s0_ok <|
      altsOK_append (lo := 6) (n₁ := 5) (n₂ := 54)
        b11_7_a0_s1_ok <|
      altsOK_append (lo := 11) (n₁ := 6) (n₂ := 48)
        b11_7_a0_s2_ok <|
      altsOK_append (lo := 17) (n₁ := 6) (n₂ := 42)
        b11_7_a0_s3_ok <|
      altsOK_append (lo := 23) (n₁ := 6) (n₂ := 36)
        b11_7_a0_s4_ok <|
      altsOK_append (lo := 29) (n₁ := 6) (n₂ := 30)
        b11_7_a0_s5_ok <|
      altsOK_append (lo := 35) (n₁ := 7) (n₂ := 23)
        b11_7_a0_s6_ok <|
      altsOK_append (lo := 42) (n₁ := 6) (n₂ := 17)
        b11_7_a0_s7_ok <|
      altsOK_append (lo := 48) (n₁ := 7) (n₂ := 10)
        b11_7_a0_s8_ok <|
      altsOK_append (lo := 55) (n₁ := 5) (n₂ := 5)
        b11_7_a0_s9_ok <|
      b11_7_a0_s10_ok))
    rfl)
    b11_7_integral_ok
    b11_7_c0_ok

/-- Branch `b11_8` passes up to the trim. -/
theorem b11_8_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_8_top b11_8 = true :=
  branchOK_of_parts b11_8_tabs_ok
    rfl
    b11_8_integral_ok
    b11_8_c0_ok

/-- Branch `b11_9` passes up to the trim. -/
theorem b11_9_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_9_top b11_9 = true :=
  branchOK_of_parts b11_9_tabs_ok
    rfl
    b11_9_integral_ok
    b11_9_c0_ok

/-- Branch `b11_10` passes up to the trim. -/
theorem b11_10_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_10_top b11_10 = true :=
  branchOK_of_parts b11_10_tabs_ok
    rfl
    b11_10_integral_ok
    b11_10_c0_ok

/-- Branch `b11_11` passes up to the trim. -/
theorem b11_11_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_11_top b11_11 = true :=
  branchOK_of_parts b11_11_tabs_ok
    rfl
    b11_11_integral_ok
    b11_11_c0_ok

/-- Branch `b11_12` passes up to the trim. -/
theorem b11_12_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_12_top b11_12 = true :=
  branchOK_of_parts b11_12_tabs_ok
    rfl
    b11_12_integral_ok
    b11_12_c0_ok

/-- Branch `b11_13` passes up to the trim. -/
theorem b11_13_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_13_top b11_13 = true :=
  branchOK_of_parts b11_13_tabs_ok
    rfl
    b11_13_integral_ok
    b11_13_c0_ok

/-- Branch `b11_14` passes up to the trim. -/
theorem b11_14_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_14_top b11_14 = true :=
  branchOK_of_parts b11_14_tabs_ok
    rfl
    b11_14_integral_ok
    b11_14_c0_ok

/-- Branch `b11_15` passes up to the trim. -/
theorem b11_15_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_15_top b11_15 = true :=
  branchOK_of_parts b11_15_tabs_ok
    rfl
    b11_15_integral_ok
    b11_15_c0_ok

/-- Branch `b11_16` passes up to the trim. -/
theorem b11_16_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_16_top b11_16 = true :=
  branchOK_of_parts b11_16_tabs_ok
    rfl
    b11_16_integral_ok
    b11_16_c0_ok

/-- Branch `b11_17` passes up to the trim. -/
theorem b11_17_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_17_top b11_17 = true :=
  branchOK_of_parts b11_17_tabs_ok
    rfl
    b11_17_integral_ok
    b11_17_c0_ok

/-- Branch `b11_18` passes up to the trim. -/
theorem b11_18_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_18_top b11_18 = true :=
  branchOK_of_parts b11_18_tabs_ok
    rfl
    b11_18_integral_ok
    b11_18_c0_ok

/-- Branch `b11_19` passes up to the trim. -/
theorem b11_19_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_19_top b11_19 = true :=
  branchOK_of_parts b11_19_tabs_ok
    rfl
    b11_19_integral_ok
    b11_19_c0_ok

/-- Branch `b11_20` passes up to the trim. -/
theorem b11_20_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_20_top b11_20 = true :=
  branchOK_of_parts b11_20_tabs_ok
    rfl
    b11_20_integral_ok
    b11_20_c0_ok

/-- Branch `b11_21` passes up to the trim. -/
theorem b11_21_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_21_top b11_21 = true :=
  branchOK_of_parts b11_21_tabs_ok
    rfl
    b11_21_integral_ok
    b11_21_c0_ok

/-- Branch `b11_22` passes up to the trim. -/
theorem b11_22_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_22_top b11_22 = true :=
  branchOK_of_parts b11_22_tabs_ok
    rfl
    b11_22_integral_ok
    b11_22_c0_ok

/-- Branch `b11_23` passes up to the trim. -/
theorem b11_23_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_23_top b11_23 = true :=
  branchOK_of_parts b11_23_tabs_ok
    rfl
    b11_23_integral_ok
    b11_23_c0_ok

/-- Branch `b11_24` passes up to the trim. -/
theorem b11_24_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_24_top b11_24 = true :=
  branchOK_of_parts b11_24_tabs_ok
    rfl
    b11_24_integral_ok
    b11_24_c0_ok

/-- Branch `b11_25` passes up to the trim. -/
theorem b11_25_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_25_top b11_25 = true :=
  branchOK_of_parts b11_25_tabs_ok
    rfl
    b11_25_integral_ok
    b11_25_c0_ok

/-- Branch `b11_26` passes up to the trim. -/
theorem b11_26_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_26_top b11_26 = true :=
  branchOK_of_parts b11_26_tabs_ok
    rfl
    b11_26_integral_ok
    b11_26_c0_ok

/-- Branch `b11_27` passes up to the trim. -/
theorem b11_27_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_27_top b11_27 = true :=
  branchOK_of_parts b11_27_tabs_ok
    rfl
    b11_27_integral_ok
    b11_27_c0_ok

/-- Branch `b11_28` passes up to the trim. -/
theorem b11_28_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_28_top b11_28 = true :=
  branchOK_of_parts b11_28_tabs_ok
    rfl
    b11_28_integral_ok
    b11_28_c0_ok

/-- Branch `b11_29` passes up to the trim. -/
theorem b11_29_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_29_top b11_29 = true :=
  branchOK_of_parts b11_29_tabs_ok
    rfl
    b11_29_integral_ok
    b11_29_c0_ok

/-- Branch `b11_30` passes up to the trim. -/
theorem b11_30_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_30_top b11_30 = true :=
  branchOK_of_parts b11_30_tabs_ok
    rfl
    b11_30_integral_ok
    b11_30_c0_ok

/-- Branch `b11_31` passes up to the trim. -/
theorem b11_31_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_31_top b11_31 = true :=
  branchOK_of_parts b11_31_tabs_ok
    rfl
    b11_31_integral_ok
    b11_31_c0_ok

/-- Branch `b11_32` passes up to the trim. -/
theorem b11_32_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_32_top b11_32 = true :=
  branchOK_of_parts b11_32_tabs_ok
    rfl
    b11_32_integral_ok
    b11_32_c0_ok

/-- Branch `b11_33` passes up to the trim. -/
theorem b11_33_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_33_top b11_33 = true :=
  branchOK_of_parts b11_33_tabs_ok
    rfl
    b11_33_integral_ok
    b11_33_c0_ok

/-- Branch `b11_34` passes up to the trim. -/
theorem b11_34_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_34_top b11_34 = true :=
  branchOK_of_parts b11_34_tabs_ok
    rfl
    b11_34_integral_ok
    b11_34_c0_ok

/-- Branch `b11_35` passes up to the trim. -/
theorem b11_35_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_35_top b11_35 = true :=
  branchOK_of_parts b11_35_tabs_ok
    rfl
    b11_35_integral_ok
    b11_35_c0_ok

/-- Branch `b11_36` passes up to the trim. -/
theorem b11_36_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_36_top b11_36 = true :=
  branchOK_of_parts b11_36_tabs_ok
    rfl
    b11_36_integral_ok
    b11_36_c0_ok

/-- Branch `b11_37` passes up to the trim. -/
theorem b11_37_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_37_top b11_37 = true :=
  branchOK_of_parts b11_37_tabs_ok
    rfl
    b11_37_integral_ok
    b11_37_c0_ok

/-- Branch `b11_38` passes up to the trim. -/
theorem b11_38_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_38_top b11_38 = true :=
  branchOK_of_parts b11_38_tabs_ok
    rfl
    b11_38_integral_ok
    b11_38_c0_ok

/-- Branch `b11_39` passes up to the trim. -/
theorem b11_39_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_39_top b11_39 = true :=
  branchOK_of_parts b11_39_tabs_ok
    rfl
    b11_39_integral_ok
    b11_39_c0_ok

/-- Branch `b11_40` passes up to the trim. -/
theorem b11_40_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_40_top b11_40 = true :=
  branchOK_of_parts b11_40_tabs_ok
    rfl
    b11_40_integral_ok
    b11_40_c0_ok

/-- Branch `b11_41` passes up to the trim. -/
theorem b11_41_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_41_top b11_41 = true :=
  branchOK_of_parts b11_41_tabs_ok
    rfl
    b11_41_integral_ok
    b11_41_c0_ok

/-- Branch `b11_42` passes up to the trim. -/
theorem b11_42_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_42_top b11_42 = true :=
  branchOK_of_parts b11_42_tabs_ok
    rfl
    b11_42_integral_ok
    b11_42_c0_ok

/-- Branch `b11_43` passes up to the trim. -/
theorem b11_43_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_43_top b11_43 = true :=
  branchOK_of_parts b11_43_tabs_ok
    rfl
    b11_43_integral_ok
    b11_43_c0_ok

/-- Branch `b11_44` passes up to the trim. -/
theorem b11_44_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_44_top b11_44 = true :=
  branchOK_of_parts b11_44_tabs_ok
    rfl
    b11_44_integral_ok
    b11_44_c0_ok

/-- Branch `b11_45` passes up to the trim. -/
theorem b11_45_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_45_top b11_45 = true :=
  branchOK_of_parts b11_45_tabs_ok
    rfl
    b11_45_integral_ok
    b11_45_c0_ok

/-- Branch `b11_46` passes up to the trim. -/
theorem b11_46_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_46_top b11_46 = true :=
  branchOK_of_parts b11_46_tabs_ok
    rfl
    b11_46_integral_ok
    b11_46_c0_ok

/-- Branch `b11_47` passes up to the trim. -/
theorem b11_47_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_47_top b11_47 = true :=
  branchOK_of_parts b11_47_tabs_ok
    rfl
    b11_47_integral_ok
    b11_47_c0_ok

/-- Branch `b11_48` passes up to the trim. -/
theorem b11_48_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_48_top b11_48 = true :=
  branchOK_of_parts b11_48_tabs_ok
    rfl
    b11_48_integral_ok
    b11_48_c0_ok

/-- Branch `b11_49` passes up to the trim. -/
theorem b11_49_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_49_top b11_49 = true :=
  branchOK_of_parts b11_49_tabs_ok
    rfl
    b11_49_integral_ok
    b11_49_c0_ok

/-- Branch `b11_50` passes up to the trim. -/
theorem b11_50_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_50_top b11_50 = true :=
  branchOK_of_parts b11_50_tabs_ok
    rfl
    b11_50_integral_ok
    b11_50_c0_ok

/-- Branch `b11_51` passes up to the trim. -/
theorem b11_51_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_51_top b11_51 = true :=
  branchOK_of_parts b11_51_tabs_ok
    rfl
    b11_51_integral_ok
    b11_51_c0_ok

/-- Branch `b11_52` passes up to the trim. -/
theorem b11_52_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_52_top b11_52 = true :=
  branchOK_of_parts b11_52_tabs_ok
    rfl
    b11_52_integral_ok
    b11_52_c0_ok

/-- Branch `b11_53` passes up to the trim. -/
theorem b11_53_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_53_top b11_53 = true :=
  branchOK_of_parts b11_53_tabs_ok
    rfl
    b11_53_integral_ok
    b11_53_c0_ok

/-- Branch `b11_54` passes up to the trim. -/
theorem b11_54_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_54_top b11_54 = true :=
  branchOK_of_parts b11_54_tabs_ok
    rfl
    b11_54_integral_ok
    b11_54_c0_ok

/-- Branch `b11_55` passes up to the trim. -/
theorem b11_55_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_55_top b11_55 = true :=
  branchOK_of_parts b11_55_tabs_ok
    rfl
    b11_55_integral_ok
    b11_55_c0_ok

/-- Branch `b11_56` passes up to the trim. -/
theorem b11_56_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_56_top b11_56 = true :=
  branchOK_of_parts b11_56_tabs_ok
    rfl
    b11_56_integral_ok
    b11_56_c0_ok

/-- Branch `b11_57` passes up to the trim. -/
theorem b11_57_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_57_top b11_57 = true :=
  branchOK_of_parts b11_57_tabs_ok
    rfl
    b11_57_integral_ok
    b11_57_c0_ok

/-- Branch `b11_58` passes up to the trim. -/
theorem b11_58_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_58_top b11_58 = true :=
  branchOK_of_parts b11_58_tabs_ok
    rfl
    b11_58_integral_ok
    b11_58_c0_ok

/-- Branch `b11_59` passes up to the trim. -/
theorem b11_59_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_59_top b11_59 = true :=
  branchOK_of_parts b11_59_tabs_ok
    rfl
    b11_59_integral_ok
    b11_59_c0_ok

/-- Branch `b11_60` passes up to the trim. -/
theorem b11_60_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_60_top b11_60 = true :=
  branchOK_of_parts b11_60_tabs_ok
    rfl
    b11_60_integral_ok
    b11_60_c0_ok

/-- Branch `b11_61` passes up to the trim. -/
theorem b11_61_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_61_top b11_61 = true :=
  branchOK_of_parts b11_61_tabs_ok
    rfl
    b11_61_integral_ok
    b11_61_c0_ok

/-- Branch `b11_62` passes up to the trim. -/
theorem b11_62_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_62_top b11_62 = true :=
  branchOK_of_parts b11_62_tabs_ok
    rfl
    b11_62_integral_ok
    b11_62_c0_ok

/-- Branch `b11_63` passes up to the trim. -/
theorem b11_63_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_63_top b11_63 = true :=
  branchOK_of_parts b11_63_tabs_ok
    rfl
    b11_63_integral_ok
    b11_63_c0_ok

/-- Branch `b11_64` passes up to the trim. -/
theorem b11_64_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_64_top b11_64 = true :=
  branchOK_of_parts b11_64_tabs_ok
    rfl
    b11_64_integral_ok
    b11_64_c0_ok

/-- Branch `b11_65` passes up to the trim. -/
theorem b11_65_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_65_top b11_65 = true :=
  branchOK_of_parts b11_65_tabs_ok
    rfl
    b11_65_integral_ok
    b11_65_c0_ok

/-- Branch `b11_66` passes up to the trim. -/
theorem b11_66_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_66_top b11_66 = true :=
  branchOK_of_parts b11_66_tabs_ok
    rfl
    b11_66_integral_ok
    b11_66_c0_ok

/-- Branch `b11_67` passes up to the trim. -/
theorem b11_67_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_67_top b11_67 = true :=
  branchOK_of_parts b11_67_tabs_ok
    rfl
    b11_67_integral_ok
    b11_67_c0_ok

/-- Branch `b11_68` passes up to the trim. -/
theorem b11_68_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_68_top b11_68 = true :=
  branchOK_of_parts b11_68_tabs_ok
    rfl
    b11_68_integral_ok
    b11_68_c0_ok

/-- Branch `b11_69` passes up to the trim. -/
theorem b11_69_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_69_top b11_69 = true :=
  branchOK_of_parts b11_69_tabs_ok
    rfl
    b11_69_integral_ok
    b11_69_c0_ok

/-- Branch `b11_70` passes up to the trim. -/
theorem b11_70_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_70_top b11_70 = true :=
  branchOK_of_parts b11_70_tabs_ok
    rfl
    b11_70_integral_ok
    b11_70_c0_ok

/-- Branch `b11_71` passes up to the trim. -/
theorem b11_71_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_71_top b11_71 = true :=
  branchOK_of_parts b11_71_tabs_ok
    rfl
    b11_71_integral_ok
    b11_71_c0_ok

/-- Branch `b11_72` passes up to the trim. -/
theorem b11_72_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_72_top b11_72 = true :=
  branchOK_of_parts b11_72_tabs_ok
    rfl
    b11_72_integral_ok
    b11_72_c0_ok

/-- Branch `b11_73` passes up to the trim. -/
theorem b11_73_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_73_top b11_73 = true :=
  branchOK_of_parts b11_73_tabs_ok
    rfl
    b11_73_integral_ok
    b11_73_c0_ok

/-- Branch `b11_74` passes up to the trim. -/
theorem b11_74_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_74_top b11_74 = true :=
  branchOK_of_parts b11_74_tabs_ok
    rfl
    b11_74_integral_ok
    b11_74_c0_ok

/-- Branch `b11_75` passes up to the trim. -/
theorem b11_75_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_75_top b11_75 = true :=
  branchOK_of_parts b11_75_tabs_ok
    rfl
    b11_75_integral_ok
    b11_75_c0_ok

/-- Branch `b11_76` passes up to the trim. -/
theorem b11_76_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_76_top b11_76 = true :=
  branchOK_of_parts b11_76_tabs_ok
    rfl
    b11_76_integral_ok
    b11_76_c0_ok

/-- Branch `b11_77` passes up to the trim. -/
theorem b11_77_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_77_top b11_77 = true :=
  branchOK_of_parts b11_77_tabs_ok
    rfl
    b11_77_integral_ok
    b11_77_c0_ok

/-- Branch `b11_78` passes up to the trim. -/
theorem b11_78_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_78_top b11_78 = true :=
  branchOK_of_parts b11_78_tabs_ok
    rfl
    b11_78_integral_ok
    b11_78_c0_ok

/-- Branch `b11_79` passes up to the trim. -/
theorem b11_79_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_79_top b11_79 = true :=
  branchOK_of_parts b11_79_tabs_ok
    rfl
    b11_79_integral_ok
    b11_79_c0_ok

/-- Branch `b11_80` passes up to the trim. -/
theorem b11_80_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_80_top b11_80 = true :=
  branchOK_of_parts b11_80_tabs_ok
    rfl
    b11_80_integral_ok
    b11_80_c0_ok

/-- Branch `b11_81` passes up to the trim. -/
theorem b11_81_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_81_top b11_81 = true :=
  branchOK_of_parts b11_81_tabs_ok
    rfl
    b11_81_integral_ok
    b11_81_c0_ok

/-- Branch `b11_82` passes up to the trim. -/
theorem b11_82_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_82_top b11_82 = true :=
  branchOK_of_parts b11_82_tabs_ok
    rfl
    b11_82_integral_ok
    b11_82_c0_ok

/-- Branch `b11_83` passes up to the trim. -/
theorem b11_83_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_83_top b11_83 = true :=
  branchOK_of_parts b11_83_tabs_ok
    rfl
    b11_83_integral_ok
    b11_83_c0_ok

/-- Branch `b11_84` passes up to the trim. -/
theorem b11_84_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_84_top b11_84 = true :=
  branchOK_of_parts b11_84_tabs_ok
    rfl
    b11_84_integral_ok
    b11_84_c0_ok

/-- Branch `b11_85` passes up to the trim. -/
theorem b11_85_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_85_top b11_85 = true :=
  branchOK_of_parts b11_85_tabs_ok
    rfl
    b11_85_integral_ok
    b11_85_c0_ok

/-- Branch `b11_86` passes up to the trim. -/
theorem b11_86_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_86_top b11_86 = true :=
  branchOK_of_parts b11_86_tabs_ok
    rfl
    b11_86_integral_ok
    b11_86_c0_ok

/-- Branch `b11_87` passes up to the trim. -/
theorem b11_87_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_87_top b11_87 = true :=
  branchOK_of_parts b11_87_tabs_ok
    rfl
    b11_87_integral_ok
    b11_87_c0_ok

/-- Branch `b11_88` passes up to the trim. -/
theorem b11_88_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_88_top b11_88 = true :=
  branchOK_of_parts b11_88_tabs_ok
    rfl
    b11_88_integral_ok
    b11_88_c0_ok

/-- Branch `b11_89` passes up to the trim. -/
theorem b11_89_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_89_top b11_89 = true :=
  branchOK_of_parts b11_89_tabs_ok
    rfl
    b11_89_integral_ok
    b11_89_c0_ok

/-- Branch `b11_90` passes up to the trim. -/
theorem b11_90_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_90_top b11_90 = true :=
  branchOK_of_parts b11_90_tabs_ok
    rfl
    b11_90_integral_ok
    b11_90_c0_ok

/-- Branch `b11_91` passes up to the trim. -/
theorem b11_91_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_91_top b11_91 = true :=
  branchOK_of_parts b11_91_tabs_ok
    rfl
    b11_91_integral_ok
    b11_91_c0_ok

/-- Branch `b11_92` passes up to the trim. -/
theorem b11_92_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_92_top b11_92 = true :=
  branchOK_of_parts b11_92_tabs_ok
    rfl
    b11_92_integral_ok
    b11_92_c0_ok

/-- Branch `b11_93` passes up to the trim. -/
theorem b11_93_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_93_top b11_93 = true :=
  branchOK_of_parts b11_93_tabs_ok
    rfl
    b11_93_integral_ok
    b11_93_c0_ok

/-- Branch `b11_94` passes up to the trim. -/
theorem b11_94_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_94_top b11_94 = true :=
  branchOK_of_parts b11_94_tabs_ok
    rfl
    b11_94_integral_ok
    b11_94_c0_ok

/-- Branch `b11_95` passes up to the trim. -/
theorem b11_95_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_95_top b11_95 = true :=
  branchOK_of_parts b11_95_tabs_ok
    rfl
    b11_95_integral_ok
    b11_95_c0_ok

/-- Branch `b11_96` passes up to the trim. -/
theorem b11_96_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_96_top b11_96 = true :=
  branchOK_of_parts b11_96_tabs_ok
    rfl
    b11_96_integral_ok
    b11_96_c0_ok

/-- Branch `b11_97` passes up to the trim. -/
theorem b11_97_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_97_top b11_97 = true :=
  branchOK_of_parts b11_97_tabs_ok
    rfl
    b11_97_integral_ok
    b11_97_c0_ok

/-- Branch `b11_98` passes up to the trim. -/
theorem b11_98_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_98_top b11_98 = true :=
  branchOK_of_parts b11_98_tabs_ok
    rfl
    b11_98_integral_ok
    b11_98_c0_ok

/-- Branch `b11_99` passes up to the trim. -/
theorem b11_99_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_99_top b11_99 = true :=
  branchOK_of_parts b11_99_tabs_ok
    rfl
    b11_99_integral_ok
    b11_99_c0_ok

/-- Branch `b11_100` passes up to the trim. -/
theorem b11_100_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_100_top b11_100 = true :=
  branchOK_of_parts b11_100_tabs_ok
    rfl
    b11_100_integral_ok
    b11_100_c0_ok

/-- Branch `b11_101` passes up to the trim. -/
theorem b11_101_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_101_top b11_101 = true :=
  branchOK_of_parts b11_101_tabs_ok
    rfl
    b11_101_integral_ok
    b11_101_c0_ok

/-- Branch `b11_102` passes up to the trim. -/
theorem b11_102_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_102_top b11_102 = true :=
  branchOK_of_parts b11_102_tabs_ok
    rfl
    b11_102_integral_ok
    b11_102_c0_ok

/-- Branch `b11_103` passes up to the trim. -/
theorem b11_103_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_103_top b11_103 = true :=
  branchOK_of_parts b11_103_tabs_ok
    rfl
    b11_103_integral_ok
    b11_103_c0_ok

/-- Branch `b11_104` passes up to the trim. -/
theorem b11_104_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_104_top b11_104 = true :=
  branchOK_of_parts b11_104_tabs_ok
    rfl
    b11_104_integral_ok
    b11_104_c0_ok

/-- Branch `b11_105` passes up to the trim. -/
theorem b11_105_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_105_top b11_105 = true :=
  branchOK_of_parts b11_105_tabs_ok
    rfl
    b11_105_integral_ok
    b11_105_c0_ok

/-- Branch `b11_106` passes up to the trim. -/
theorem b11_106_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_106_top b11_106 = true :=
  branchOK_of_parts b11_106_tabs_ok
    rfl
    b11_106_integral_ok
    b11_106_c0_ok

/-- Branch `b11_107` passes up to the trim. -/
theorem b11_107_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_107_top b11_107 = true :=
  branchOK_of_parts b11_107_tabs_ok
    rfl
    b11_107_integral_ok
    b11_107_c0_ok

/-- Branch `b11_108` passes up to the trim. -/
theorem b11_108_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_108_top b11_108 = true :=
  branchOK_of_parts b11_108_tabs_ok
    rfl
    b11_108_integral_ok
    b11_108_c0_ok

/-- Branch `b11_109` passes up to the trim. -/
theorem b11_109_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_109_top b11_109 = true :=
  branchOK_of_parts b11_109_tabs_ok
    rfl
    b11_109_integral_ok
    b11_109_c0_ok

/-- Branch `b11_110` passes up to the trim. -/
theorem b11_110_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_110_top b11_110 = true :=
  branchOK_of_parts b11_110_tabs_ok
    rfl
    b11_110_integral_ok
    b11_110_c0_ok

/-- Branch `b11_111` passes up to the trim. -/
theorem b11_111_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_111_top b11_111 = true :=
  branchOK_of_parts b11_111_tabs_ok
    rfl
    b11_111_integral_ok
    b11_111_c0_ok

/-- Branch `b11_112` passes up to the trim. -/
theorem b11_112_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_112_top b11_112 = true :=
  branchOK_of_parts b11_112_tabs_ok
    rfl
    b11_112_integral_ok
    b11_112_c0_ok

/-- Branch `b11_113` passes up to the trim. -/
theorem b11_113_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_113_top b11_113 = true :=
  branchOK_of_parts b11_113_tabs_ok
    rfl
    b11_113_integral_ok
    b11_113_c0_ok

/-- Branch `b11_114` passes up to the trim. -/
theorem b11_114_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_114_top b11_114 = true :=
  branchOK_of_parts b11_114_tabs_ok
    rfl
    b11_114_integral_ok
    b11_114_c0_ok

/-- Branch `b11_115` passes up to the trim. -/
theorem b11_115_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_115_top b11_115 = true :=
  branchOK_of_parts b11_115_tabs_ok
    rfl
    b11_115_integral_ok
    b11_115_c0_ok

/-- Branch `b11_116` passes up to the trim. -/
theorem b11_116_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_116_top b11_116 = true :=
  branchOK_of_parts b11_116_tabs_ok
    rfl
    b11_116_integral_ok
    b11_116_c0_ok

/-- Branch `b11_117` passes up to the trim. -/
theorem b11_117_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_117_top b11_117 = true :=
  branchOK_of_parts b11_117_tabs_ok
    rfl
    b11_117_integral_ok
    b11_117_c0_ok

/-- Branch `b11_118` passes up to the trim. -/
theorem b11_118_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_118_top b11_118 = true :=
  branchOK_of_parts b11_118_tabs_ok
    rfl
    b11_118_integral_ok
    b11_118_c0_ok

/-- Branch `b11_119` passes up to the trim. -/
theorem b11_119_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_119_top b11_119 = true :=
  branchOK_of_parts b11_119_tabs_ok
    rfl
    b11_119_integral_ok
    b11_119_c0_ok

/-- Branch `b11_120` passes up to the trim. -/
theorem b11_120_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_120_top b11_120 = true :=
  branchOK_of_parts b11_120_tabs_ok
    rfl
    b11_120_integral_ok
    b11_120_c0_ok

/-- Branch `b11_121` passes up to the trim. -/
theorem b11_121_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_121_top b11_121 = true :=
  branchOK_of_parts b11_121_tabs_ok
    rfl
    b11_121_integral_ok
    b11_121_c0_ok

/-- Branch `b11_122` passes up to the trim. -/
theorem b11_122_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_122_top b11_122 = true :=
  branchOK_of_parts b11_122_tabs_ok
    rfl
    b11_122_integral_ok
    b11_122_c0_ok

/-- Branch `b11_123` passes up to the trim. -/
theorem b11_123_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_123_top b11_123 = true :=
  branchOK_of_parts b11_123_tabs_ok
    rfl
    b11_123_integral_ok
    b11_123_c0_ok

/-- Branch `b11_124` passes up to the trim. -/
theorem b11_124_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_124_top b11_124 = true :=
  branchOK_of_parts b11_124_tabs_ok
    rfl
    b11_124_integral_ok
    b11_124_c0_ok

/-- Branch `b11_125` passes up to the trim. -/
theorem b11_125_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_125_top b11_125 = true :=
  branchOK_of_parts b11_125_tabs_ok
    rfl
    b11_125_integral_ok
    b11_125_c0_ok

/-- Branch `b11_126` passes up to the trim. -/
theorem b11_126_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_126_top b11_126 = true :=
  branchOK_of_parts b11_126_tabs_ok
    rfl
    b11_126_integral_ok
    b11_126_c0_ok

/-- Branch `b11_127` passes up to the trim. -/
theorem b11_127_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_127_top b11_127 = true :=
  branchOK_of_parts b11_127_tabs_ok
    rfl
    b11_127_integral_ok
    b11_127_c0_ok

/-- Branch `b11_128` passes up to the trim. -/
theorem b11_128_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_128_top b11_128 = true :=
  branchOK_of_parts b11_128_tabs_ok
    rfl
    b11_128_integral_ok
    b11_128_c0_ok

/-- Branch `b11_129` passes up to the trim. -/
theorem b11_129_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_129_top b11_129 = true :=
  branchOK_of_parts b11_129_tabs_ok
    rfl
    b11_129_integral_ok
    b11_129_c0_ok

/-- Branch `b11_130` passes up to the trim. -/
theorem b11_130_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_130_top b11_130 = true :=
  branchOK_of_parts b11_130_tabs_ok
    rfl
    b11_130_integral_ok
    b11_130_c0_ok

/-- Branch `b11_131` passes up to the trim. -/
theorem b11_131_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_131_top b11_131 = true :=
  branchOK_of_parts b11_131_tabs_ok
    rfl
    b11_131_integral_ok
    b11_131_c0_ok

/-- Branch `b11_132` passes up to the trim. -/
theorem b11_132_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_132_top b11_132 = true :=
  branchOK_of_parts b11_132_tabs_ok
    rfl
    b11_132_integral_ok
    b11_132_c0_ok

/-- Branch `b11_133` passes up to the trim. -/
theorem b11_133_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_133_top b11_133 = true :=
  branchOK_of_parts b11_133_tabs_ok
    rfl
    b11_133_integral_ok
    b11_133_c0_ok

/-- Branch `b11_134` passes up to the trim. -/
theorem b11_134_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_134_top b11_134 = true :=
  branchOK_of_parts b11_134_tabs_ok
    rfl
    b11_134_integral_ok
    b11_134_c0_ok

/-- Branch `b11_135` passes up to the trim. -/
theorem b11_135_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_135_top b11_135 = true :=
  branchOK_of_parts b11_135_tabs_ok
    rfl
    b11_135_integral_ok
    b11_135_c0_ok

/-- Branch `b11_136` passes up to the trim. -/
theorem b11_136_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_136_top b11_136 = true :=
  branchOK_of_parts b11_136_tabs_ok
    rfl
    b11_136_integral_ok
    b11_136_c0_ok

/-- Branch `b11_137` passes up to the trim. -/
theorem b11_137_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_137_top b11_137 = true :=
  branchOK_of_parts b11_137_tabs_ok
    rfl
    b11_137_integral_ok
    b11_137_c0_ok

/-- Branch `b11_138` passes up to the trim. -/
theorem b11_138_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_138_top b11_138 = true :=
  branchOK_of_parts b11_138_tabs_ok
    rfl
    b11_138_integral_ok
    b11_138_c0_ok

/-- Branch `b11_139` passes up to the trim. -/
theorem b11_139_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_139_top b11_139 = true :=
  branchOK_of_parts b11_139_tabs_ok
    rfl
    b11_139_integral_ok
    b11_139_c0_ok

/-- Branch `b11_140` passes up to the trim. -/
theorem b11_140_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_140_top b11_140 = true :=
  branchOK_of_parts b11_140_tabs_ok
    rfl
    b11_140_integral_ok
    b11_140_c0_ok

/-- Branch `b11_141` passes up to the trim. -/
theorem b11_141_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_141_top b11_141 = true :=
  branchOK_of_parts b11_141_tabs_ok
    rfl
    b11_141_integral_ok
    b11_141_c0_ok

/-- Branch `b11_142` passes up to the trim. -/
theorem b11_142_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_142_top b11_142 = true :=
  branchOK_of_parts b11_142_tabs_ok
    rfl
    b11_142_integral_ok
    b11_142_c0_ok

/-- Branch `b11_143` passes up to the trim. -/
theorem b11_143_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_143_top b11_143 = true :=
  branchOK_of_parts b11_143_tabs_ok
    rfl
    b11_143_integral_ok
    b11_143_c0_ok

/-- Branch `b11_144` passes up to the trim. -/
theorem b11_144_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_144_top b11_144 = true :=
  branchOK_of_parts b11_144_tabs_ok
    rfl
    b11_144_integral_ok
    b11_144_c0_ok

/-- Branch `b11_145` passes up to the trim. -/
theorem b11_145_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_145_top b11_145 = true :=
  branchOK_of_parts b11_145_tabs_ok
    rfl
    b11_145_integral_ok
    b11_145_c0_ok

/-- Branch `b11_146` passes up to the trim. -/
theorem b11_146_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_146_top b11_146 = true :=
  branchOK_of_parts b11_146_tabs_ok
    rfl
    b11_146_integral_ok
    b11_146_c0_ok

/-- Branch `b11_147` passes up to the trim. -/
theorem b11_147_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_147_top b11_147 = true :=
  branchOK_of_parts b11_147_tabs_ok
    rfl
    b11_147_integral_ok
    b11_147_c0_ok

/-- Branch `b11_148` passes up to the trim. -/
theorem b11_148_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_148_top b11_148 = true :=
  branchOK_of_parts b11_148_tabs_ok
    rfl
    b11_148_integral_ok
    b11_148_c0_ok

/-- Branch `b11_149` passes up to the trim. -/
theorem b11_149_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_149_top b11_149 = true :=
  branchOK_of_parts b11_149_tabs_ok
    rfl
    b11_149_integral_ok
    b11_149_c0_ok

/-- Branch `b11_150` passes up to the trim. -/
theorem b11_150_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_150_top b11_150 = true :=
  branchOK_of_parts b11_150_tabs_ok
    rfl
    b11_150_integral_ok
    b11_150_c0_ok

/-- Branch `b11_151` passes up to the trim. -/
theorem b11_151_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_151_top b11_151 = true :=
  branchOK_of_parts b11_151_tabs_ok
    rfl
    b11_151_integral_ok
    b11_151_c0_ok

/-- Branch `b11_152` passes up to the trim. -/
theorem b11_152_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_152_top b11_152 = true :=
  branchOK_of_parts b11_152_tabs_ok
    rfl
    b11_152_integral_ok
    b11_152_c0_ok

/-- Branch `b11_153` passes up to the trim. -/
theorem b11_153_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_153_top b11_153 = true :=
  branchOK_of_parts b11_153_tabs_ok
    rfl
    b11_153_integral_ok
    b11_153_c0_ok

/-- Branch `b11_154` passes up to the trim. -/
theorem b11_154_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_154_top b11_154 = true :=
  branchOK_of_parts b11_154_tabs_ok
    rfl
    b11_154_integral_ok
    b11_154_c0_ok

/-- Branch `b11_155` passes up to the trim. -/
theorem b11_155_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_155_top b11_155 = true :=
  branchOK_of_parts b11_155_tabs_ok
    rfl
    b11_155_integral_ok
    b11_155_c0_ok

/-- Branch `b11_156` passes up to the trim. -/
theorem b11_156_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_156_top b11_156 = true :=
  branchOK_of_parts b11_156_tabs_ok
    rfl
    b11_156_integral_ok
    b11_156_c0_ok

/-- Branch `b11_157` passes up to the trim. -/
theorem b11_157_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_157_top b11_157 = true :=
  branchOK_of_parts b11_157_tabs_ok
    rfl
    b11_157_integral_ok
    b11_157_c0_ok

/-- Branch `b11_158` passes up to the trim. -/
theorem b11_158_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_158_top b11_158 = true :=
  branchOK_of_parts b11_158_tabs_ok
    rfl
    b11_158_integral_ok
    b11_158_c0_ok

/-- Branch `b11_159` passes up to the trim. -/
theorem b11_159_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_159_top b11_159 = true :=
  branchOK_of_parts b11_159_tabs_ok
    rfl
    b11_159_integral_ok
    b11_159_c0_ok

/-- Branch `b11_160` passes up to the trim. -/
theorem b11_160_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_160_top b11_160 = true :=
  branchOK_of_parts b11_160_tabs_ok
    rfl
    b11_160_integral_ok
    b11_160_c0_ok

/-- Branch `b11_161` passes up to the trim. -/
theorem b11_161_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_161_top b11_161 = true :=
  branchOK_of_parts b11_161_tabs_ok
    rfl
    b11_161_integral_ok
    b11_161_c0_ok

/-- Branch `b11_162` passes up to the trim. -/
theorem b11_162_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_162_top b11_162 = true :=
  branchOK_of_parts b11_162_tabs_ok
    rfl
    b11_162_integral_ok
    b11_162_c0_ok

/-- Branch `b11_163` passes up to the trim. -/
theorem b11_163_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_163_top b11_163 = true :=
  branchOK_of_parts b11_163_tabs_ok
    rfl
    b11_163_integral_ok
    b11_163_c0_ok

/-- Branch `b11_164` passes up to the trim. -/
theorem b11_164_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_164_top b11_164 = true :=
  branchOK_of_parts b11_164_tabs_ok
    rfl
    b11_164_integral_ok
    b11_164_c0_ok

/-- Branch `b11_165` passes up to the trim. -/
theorem b11_165_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_165_top b11_165 = true :=
  branchOK_of_parts b11_165_tabs_ok
    rfl
    b11_165_integral_ok
    b11_165_c0_ok

/-- Branch `b11_166` passes up to the trim. -/
theorem b11_166_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_166_top b11_166 = true :=
  branchOK_of_parts b11_166_tabs_ok
    rfl
    b11_166_integral_ok
    b11_166_c0_ok

/-- Branch `b11_167` passes up to the trim. -/
theorem b11_167_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_167_top b11_167 = true :=
  branchOK_of_parts b11_167_tabs_ok
    rfl
    b11_167_integral_ok
    b11_167_c0_ok

/-- Branch `b11_168` passes up to the trim. -/
theorem b11_168_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_168_top b11_168 = true :=
  branchOK_of_parts b11_168_tabs_ok
    rfl
    b11_168_integral_ok
    b11_168_c0_ok

/-- Branch `b11_169` passes up to the trim. -/
theorem b11_169_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_169_top b11_169 = true :=
  branchOK_of_parts b11_169_tabs_ok
    rfl
    b11_169_integral_ok
    b11_169_c0_ok

/-- Branch `b11_170` passes up to the trim. -/
theorem b11_170_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_170_top b11_170 = true :=
  branchOK_of_parts b11_170_tabs_ok
    rfl
    b11_170_integral_ok
    b11_170_c0_ok

/-- Branch `b11_171` passes up to the trim. -/
theorem b11_171_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_171_top b11_171 = true :=
  branchOK_of_parts b11_171_tabs_ok
    rfl
    b11_171_integral_ok
    b11_171_c0_ok

/-- Branch `b11_172` passes up to the trim. -/
theorem b11_172_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_172_top b11_172 = true :=
  branchOK_of_parts b11_172_tabs_ok
    rfl
    b11_172_integral_ok
    b11_172_c0_ok

/-- Branch `b11_173` passes up to the trim. -/
theorem b11_173_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_173_top b11_173 = true :=
  branchOK_of_parts b11_173_tabs_ok
    rfl
    b11_173_integral_ok
    b11_173_c0_ok

/-- Branch `b11_174` passes up to the trim. -/
theorem b11_174_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_174_top b11_174 = true :=
  branchOK_of_parts b11_174_tabs_ok
    rfl
    b11_174_integral_ok
    b11_174_c0_ok

/-- Branch `b11_175` passes up to the trim. -/
theorem b11_175_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_175_top b11_175 = true :=
  branchOK_of_parts b11_175_tabs_ok
    rfl
    b11_175_integral_ok
    b11_175_c0_ok

/-- Branch `b11_176` passes up to the trim. -/
theorem b11_176_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_176_top b11_176 = true :=
  branchOK_of_parts b11_176_tabs_ok
    rfl
    b11_176_integral_ok
    b11_176_c0_ok

/-- Branch `b11_177` passes up to the trim. -/
theorem b11_177_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_177_top b11_177 = true :=
  branchOK_of_parts b11_177_tabs_ok
    rfl
    b11_177_integral_ok
    b11_177_c0_ok

/-- Branch `b11_178` passes up to the trim. -/
theorem b11_178_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_178_top b11_178 = true :=
  branchOK_of_parts b11_178_tabs_ok
    rfl
    b11_178_integral_ok
    b11_178_c0_ok

/-- Branch `b11_179` passes up to the trim. -/
theorem b11_179_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_179_top b11_179 = true :=
  branchOK_of_parts b11_179_tabs_ok
    rfl
    b11_179_integral_ok
    b11_179_c0_ok

/-- Branch `b11_180` passes up to the trim. -/
theorem b11_180_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_180_top b11_180 = true :=
  branchOK_of_parts b11_180_tabs_ok
    rfl
    b11_180_integral_ok
    b11_180_c0_ok

/-- Branch `b11_181` passes up to the trim. -/
theorem b11_181_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_181_top b11_181 = true :=
  branchOK_of_parts b11_181_tabs_ok
    rfl
    b11_181_integral_ok
    b11_181_c0_ok

/-- Branch `b11_182` passes up to the trim. -/
theorem b11_182_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_182_top b11_182 = true :=
  branchOK_of_parts b11_182_tabs_ok
    rfl
    b11_182_integral_ok
    b11_182_c0_ok

/-- Branch `b11_183` passes up to the trim. -/
theorem b11_183_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_183_top b11_183 = true :=
  branchOK_of_parts b11_183_tabs_ok
    rfl
    b11_183_integral_ok
    b11_183_c0_ok

/-- Branch `b11_184` passes up to the trim. -/
theorem b11_184_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_184_top b11_184 = true :=
  branchOK_of_parts b11_184_tabs_ok
    rfl
    b11_184_integral_ok
    b11_184_c0_ok

/-- Branch `b11_185` passes up to the trim. -/
theorem b11_185_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_185_top b11_185 = true :=
  branchOK_of_parts b11_185_tabs_ok
    rfl
    b11_185_integral_ok
    b11_185_c0_ok

/-- Branch `b11_186` passes up to the trim. -/
theorem b11_186_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_186_top b11_186 = true :=
  branchOK_of_parts b11_186_tabs_ok
    rfl
    b11_186_integral_ok
    b11_186_c0_ok

/-- Branch `b11_187` passes up to the trim. -/
theorem b11_187_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_187_top b11_187 = true :=
  branchOK_of_parts b11_187_tabs_ok
    rfl
    b11_187_integral_ok
    b11_187_c0_ok

/-- Branch `b11_188` passes up to the trim. -/
theorem b11_188_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_188_top b11_188 = true :=
  branchOK_of_parts b11_188_tabs_ok
    rfl
    b11_188_integral_ok
    b11_188_c0_ok

/-- Branch `b11_189` passes up to the trim. -/
theorem b11_189_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_189_top b11_189 = true :=
  branchOK_of_parts b11_189_tabs_ok
    rfl
    b11_189_integral_ok
    b11_189_c0_ok

/-- Branch `b11_190` passes up to the trim. -/
theorem b11_190_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_190_top b11_190 = true :=
  branchOK_of_parts b11_190_tabs_ok
    rfl
    b11_190_integral_ok
    b11_190_c0_ok

/-- Branch `b11_191` passes up to the trim. -/
theorem b11_191_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_191_top b11_191 = true :=
  branchOK_of_parts b11_191_tabs_ok
    rfl
    b11_191_integral_ok
    b11_191_c0_ok

/-- Branch `b11_192` passes up to the trim. -/
theorem b11_192_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_192_top b11_192 = true :=
  branchOK_of_parts b11_192_tabs_ok
    rfl
    b11_192_integral_ok
    b11_192_c0_ok

/-- Branch `b11_193` passes up to the trim. -/
theorem b11_193_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_193_top b11_193 = true :=
  branchOK_of_parts b11_193_tabs_ok
    rfl
    b11_193_integral_ok
    b11_193_c0_ok

/-- Branch `b11_194` passes up to the trim. -/
theorem b11_194_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_194_top b11_194 = true :=
  branchOK_of_parts b11_194_tabs_ok
    rfl
    b11_194_integral_ok
    b11_194_c0_ok

/-- Branch `b11_195` passes up to the trim. -/
theorem b11_195_ok :
    branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ b11_195_top b11_195 = true :=
  branchOK_of_parts b11_195_tabs_ok
    rfl
    b11_195_integral_ok
    b11_195_c0_ok

/-- Top alternatives and branches 0 of band 11. -/
def band11Pairs0 : List (Spec × Branch) := [
  (b11_0_top, b11_0),
  (b11_1_top, b11_1),
  (b11_2_top, b11_2),
  (b11_3_top, b11_3),
  (b11_4_top, b11_4),
  (b11_5_top, b11_5),
  (b11_6_top, b11_6),
  (b11_7_top, b11_7),
  (b11_8_top, b11_8),
  (b11_9_top, b11_9),
  (b11_10_top, b11_10),
  (b11_11_top, b11_11),
  (b11_12_top, b11_12),
  (b11_13_top, b11_13),
  (b11_14_top, b11_14),
  (b11_15_top, b11_15),
  (b11_16_top, b11_16),
  (b11_17_top, b11_17),
  (b11_18_top, b11_18),
  (b11_19_top, b11_19),
  (b11_20_top, b11_20),
  (b11_21_top, b11_21),
  (b11_22_top, b11_22),
  (b11_23_top, b11_23),
  (b11_24_top, b11_24),
  (b11_25_top, b11_25),
  (b11_26_top, b11_26),
  (b11_27_top, b11_27),
  (b11_28_top, b11_28),
  (b11_29_top, b11_29),
  (b11_30_top, b11_30),
  (b11_31_top, b11_31)]

/-- The branches 0 of band 11 pass up to the trim. -/
theorem band11Pairs0_ok :
    ∀ q ∈ band11Pairs0, branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ q.1 q.2 = true :=
  List.forall_mem_cons.mpr <| And.intro b11_0_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_1_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_2_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_3_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_4_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_5_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_6_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_7_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_8_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_9_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_10_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_11_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_12_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_13_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_14_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_15_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_16_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_17_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_18_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_19_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_20_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_21_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_22_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_23_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_24_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_25_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_26_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_27_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_28_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_29_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_30_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_31_ok <|
    List.forall_mem_nil _

/-- Top alternatives and branches 1 of band 11. -/
def band11Pairs1 : List (Spec × Branch) := [
  (b11_32_top, b11_32),
  (b11_33_top, b11_33),
  (b11_34_top, b11_34),
  (b11_35_top, b11_35),
  (b11_36_top, b11_36),
  (b11_37_top, b11_37),
  (b11_38_top, b11_38),
  (b11_39_top, b11_39),
  (b11_40_top, b11_40),
  (b11_41_top, b11_41),
  (b11_42_top, b11_42),
  (b11_43_top, b11_43),
  (b11_44_top, b11_44),
  (b11_45_top, b11_45),
  (b11_46_top, b11_46),
  (b11_47_top, b11_47),
  (b11_48_top, b11_48),
  (b11_49_top, b11_49),
  (b11_50_top, b11_50),
  (b11_51_top, b11_51),
  (b11_52_top, b11_52),
  (b11_53_top, b11_53),
  (b11_54_top, b11_54),
  (b11_55_top, b11_55),
  (b11_56_top, b11_56),
  (b11_57_top, b11_57),
  (b11_58_top, b11_58),
  (b11_59_top, b11_59),
  (b11_60_top, b11_60),
  (b11_61_top, b11_61),
  (b11_62_top, b11_62),
  (b11_63_top, b11_63)]

/-- The branches 1 of band 11 pass up to the trim. -/
theorem band11Pairs1_ok :
    ∀ q ∈ band11Pairs1, branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ q.1 q.2 = true :=
  List.forall_mem_cons.mpr <| And.intro b11_32_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_33_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_34_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_35_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_36_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_37_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_38_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_39_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_40_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_41_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_42_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_43_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_44_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_45_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_46_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_47_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_48_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_49_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_50_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_51_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_52_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_53_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_54_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_55_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_56_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_57_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_58_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_59_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_60_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_61_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_62_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_63_ok <|
    List.forall_mem_nil _

/-- Top alternatives and branches 2 of band 11. -/
def band11Pairs2 : List (Spec × Branch) := [
  (b11_64_top, b11_64),
  (b11_65_top, b11_65),
  (b11_66_top, b11_66),
  (b11_67_top, b11_67),
  (b11_68_top, b11_68),
  (b11_69_top, b11_69),
  (b11_70_top, b11_70),
  (b11_71_top, b11_71),
  (b11_72_top, b11_72),
  (b11_73_top, b11_73),
  (b11_74_top, b11_74),
  (b11_75_top, b11_75),
  (b11_76_top, b11_76),
  (b11_77_top, b11_77),
  (b11_78_top, b11_78),
  (b11_79_top, b11_79),
  (b11_80_top, b11_80),
  (b11_81_top, b11_81),
  (b11_82_top, b11_82),
  (b11_83_top, b11_83),
  (b11_84_top, b11_84),
  (b11_85_top, b11_85),
  (b11_86_top, b11_86),
  (b11_87_top, b11_87),
  (b11_88_top, b11_88),
  (b11_89_top, b11_89),
  (b11_90_top, b11_90),
  (b11_91_top, b11_91),
  (b11_92_top, b11_92),
  (b11_93_top, b11_93),
  (b11_94_top, b11_94),
  (b11_95_top, b11_95)]

/-- The branches 2 of band 11 pass up to the trim. -/
theorem band11Pairs2_ok :
    ∀ q ∈ band11Pairs2, branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ q.1 q.2 = true :=
  List.forall_mem_cons.mpr <| And.intro b11_64_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_65_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_66_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_67_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_68_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_69_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_70_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_71_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_72_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_73_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_74_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_75_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_76_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_77_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_78_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_79_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_80_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_81_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_82_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_83_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_84_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_85_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_86_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_87_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_88_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_89_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_90_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_91_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_92_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_93_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_94_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_95_ok <|
    List.forall_mem_nil _

/-- Top alternatives and branches 3 of band 11. -/
def band11Pairs3 : List (Spec × Branch) := [
  (b11_96_top, b11_96),
  (b11_97_top, b11_97),
  (b11_98_top, b11_98),
  (b11_99_top, b11_99),
  (b11_100_top, b11_100),
  (b11_101_top, b11_101),
  (b11_102_top, b11_102),
  (b11_103_top, b11_103),
  (b11_104_top, b11_104),
  (b11_105_top, b11_105),
  (b11_106_top, b11_106),
  (b11_107_top, b11_107),
  (b11_108_top, b11_108),
  (b11_109_top, b11_109),
  (b11_110_top, b11_110),
  (b11_111_top, b11_111),
  (b11_112_top, b11_112),
  (b11_113_top, b11_113),
  (b11_114_top, b11_114),
  (b11_115_top, b11_115),
  (b11_116_top, b11_116),
  (b11_117_top, b11_117),
  (b11_118_top, b11_118),
  (b11_119_top, b11_119),
  (b11_120_top, b11_120),
  (b11_121_top, b11_121),
  (b11_122_top, b11_122),
  (b11_123_top, b11_123),
  (b11_124_top, b11_124),
  (b11_125_top, b11_125),
  (b11_126_top, b11_126),
  (b11_127_top, b11_127)]

/-- The branches 3 of band 11 pass up to the trim. -/
theorem band11Pairs3_ok :
    ∀ q ∈ band11Pairs3, branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ q.1 q.2 = true :=
  List.forall_mem_cons.mpr <| And.intro b11_96_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_97_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_98_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_99_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_100_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_101_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_102_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_103_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_104_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_105_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_106_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_107_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_108_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_109_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_110_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_111_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_112_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_113_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_114_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_115_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_116_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_117_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_118_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_119_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_120_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_121_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_122_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_123_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_124_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_125_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_126_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_127_ok <|
    List.forall_mem_nil _

/-- Top alternatives and branches 4 of band 11. -/
def band11Pairs4 : List (Spec × Branch) := [
  (b11_128_top, b11_128),
  (b11_129_top, b11_129),
  (b11_130_top, b11_130),
  (b11_131_top, b11_131),
  (b11_132_top, b11_132),
  (b11_133_top, b11_133),
  (b11_134_top, b11_134),
  (b11_135_top, b11_135),
  (b11_136_top, b11_136),
  (b11_137_top, b11_137),
  (b11_138_top, b11_138),
  (b11_139_top, b11_139),
  (b11_140_top, b11_140),
  (b11_141_top, b11_141),
  (b11_142_top, b11_142),
  (b11_143_top, b11_143),
  (b11_144_top, b11_144),
  (b11_145_top, b11_145),
  (b11_146_top, b11_146),
  (b11_147_top, b11_147),
  (b11_148_top, b11_148),
  (b11_149_top, b11_149),
  (b11_150_top, b11_150),
  (b11_151_top, b11_151),
  (b11_152_top, b11_152),
  (b11_153_top, b11_153),
  (b11_154_top, b11_154),
  (b11_155_top, b11_155),
  (b11_156_top, b11_156),
  (b11_157_top, b11_157),
  (b11_158_top, b11_158),
  (b11_159_top, b11_159)]

/-- The branches 4 of band 11 pass up to the trim. -/
theorem band11Pairs4_ok :
    ∀ q ∈ band11Pairs4, branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ q.1 q.2 = true :=
  List.forall_mem_cons.mpr <| And.intro b11_128_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_129_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_130_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_131_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_132_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_133_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_134_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_135_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_136_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_137_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_138_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_139_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_140_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_141_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_142_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_143_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_144_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_145_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_146_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_147_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_148_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_149_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_150_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_151_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_152_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_153_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_154_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_155_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_156_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_157_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_158_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_159_ok <|
    List.forall_mem_nil _

/-- Top alternatives and branches 5 of band 11. -/
def band11Pairs5 : List (Spec × Branch) := [
  (b11_160_top, b11_160),
  (b11_161_top, b11_161),
  (b11_162_top, b11_162),
  (b11_163_top, b11_163),
  (b11_164_top, b11_164),
  (b11_165_top, b11_165),
  (b11_166_top, b11_166),
  (b11_167_top, b11_167),
  (b11_168_top, b11_168),
  (b11_169_top, b11_169),
  (b11_170_top, b11_170),
  (b11_171_top, b11_171),
  (b11_172_top, b11_172),
  (b11_173_top, b11_173),
  (b11_174_top, b11_174),
  (b11_175_top, b11_175),
  (b11_176_top, b11_176),
  (b11_177_top, b11_177),
  (b11_178_top, b11_178),
  (b11_179_top, b11_179),
  (b11_180_top, b11_180),
  (b11_181_top, b11_181),
  (b11_182_top, b11_182),
  (b11_183_top, b11_183),
  (b11_184_top, b11_184),
  (b11_185_top, b11_185),
  (b11_186_top, b11_186),
  (b11_187_top, b11_187),
  (b11_188_top, b11_188),
  (b11_189_top, b11_189),
  (b11_190_top, b11_190),
  (b11_191_top, b11_191)]

/-- The branches 5 of band 11 pass up to the trim. -/
theorem band11Pairs5_ok :
    ∀ q ∈ band11Pairs5, branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ q.1 q.2 = true :=
  List.forall_mem_cons.mpr <| And.intro b11_160_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_161_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_162_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_163_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_164_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_165_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_166_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_167_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_168_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_169_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_170_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_171_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_172_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_173_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_174_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_175_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_176_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_177_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_178_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_179_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_180_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_181_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_182_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_183_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_184_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_185_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_186_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_187_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_188_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_189_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_190_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_191_ok <|
    List.forall_mem_nil _

/-- Top alternatives and branches 6 of band 11. -/
def band11Pairs6 : List (Spec × Branch) := [
  (b11_192_top, b11_192),
  (b11_193_top, b11_193),
  (b11_194_top, b11_194),
  (b11_195_top, b11_195)]

/-- The branches 6 of band 11 pass up to the trim. -/
theorem band11Pairs6_ok :
    ∀ q ∈ band11Pairs6, branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ q.1 q.2 = true :=
  List.forall_mem_cons.mpr <| And.intro b11_192_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_193_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_194_ok <|
    List.forall_mem_cons.mpr <| And.intro b11_195_ok <|
    List.forall_mem_nil _

/-- The top alternatives and branches of band 11. -/
def band11Pairs : List (Spec × Branch) :=
  band11Pairs0 ++
  (band11Pairs1 ++
  (band11Pairs2 ++
  (band11Pairs3 ++
  (band11Pairs4 ++
  (band11Pairs5 ++
  band11Pairs6)))))

/-- The listed tops of band 11 are its top alternatives. -/
theorem band11_tops :
    specsSame (topSpecs 27720 11) (band11Pairs.map Prod.fst) = true := by
  decide +kernel

/-- Every top alternative of band 11 has a branch passing up to the trim. -/
theorem band11_branches :
    ∀ tp ∈ topSpecs 27720 11,
      ∃ b, branchOK 27720 11 ⟨10660167290773, 199999999999999⟩ tp b = true :=
  exists_branchOK band11_tops
    (List.forall_mem_append.mpr <| And.intro band11Pairs0_ok <|
    List.forall_mem_append.mpr <| And.intro band11Pairs1_ok <|
    List.forall_mem_append.mpr <| And.intro band11Pairs2_ok <|
    List.forall_mem_append.mpr <| And.intro band11Pairs3_ok <|
    List.forall_mem_append.mpr <| And.intro band11Pairs4_ok <|
    List.forall_mem_append.mpr <| And.intro band11Pairs5_ok <|
    band11Pairs6_ok)

end Erdos361.Certificates.BandsCoupled
