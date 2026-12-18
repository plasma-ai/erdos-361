module

public import Erdos361.Certificates.BandsCoupled.BranchSound
public import Erdos361.Certificates.BandsCoupled.Band12Check0
public import Erdos361.Certificates.BandsCoupled.Band12Check1
public import Erdos361.Certificates.BandsCoupled.Band12Check2
public import Erdos361.Certificates.BandsCoupled.Band12Check3
public import Erdos361.Certificates.BandsCoupled.Band12Check4
public import Erdos361.Certificates.BandsCoupled.Band12Check5
public import Erdos361.Certificates.BandsCoupled.Band12Check6
public import Erdos361.Certificates.BandsCoupled.Band12Check7

/-! # The coupled certificate of band 12 -/

@[expose] public section

namespace Erdos361.Certificates.BandsCoupled

/-- Branch `b12_0` passes up to the trim. -/
theorem b12_0_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_0_top b12_0 = true :=
  branchOK_of_parts b12_0_tabs_ok
    rfl
    b12_0_integral_ok
    b12_0_c0_ok

/-- Branch `b12_1` passes up to the trim. -/
theorem b12_1_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_1_top b12_1 = true :=
  branchOK_of_parts b12_1_tabs_ok
    (anchorsOK_cons_of (anchorsOK_single b12_1_a0_h_ok (n := 60) (by decide +kernel)
      (altsOK_append (lo := 0) (n₁ := 17) (n₂ := 43)
        b12_1_a0_s0_ok <|
      altsOK_append (lo := 17) (n₁ := 14) (n₂ := 29)
        b12_1_a0_s1_ok <|
      altsOK_append (lo := 31) (n₁ := 12) (n₂ := 17)
        b12_1_a0_s2_ok <|
      altsOK_append (lo := 43) (n₁ := 10) (n₂ := 7)
        b12_1_a0_s3_ok <|
      b12_1_a0_s4_ok))
    (anchorsOK_cons_of (anchorsOK_single b12_1_a1_h_ok (n := 54) (by decide +kernel)
      (altsOK_append (lo := 0) (n₁ := 15) (n₂ := 39)
        b12_1_a1_s0_ok <|
      altsOK_append (lo := 15) (n₁ := 12) (n₂ := 27)
        b12_1_a1_s1_ok <|
      altsOK_append (lo := 27) (n₁ := 10) (n₂ := 17)
        b12_1_a1_s2_ok <|
      altsOK_append (lo := 37) (n₁ := 8) (n₂ := 9)
        b12_1_a1_s3_ok <|
      altsOK_append (lo := 45) (n₁ := 6) (n₂ := 3)
        b12_1_a1_s4_ok <|
      b12_1_a1_s5_ok))
    rfl))
    b12_1_integral_ok
    b12_1_c0_ok

/-- Branch `b12_2` passes up to the trim. -/
theorem b12_2_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_2_top b12_2 = true :=
  branchOK_of_parts b12_2_tabs_ok
    rfl
    b12_2_integral_ok
    b12_2_c0_ok

/-- Branch `b12_3` passes up to the trim. -/
theorem b12_3_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_3_top b12_3 = true :=
  branchOK_of_parts b12_3_tabs_ok
    rfl
    b12_3_integral_ok
    b12_3_c0_ok

/-- Branch `b12_4` passes up to the trim. -/
theorem b12_4_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_4_top b12_4 = true :=
  branchOK_of_parts b12_4_tabs_ok
    rfl
    b12_4_integral_ok
    b12_4_c0_ok

/-- Branch `b12_5` passes up to the trim. -/
theorem b12_5_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_5_top b12_5 = true :=
  branchOK_of_parts b12_5_tabs_ok
    rfl
    b12_5_integral_ok
    b12_5_c0_ok

/-- Branch `b12_6` passes up to the trim. -/
theorem b12_6_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_6_top b12_6 = true :=
  branchOK_of_parts b12_6_tabs_ok
    (anchorsOK_cons_of (anchorsOK_single b12_6_a0_h_ok (n := 60) (by decide +kernel)
      (altsOK_append (lo := 0) (n₁ := 4) (n₂ := 56)
        b12_6_a0_s0_ok <|
      altsOK_append (lo := 4) (n₁ := 4) (n₂ := 52)
        b12_6_a0_s1_ok <|
      altsOK_append (lo := 8) (n₁ := 3) (n₂ := 49)
        b12_6_a0_s2_ok <|
      altsOK_append (lo := 11) (n₁ := 4) (n₂ := 45)
        b12_6_a0_s3_ok <|
      altsOK_append (lo := 15) (n₁ := 3) (n₂ := 42)
        b12_6_a0_s4_ok <|
      altsOK_append (lo := 18) (n₁ := 3) (n₂ := 39)
        b12_6_a0_s5_ok <|
      altsOK_append (lo := 21) (n₁ := 3) (n₂ := 36)
        b12_6_a0_s6_ok <|
      altsOK_append (lo := 24) (n₁ := 2) (n₂ := 34)
        b12_6_a0_s7_ok <|
      altsOK_append (lo := 26) (n₁ := 3) (n₂ := 31)
        b12_6_a0_s8_ok <|
      altsOK_append (lo := 29) (n₁ := 3) (n₂ := 28)
        b12_6_a0_s9_ok <|
      altsOK_append (lo := 32) (n₁ := 3) (n₂ := 25)
        b12_6_a0_s10_ok <|
      altsOK_append (lo := 35) (n₁ := 4) (n₂ := 21)
        b12_6_a0_s11_ok <|
      altsOK_append (lo := 39) (n₁ := 3) (n₂ := 18)
        b12_6_a0_s12_ok <|
      altsOK_append (lo := 42) (n₁ := 3) (n₂ := 15)
        b12_6_a0_s13_ok <|
      altsOK_append (lo := 45) (n₁ := 2) (n₂ := 13)
        b12_6_a0_s14_ok <|
      altsOK_append (lo := 47) (n₁ := 1) (n₂ := 12)
        b12_6_a0_s15_ok <|
      altsOK_append (lo := 48) (n₁ := 2) (n₂ := 10)
        b12_6_a0_s16_ok <|
      altsOK_append (lo := 50) (n₁ := 3) (n₂ := 7)
        b12_6_a0_s17_ok <|
      altsOK_append (lo := 53) (n₁ := 3) (n₂ := 4)
        b12_6_a0_s18_ok <|
      b12_6_a0_s19_ok))
    (anchorsOK_cons_of (anchorsOK_single b12_6_a1_h_ok (n := 54) (by decide +kernel)
      (altsOK_append (lo := 0) (n₁ := 4) (n₂ := 50)
        b12_6_a1_s0_ok <|
      altsOK_append (lo := 4) (n₁ := 3) (n₂ := 47)
        b12_6_a1_s1_ok <|
      altsOK_append (lo := 7) (n₁ := 4) (n₂ := 43)
        b12_6_a1_s2_ok <|
      altsOK_append (lo := 11) (n₁ := 3) (n₂ := 40)
        b12_6_a1_s3_ok <|
      altsOK_append (lo := 14) (n₁ := 2) (n₂ := 38)
        b12_6_a1_s4_ok <|
      altsOK_append (lo := 16) (n₁ := 2) (n₂ := 36)
        b12_6_a1_s5_ok <|
      altsOK_append (lo := 18) (n₁ := 2) (n₂ := 34)
        b12_6_a1_s6_ok <|
      altsOK_append (lo := 20) (n₁ := 1) (n₂ := 33)
        b12_6_a1_s7_ok <|
      altsOK_append (lo := 21) (n₁ := 2) (n₂ := 31)
        b12_6_a1_s8_ok <|
      altsOK_append (lo := 23) (n₁ := 3) (n₂ := 28)
        b12_6_a1_s9_ok <|
      altsOK_append (lo := 26) (n₁ := 3) (n₂ := 25)
        b12_6_a1_s10_ok <|
      altsOK_append (lo := 29) (n₁ := 3) (n₂ := 22)
        b12_6_a1_s11_ok <|
      altsOK_append (lo := 32) (n₁ := 3) (n₂ := 19)
        b12_6_a1_s12_ok <|
      altsOK_append (lo := 35) (n₁ := 3) (n₂ := 16)
        b12_6_a1_s13_ok <|
      altsOK_append (lo := 38) (n₁ := 3) (n₂ := 13)
        b12_6_a1_s14_ok <|
      altsOK_append (lo := 41) (n₁ := 2) (n₂ := 11)
        b12_6_a1_s15_ok <|
      altsOK_append (lo := 43) (n₁ := 2) (n₂ := 9)
        b12_6_a1_s16_ok <|
      altsOK_append (lo := 45) (n₁ := 2) (n₂ := 7)
        b12_6_a1_s17_ok <|
      altsOK_append (lo := 47) (n₁ := 4) (n₂ := 3)
        b12_6_a1_s18_ok <|
      b12_6_a1_s19_ok))
    rfl))
    b12_6_integral_ok
    b12_6_c0_ok

/-- Branch `b12_7` passes up to the trim. -/
theorem b12_7_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_7_top b12_7 = true :=
  branchOK_of_parts b12_7_tabs_ok
    rfl
    b12_7_integral_ok
    b12_7_c0_ok

/-- Branch `b12_8` passes up to the trim. -/
theorem b12_8_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_8_top b12_8 = true :=
  branchOK_of_parts b12_8_tabs_ok
    rfl
    b12_8_integral_ok
    b12_8_c0_ok

/-- Branch `b12_9` passes up to the trim. -/
theorem b12_9_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_9_top b12_9 = true :=
  branchOK_of_parts b12_9_tabs_ok
    rfl
    b12_9_integral_ok
    b12_9_c0_ok

/-- Branch `b12_10` passes up to the trim. -/
theorem b12_10_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_10_top b12_10 = true :=
  branchOK_of_parts b12_10_tabs_ok
    rfl
    b12_10_integral_ok
    b12_10_c0_ok

/-- Branch `b12_11` passes up to the trim. -/
theorem b12_11_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_11_top b12_11 = true :=
  branchOK_of_parts b12_11_tabs_ok
    rfl
    b12_11_integral_ok
    b12_11_c0_ok

/-- Branch `b12_12` passes up to the trim. -/
theorem b12_12_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_12_top b12_12 = true :=
  branchOK_of_parts b12_12_tabs_ok
    rfl
    b12_12_integral_ok
    b12_12_c0_ok

/-- Branch `b12_13` passes up to the trim. -/
theorem b12_13_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_13_top b12_13 = true :=
  branchOK_of_parts b12_13_tabs_ok
    rfl
    b12_13_integral_ok
    b12_13_c0_ok

/-- Branch `b12_14` passes up to the trim. -/
theorem b12_14_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_14_top b12_14 = true :=
  branchOK_of_parts b12_14_tabs_ok
    rfl
    b12_14_integral_ok
    b12_14_c0_ok

/-- Branch `b12_15` passes up to the trim. -/
theorem b12_15_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_15_top b12_15 = true :=
  branchOK_of_parts b12_15_tabs_ok
    rfl
    b12_15_integral_ok
    b12_15_c0_ok

/-- Branch `b12_16` passes up to the trim. -/
theorem b12_16_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_16_top b12_16 = true :=
  branchOK_of_parts b12_16_tabs_ok
    rfl
    b12_16_integral_ok
    b12_16_c0_ok

/-- Branch `b12_17` passes up to the trim. -/
theorem b12_17_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_17_top b12_17 = true :=
  branchOK_of_parts b12_17_tabs_ok
    rfl
    b12_17_integral_ok
    b12_17_c0_ok

/-- Branch `b12_18` passes up to the trim. -/
theorem b12_18_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_18_top b12_18 = true :=
  branchOK_of_parts b12_18_tabs_ok
    rfl
    b12_18_integral_ok
    b12_18_c0_ok

/-- Branch `b12_19` passes up to the trim. -/
theorem b12_19_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_19_top b12_19 = true :=
  branchOK_of_parts b12_19_tabs_ok
    rfl
    b12_19_integral_ok
    b12_19_c0_ok

/-- Branch `b12_20` passes up to the trim. -/
theorem b12_20_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_20_top b12_20 = true :=
  branchOK_of_parts b12_20_tabs_ok
    rfl
    b12_20_integral_ok
    b12_20_c0_ok

/-- Branch `b12_21` passes up to the trim. -/
theorem b12_21_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_21_top b12_21 = true :=
  branchOK_of_parts b12_21_tabs_ok
    rfl
    b12_21_integral_ok
    b12_21_c0_ok

/-- Branch `b12_22` passes up to the trim. -/
theorem b12_22_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_22_top b12_22 = true :=
  branchOK_of_parts b12_22_tabs_ok
    rfl
    b12_22_integral_ok
    b12_22_c0_ok

/-- Branch `b12_23` passes up to the trim. -/
theorem b12_23_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_23_top b12_23 = true :=
  branchOK_of_parts b12_23_tabs_ok
    rfl
    b12_23_integral_ok
    b12_23_c0_ok

/-- Branch `b12_24` passes up to the trim. -/
theorem b12_24_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_24_top b12_24 = true :=
  branchOK_of_parts b12_24_tabs_ok
    rfl
    b12_24_integral_ok
    b12_24_c0_ok

/-- Branch `b12_25` passes up to the trim. -/
theorem b12_25_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_25_top b12_25 = true :=
  branchOK_of_parts b12_25_tabs_ok
    rfl
    b12_25_integral_ok
    b12_25_c0_ok

/-- Branch `b12_26` passes up to the trim. -/
theorem b12_26_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_26_top b12_26 = true :=
  branchOK_of_parts b12_26_tabs_ok
    rfl
    b12_26_integral_ok
    b12_26_c0_ok

/-- Branch `b12_27` passes up to the trim. -/
theorem b12_27_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_27_top b12_27 = true :=
  branchOK_of_parts b12_27_tabs_ok
    rfl
    b12_27_integral_ok
    b12_27_c0_ok

/-- Branch `b12_28` passes up to the trim. -/
theorem b12_28_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_28_top b12_28 = true :=
  branchOK_of_parts b12_28_tabs_ok
    rfl
    b12_28_integral_ok
    b12_28_c0_ok

/-- Branch `b12_29` passes up to the trim. -/
theorem b12_29_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_29_top b12_29 = true :=
  branchOK_of_parts b12_29_tabs_ok
    rfl
    b12_29_integral_ok
    b12_29_c0_ok

/-- Branch `b12_30` passes up to the trim. -/
theorem b12_30_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_30_top b12_30 = true :=
  branchOK_of_parts b12_30_tabs_ok
    rfl
    b12_30_integral_ok
    b12_30_c0_ok

/-- Branch `b12_31` passes up to the trim. -/
theorem b12_31_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_31_top b12_31 = true :=
  branchOK_of_parts b12_31_tabs_ok
    rfl
    b12_31_integral_ok
    b12_31_c0_ok

/-- Branch `b12_32` passes up to the trim. -/
theorem b12_32_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_32_top b12_32 = true :=
  branchOK_of_parts b12_32_tabs_ok
    rfl
    b12_32_integral_ok
    b12_32_c0_ok

/-- Branch `b12_33` passes up to the trim. -/
theorem b12_33_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_33_top b12_33 = true :=
  branchOK_of_parts b12_33_tabs_ok
    rfl
    b12_33_integral_ok
    b12_33_c0_ok

/-- Branch `b12_34` passes up to the trim. -/
theorem b12_34_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_34_top b12_34 = true :=
  branchOK_of_parts b12_34_tabs_ok
    rfl
    b12_34_integral_ok
    b12_34_c0_ok

/-- Branch `b12_35` passes up to the trim. -/
theorem b12_35_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_35_top b12_35 = true :=
  branchOK_of_parts b12_35_tabs_ok
    rfl
    b12_35_integral_ok
    b12_35_c0_ok

/-- Branch `b12_36` passes up to the trim. -/
theorem b12_36_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_36_top b12_36 = true :=
  branchOK_of_parts b12_36_tabs_ok
    rfl
    b12_36_integral_ok
    b12_36_c0_ok

/-- Branch `b12_37` passes up to the trim. -/
theorem b12_37_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_37_top b12_37 = true :=
  branchOK_of_parts b12_37_tabs_ok
    rfl
    b12_37_integral_ok
    b12_37_c0_ok

/-- Branch `b12_38` passes up to the trim. -/
theorem b12_38_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_38_top b12_38 = true :=
  branchOK_of_parts b12_38_tabs_ok
    rfl
    b12_38_integral_ok
    b12_38_c0_ok

/-- Branch `b12_39` passes up to the trim. -/
theorem b12_39_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_39_top b12_39 = true :=
  branchOK_of_parts b12_39_tabs_ok
    rfl
    b12_39_integral_ok
    b12_39_c0_ok

/-- Branch `b12_40` passes up to the trim. -/
theorem b12_40_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_40_top b12_40 = true :=
  branchOK_of_parts b12_40_tabs_ok
    rfl
    b12_40_integral_ok
    b12_40_c0_ok

/-- Branch `b12_41` passes up to the trim. -/
theorem b12_41_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_41_top b12_41 = true :=
  branchOK_of_parts b12_41_tabs_ok
    rfl
    b12_41_integral_ok
    b12_41_c0_ok

/-- Branch `b12_42` passes up to the trim. -/
theorem b12_42_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_42_top b12_42 = true :=
  branchOK_of_parts b12_42_tabs_ok
    rfl
    b12_42_integral_ok
    b12_42_c0_ok

/-- Branch `b12_43` passes up to the trim. -/
theorem b12_43_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_43_top b12_43 = true :=
  branchOK_of_parts b12_43_tabs_ok
    rfl
    b12_43_integral_ok
    b12_43_c0_ok

/-- Branch `b12_44` passes up to the trim. -/
theorem b12_44_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_44_top b12_44 = true :=
  branchOK_of_parts b12_44_tabs_ok
    rfl
    b12_44_integral_ok
    b12_44_c0_ok

/-- Branch `b12_45` passes up to the trim. -/
theorem b12_45_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_45_top b12_45 = true :=
  branchOK_of_parts b12_45_tabs_ok
    rfl
    b12_45_integral_ok
    b12_45_c0_ok

/-- Branch `b12_46` passes up to the trim. -/
theorem b12_46_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_46_top b12_46 = true :=
  branchOK_of_parts b12_46_tabs_ok
    rfl
    b12_46_integral_ok
    b12_46_c0_ok

/-- Branch `b12_47` passes up to the trim. -/
theorem b12_47_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_47_top b12_47 = true :=
  branchOK_of_parts b12_47_tabs_ok
    rfl
    b12_47_integral_ok
    b12_47_c0_ok

/-- Branch `b12_48` passes up to the trim. -/
theorem b12_48_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_48_top b12_48 = true :=
  branchOK_of_parts b12_48_tabs_ok
    rfl
    b12_48_integral_ok
    b12_48_c0_ok

/-- Branch `b12_49` passes up to the trim. -/
theorem b12_49_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_49_top b12_49 = true :=
  branchOK_of_parts b12_49_tabs_ok
    rfl
    b12_49_integral_ok
    b12_49_c0_ok

/-- Branch `b12_50` passes up to the trim. -/
theorem b12_50_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_50_top b12_50 = true :=
  branchOK_of_parts b12_50_tabs_ok
    rfl
    b12_50_integral_ok
    b12_50_c0_ok

/-- Branch `b12_51` passes up to the trim. -/
theorem b12_51_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_51_top b12_51 = true :=
  branchOK_of_parts b12_51_tabs_ok
    rfl
    b12_51_integral_ok
    b12_51_c0_ok

/-- Branch `b12_52` passes up to the trim. -/
theorem b12_52_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_52_top b12_52 = true :=
  branchOK_of_parts b12_52_tabs_ok
    rfl
    b12_52_integral_ok
    b12_52_c0_ok

/-- Branch `b12_53` passes up to the trim. -/
theorem b12_53_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_53_top b12_53 = true :=
  branchOK_of_parts b12_53_tabs_ok
    rfl
    b12_53_integral_ok
    b12_53_c0_ok

/-- Branch `b12_54` passes up to the trim. -/
theorem b12_54_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_54_top b12_54 = true :=
  branchOK_of_parts b12_54_tabs_ok
    rfl
    b12_54_integral_ok
    b12_54_c0_ok

/-- Branch `b12_55` passes up to the trim. -/
theorem b12_55_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_55_top b12_55 = true :=
  branchOK_of_parts b12_55_tabs_ok
    rfl
    b12_55_integral_ok
    b12_55_c0_ok

/-- Branch `b12_56` passes up to the trim. -/
theorem b12_56_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_56_top b12_56 = true :=
  branchOK_of_parts b12_56_tabs_ok
    rfl
    b12_56_integral_ok
    b12_56_c0_ok

/-- Branch `b12_57` passes up to the trim. -/
theorem b12_57_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_57_top b12_57 = true :=
  branchOK_of_parts b12_57_tabs_ok
    rfl
    b12_57_integral_ok
    b12_57_c0_ok

/-- Branch `b12_58` passes up to the trim. -/
theorem b12_58_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_58_top b12_58 = true :=
  branchOK_of_parts b12_58_tabs_ok
    rfl
    b12_58_integral_ok
    b12_58_c0_ok

/-- Branch `b12_59` passes up to the trim. -/
theorem b12_59_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_59_top b12_59 = true :=
  branchOK_of_parts b12_59_tabs_ok
    rfl
    b12_59_integral_ok
    b12_59_c0_ok

/-- Branch `b12_60` passes up to the trim. -/
theorem b12_60_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_60_top b12_60 = true :=
  branchOK_of_parts b12_60_tabs_ok
    rfl
    b12_60_integral_ok
    b12_60_c0_ok

/-- Branch `b12_61` passes up to the trim. -/
theorem b12_61_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_61_top b12_61 = true :=
  branchOK_of_parts b12_61_tabs_ok
    rfl
    b12_61_integral_ok
    b12_61_c0_ok

/-- Branch `b12_62` passes up to the trim. -/
theorem b12_62_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_62_top b12_62 = true :=
  branchOK_of_parts b12_62_tabs_ok
    rfl
    b12_62_integral_ok
    b12_62_c0_ok

/-- Branch `b12_63` passes up to the trim. -/
theorem b12_63_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_63_top b12_63 = true :=
  branchOK_of_parts b12_63_tabs_ok
    rfl
    b12_63_integral_ok
    b12_63_c0_ok

/-- Branch `b12_64` passes up to the trim. -/
theorem b12_64_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_64_top b12_64 = true :=
  branchOK_of_parts b12_64_tabs_ok
    rfl
    b12_64_integral_ok
    b12_64_c0_ok

/-- Branch `b12_65` passes up to the trim. -/
theorem b12_65_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_65_top b12_65 = true :=
  branchOK_of_parts b12_65_tabs_ok
    rfl
    b12_65_integral_ok
    b12_65_c0_ok

/-- Branch `b12_66` passes up to the trim. -/
theorem b12_66_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_66_top b12_66 = true :=
  branchOK_of_parts b12_66_tabs_ok
    rfl
    b12_66_integral_ok
    b12_66_c0_ok

/-- Branch `b12_67` passes up to the trim. -/
theorem b12_67_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_67_top b12_67 = true :=
  branchOK_of_parts b12_67_tabs_ok
    rfl
    b12_67_integral_ok
    b12_67_c0_ok

/-- Branch `b12_68` passes up to the trim. -/
theorem b12_68_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_68_top b12_68 = true :=
  branchOK_of_parts b12_68_tabs_ok
    rfl
    b12_68_integral_ok
    b12_68_c0_ok

/-- Branch `b12_69` passes up to the trim. -/
theorem b12_69_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_69_top b12_69 = true :=
  branchOK_of_parts b12_69_tabs_ok
    rfl
    b12_69_integral_ok
    b12_69_c0_ok

/-- Branch `b12_70` passes up to the trim. -/
theorem b12_70_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_70_top b12_70 = true :=
  branchOK_of_parts b12_70_tabs_ok
    rfl
    b12_70_integral_ok
    b12_70_c0_ok

/-- Branch `b12_71` passes up to the trim. -/
theorem b12_71_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_71_top b12_71 = true :=
  branchOK_of_parts b12_71_tabs_ok
    rfl
    b12_71_integral_ok
    b12_71_c0_ok

/-- Branch `b12_72` passes up to the trim. -/
theorem b12_72_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_72_top b12_72 = true :=
  branchOK_of_parts b12_72_tabs_ok
    rfl
    b12_72_integral_ok
    b12_72_c0_ok

/-- Branch `b12_73` passes up to the trim. -/
theorem b12_73_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_73_top b12_73 = true :=
  branchOK_of_parts b12_73_tabs_ok
    rfl
    b12_73_integral_ok
    b12_73_c0_ok

/-- Branch `b12_74` passes up to the trim. -/
theorem b12_74_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_74_top b12_74 = true :=
  branchOK_of_parts b12_74_tabs_ok
    rfl
    b12_74_integral_ok
    b12_74_c0_ok

/-- Branch `b12_75` passes up to the trim. -/
theorem b12_75_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_75_top b12_75 = true :=
  branchOK_of_parts b12_75_tabs_ok
    rfl
    b12_75_integral_ok
    b12_75_c0_ok

/-- Branch `b12_76` passes up to the trim. -/
theorem b12_76_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_76_top b12_76 = true :=
  branchOK_of_parts b12_76_tabs_ok
    rfl
    b12_76_integral_ok
    b12_76_c0_ok

/-- Branch `b12_77` passes up to the trim. -/
theorem b12_77_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_77_top b12_77 = true :=
  branchOK_of_parts b12_77_tabs_ok
    rfl
    b12_77_integral_ok
    b12_77_c0_ok

/-- Branch `b12_78` passes up to the trim. -/
theorem b12_78_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_78_top b12_78 = true :=
  branchOK_of_parts b12_78_tabs_ok
    rfl
    b12_78_integral_ok
    b12_78_c0_ok

/-- Branch `b12_79` passes up to the trim. -/
theorem b12_79_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_79_top b12_79 = true :=
  branchOK_of_parts b12_79_tabs_ok
    rfl
    b12_79_integral_ok
    b12_79_c0_ok

/-- Branch `b12_80` passes up to the trim. -/
theorem b12_80_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_80_top b12_80 = true :=
  branchOK_of_parts b12_80_tabs_ok
    rfl
    b12_80_integral_ok
    b12_80_c0_ok

/-- Branch `b12_81` passes up to the trim. -/
theorem b12_81_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_81_top b12_81 = true :=
  branchOK_of_parts b12_81_tabs_ok
    rfl
    b12_81_integral_ok
    b12_81_c0_ok

/-- Branch `b12_82` passes up to the trim. -/
theorem b12_82_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_82_top b12_82 = true :=
  branchOK_of_parts b12_82_tabs_ok
    rfl
    b12_82_integral_ok
    b12_82_c0_ok

/-- Branch `b12_83` passes up to the trim. -/
theorem b12_83_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_83_top b12_83 = true :=
  branchOK_of_parts b12_83_tabs_ok
    rfl
    b12_83_integral_ok
    b12_83_c0_ok

/-- Branch `b12_84` passes up to the trim. -/
theorem b12_84_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_84_top b12_84 = true :=
  branchOK_of_parts b12_84_tabs_ok
    rfl
    b12_84_integral_ok
    b12_84_c0_ok

/-- Branch `b12_85` passes up to the trim. -/
theorem b12_85_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_85_top b12_85 = true :=
  branchOK_of_parts b12_85_tabs_ok
    rfl
    b12_85_integral_ok
    b12_85_c0_ok

/-- Branch `b12_86` passes up to the trim. -/
theorem b12_86_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_86_top b12_86 = true :=
  branchOK_of_parts b12_86_tabs_ok
    rfl
    b12_86_integral_ok
    b12_86_c0_ok

/-- Branch `b12_87` passes up to the trim. -/
theorem b12_87_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_87_top b12_87 = true :=
  branchOK_of_parts b12_87_tabs_ok
    rfl
    b12_87_integral_ok
    b12_87_c0_ok

/-- Branch `b12_88` passes up to the trim. -/
theorem b12_88_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_88_top b12_88 = true :=
  branchOK_of_parts b12_88_tabs_ok
    rfl
    b12_88_integral_ok
    b12_88_c0_ok

/-- Branch `b12_89` passes up to the trim. -/
theorem b12_89_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_89_top b12_89 = true :=
  branchOK_of_parts b12_89_tabs_ok
    rfl
    b12_89_integral_ok
    b12_89_c0_ok

/-- Branch `b12_90` passes up to the trim. -/
theorem b12_90_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_90_top b12_90 = true :=
  branchOK_of_parts b12_90_tabs_ok
    rfl
    b12_90_integral_ok
    b12_90_c0_ok

/-- Branch `b12_91` passes up to the trim. -/
theorem b12_91_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_91_top b12_91 = true :=
  branchOK_of_parts b12_91_tabs_ok
    rfl
    b12_91_integral_ok
    b12_91_c0_ok

/-- Branch `b12_92` passes up to the trim. -/
theorem b12_92_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_92_top b12_92 = true :=
  branchOK_of_parts b12_92_tabs_ok
    rfl
    b12_92_integral_ok
    b12_92_c0_ok

/-- Branch `b12_93` passes up to the trim. -/
theorem b12_93_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_93_top b12_93 = true :=
  branchOK_of_parts b12_93_tabs_ok
    rfl
    b12_93_integral_ok
    b12_93_c0_ok

/-- Branch `b12_94` passes up to the trim. -/
theorem b12_94_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_94_top b12_94 = true :=
  branchOK_of_parts b12_94_tabs_ok
    rfl
    b12_94_integral_ok
    b12_94_c0_ok

/-- Branch `b12_95` passes up to the trim. -/
theorem b12_95_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_95_top b12_95 = true :=
  branchOK_of_parts b12_95_tabs_ok
    rfl
    b12_95_integral_ok
    b12_95_c0_ok

/-- Branch `b12_96` passes up to the trim. -/
theorem b12_96_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_96_top b12_96 = true :=
  branchOK_of_parts b12_96_tabs_ok
    rfl
    b12_96_integral_ok
    b12_96_c0_ok

/-- Branch `b12_97` passes up to the trim. -/
theorem b12_97_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_97_top b12_97 = true :=
  branchOK_of_parts b12_97_tabs_ok
    rfl
    b12_97_integral_ok
    b12_97_c0_ok

/-- Branch `b12_98` passes up to the trim. -/
theorem b12_98_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_98_top b12_98 = true :=
  branchOK_of_parts b12_98_tabs_ok
    rfl
    b12_98_integral_ok
    b12_98_c0_ok

/-- Branch `b12_99` passes up to the trim. -/
theorem b12_99_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_99_top b12_99 = true :=
  branchOK_of_parts b12_99_tabs_ok
    rfl
    b12_99_integral_ok
    b12_99_c0_ok

/-- Branch `b12_100` passes up to the trim. -/
theorem b12_100_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_100_top b12_100 = true :=
  branchOK_of_parts b12_100_tabs_ok
    rfl
    b12_100_integral_ok
    b12_100_c0_ok

/-- Branch `b12_101` passes up to the trim. -/
theorem b12_101_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_101_top b12_101 = true :=
  branchOK_of_parts b12_101_tabs_ok
    rfl
    b12_101_integral_ok
    b12_101_c0_ok

/-- Branch `b12_102` passes up to the trim. -/
theorem b12_102_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_102_top b12_102 = true :=
  branchOK_of_parts b12_102_tabs_ok
    rfl
    b12_102_integral_ok
    b12_102_c0_ok

/-- Branch `b12_103` passes up to the trim. -/
theorem b12_103_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_103_top b12_103 = true :=
  branchOK_of_parts b12_103_tabs_ok
    rfl
    b12_103_integral_ok
    b12_103_c0_ok

/-- Branch `b12_104` passes up to the trim. -/
theorem b12_104_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_104_top b12_104 = true :=
  branchOK_of_parts b12_104_tabs_ok
    rfl
    b12_104_integral_ok
    b12_104_c0_ok

/-- Branch `b12_105` passes up to the trim. -/
theorem b12_105_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_105_top b12_105 = true :=
  branchOK_of_parts b12_105_tabs_ok
    rfl
    b12_105_integral_ok
    b12_105_c0_ok

/-- Branch `b12_106` passes up to the trim. -/
theorem b12_106_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_106_top b12_106 = true :=
  branchOK_of_parts b12_106_tabs_ok
    rfl
    b12_106_integral_ok
    b12_106_c0_ok

/-- Branch `b12_107` passes up to the trim. -/
theorem b12_107_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_107_top b12_107 = true :=
  branchOK_of_parts b12_107_tabs_ok
    rfl
    b12_107_integral_ok
    b12_107_c0_ok

/-- Branch `b12_108` passes up to the trim. -/
theorem b12_108_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_108_top b12_108 = true :=
  branchOK_of_parts b12_108_tabs_ok
    rfl
    b12_108_integral_ok
    b12_108_c0_ok

/-- Branch `b12_109` passes up to the trim. -/
theorem b12_109_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_109_top b12_109 = true :=
  branchOK_of_parts b12_109_tabs_ok
    rfl
    b12_109_integral_ok
    b12_109_c0_ok

/-- Branch `b12_110` passes up to the trim. -/
theorem b12_110_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_110_top b12_110 = true :=
  branchOK_of_parts b12_110_tabs_ok
    rfl
    b12_110_integral_ok
    b12_110_c0_ok

/-- Branch `b12_111` passes up to the trim. -/
theorem b12_111_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_111_top b12_111 = true :=
  branchOK_of_parts b12_111_tabs_ok
    rfl
    b12_111_integral_ok
    b12_111_c0_ok

/-- Branch `b12_112` passes up to the trim. -/
theorem b12_112_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_112_top b12_112 = true :=
  branchOK_of_parts b12_112_tabs_ok
    rfl
    b12_112_integral_ok
    b12_112_c0_ok

/-- Branch `b12_113` passes up to the trim. -/
theorem b12_113_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_113_top b12_113 = true :=
  branchOK_of_parts b12_113_tabs_ok
    rfl
    b12_113_integral_ok
    b12_113_c0_ok

/-- Branch `b12_114` passes up to the trim. -/
theorem b12_114_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_114_top b12_114 = true :=
  branchOK_of_parts b12_114_tabs_ok
    rfl
    b12_114_integral_ok
    b12_114_c0_ok

/-- Branch `b12_115` passes up to the trim. -/
theorem b12_115_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_115_top b12_115 = true :=
  branchOK_of_parts b12_115_tabs_ok
    rfl
    b12_115_integral_ok
    b12_115_c0_ok

/-- Branch `b12_116` passes up to the trim. -/
theorem b12_116_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_116_top b12_116 = true :=
  branchOK_of_parts b12_116_tabs_ok
    rfl
    b12_116_integral_ok
    b12_116_c0_ok

/-- Branch `b12_117` passes up to the trim. -/
theorem b12_117_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_117_top b12_117 = true :=
  branchOK_of_parts b12_117_tabs_ok
    rfl
    b12_117_integral_ok
    b12_117_c0_ok

/-- Branch `b12_118` passes up to the trim. -/
theorem b12_118_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_118_top b12_118 = true :=
  branchOK_of_parts b12_118_tabs_ok
    rfl
    b12_118_integral_ok
    b12_118_c0_ok

/-- Branch `b12_119` passes up to the trim. -/
theorem b12_119_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_119_top b12_119 = true :=
  branchOK_of_parts b12_119_tabs_ok
    rfl
    b12_119_integral_ok
    b12_119_c0_ok

/-- Branch `b12_120` passes up to the trim. -/
theorem b12_120_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_120_top b12_120 = true :=
  branchOK_of_parts b12_120_tabs_ok
    rfl
    b12_120_integral_ok
    b12_120_c0_ok

/-- Branch `b12_121` passes up to the trim. -/
theorem b12_121_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_121_top b12_121 = true :=
  branchOK_of_parts b12_121_tabs_ok
    rfl
    b12_121_integral_ok
    b12_121_c0_ok

/-- Branch `b12_122` passes up to the trim. -/
theorem b12_122_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_122_top b12_122 = true :=
  branchOK_of_parts b12_122_tabs_ok
    rfl
    b12_122_integral_ok
    b12_122_c0_ok

/-- Branch `b12_123` passes up to the trim. -/
theorem b12_123_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_123_top b12_123 = true :=
  branchOK_of_parts b12_123_tabs_ok
    rfl
    b12_123_integral_ok
    b12_123_c0_ok

/-- Branch `b12_124` passes up to the trim. -/
theorem b12_124_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_124_top b12_124 = true :=
  branchOK_of_parts b12_124_tabs_ok
    rfl
    b12_124_integral_ok
    b12_124_c0_ok

/-- Branch `b12_125` passes up to the trim. -/
theorem b12_125_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_125_top b12_125 = true :=
  branchOK_of_parts b12_125_tabs_ok
    rfl
    b12_125_integral_ok
    b12_125_c0_ok

/-- Branch `b12_126` passes up to the trim. -/
theorem b12_126_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_126_top b12_126 = true :=
  branchOK_of_parts b12_126_tabs_ok
    rfl
    b12_126_integral_ok
    b12_126_c0_ok

/-- Branch `b12_127` passes up to the trim. -/
theorem b12_127_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_127_top b12_127 = true :=
  branchOK_of_parts b12_127_tabs_ok
    rfl
    b12_127_integral_ok
    b12_127_c0_ok

/-- Branch `b12_128` passes up to the trim. -/
theorem b12_128_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_128_top b12_128 = true :=
  branchOK_of_parts b12_128_tabs_ok
    rfl
    b12_128_integral_ok
    b12_128_c0_ok

/-- Branch `b12_129` passes up to the trim. -/
theorem b12_129_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_129_top b12_129 = true :=
  branchOK_of_parts b12_129_tabs_ok
    rfl
    b12_129_integral_ok
    b12_129_c0_ok

/-- Branch `b12_130` passes up to the trim. -/
theorem b12_130_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_130_top b12_130 = true :=
  branchOK_of_parts b12_130_tabs_ok
    rfl
    b12_130_integral_ok
    b12_130_c0_ok

/-- Branch `b12_131` passes up to the trim. -/
theorem b12_131_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_131_top b12_131 = true :=
  branchOK_of_parts b12_131_tabs_ok
    rfl
    b12_131_integral_ok
    b12_131_c0_ok

/-- Branch `b12_132` passes up to the trim. -/
theorem b12_132_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_132_top b12_132 = true :=
  branchOK_of_parts b12_132_tabs_ok
    rfl
    b12_132_integral_ok
    b12_132_c0_ok

/-- Branch `b12_133` passes up to the trim. -/
theorem b12_133_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_133_top b12_133 = true :=
  branchOK_of_parts b12_133_tabs_ok
    rfl
    b12_133_integral_ok
    b12_133_c0_ok

/-- Branch `b12_134` passes up to the trim. -/
theorem b12_134_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_134_top b12_134 = true :=
  branchOK_of_parts b12_134_tabs_ok
    rfl
    b12_134_integral_ok
    b12_134_c0_ok

/-- Branch `b12_135` passes up to the trim. -/
theorem b12_135_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_135_top b12_135 = true :=
  branchOK_of_parts b12_135_tabs_ok
    rfl
    b12_135_integral_ok
    b12_135_c0_ok

/-- Branch `b12_136` passes up to the trim. -/
theorem b12_136_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_136_top b12_136 = true :=
  branchOK_of_parts b12_136_tabs_ok
    rfl
    b12_136_integral_ok
    b12_136_c0_ok

/-- Branch `b12_137` passes up to the trim. -/
theorem b12_137_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_137_top b12_137 = true :=
  branchOK_of_parts b12_137_tabs_ok
    rfl
    b12_137_integral_ok
    b12_137_c0_ok

/-- Branch `b12_138` passes up to the trim. -/
theorem b12_138_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_138_top b12_138 = true :=
  branchOK_of_parts b12_138_tabs_ok
    rfl
    b12_138_integral_ok
    b12_138_c0_ok

/-- Branch `b12_139` passes up to the trim. -/
theorem b12_139_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_139_top b12_139 = true :=
  branchOK_of_parts b12_139_tabs_ok
    rfl
    b12_139_integral_ok
    b12_139_c0_ok

/-- Branch `b12_140` passes up to the trim. -/
theorem b12_140_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_140_top b12_140 = true :=
  branchOK_of_parts b12_140_tabs_ok
    rfl
    b12_140_integral_ok
    b12_140_c0_ok

/-- Branch `b12_141` passes up to the trim. -/
theorem b12_141_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_141_top b12_141 = true :=
  branchOK_of_parts b12_141_tabs_ok
    rfl
    b12_141_integral_ok
    b12_141_c0_ok

/-- Branch `b12_142` passes up to the trim. -/
theorem b12_142_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_142_top b12_142 = true :=
  branchOK_of_parts b12_142_tabs_ok
    rfl
    b12_142_integral_ok
    b12_142_c0_ok

/-- Branch `b12_143` passes up to the trim. -/
theorem b12_143_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_143_top b12_143 = true :=
  branchOK_of_parts b12_143_tabs_ok
    rfl
    b12_143_integral_ok
    b12_143_c0_ok

/-- Branch `b12_144` passes up to the trim. -/
theorem b12_144_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_144_top b12_144 = true :=
  branchOK_of_parts b12_144_tabs_ok
    rfl
    b12_144_integral_ok
    b12_144_c0_ok

/-- Branch `b12_145` passes up to the trim. -/
theorem b12_145_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_145_top b12_145 = true :=
  branchOK_of_parts b12_145_tabs_ok
    rfl
    b12_145_integral_ok
    b12_145_c0_ok

/-- Branch `b12_146` passes up to the trim. -/
theorem b12_146_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_146_top b12_146 = true :=
  branchOK_of_parts b12_146_tabs_ok
    rfl
    b12_146_integral_ok
    b12_146_c0_ok

/-- Branch `b12_147` passes up to the trim. -/
theorem b12_147_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_147_top b12_147 = true :=
  branchOK_of_parts b12_147_tabs_ok
    rfl
    b12_147_integral_ok
    b12_147_c0_ok

/-- Branch `b12_148` passes up to the trim. -/
theorem b12_148_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_148_top b12_148 = true :=
  branchOK_of_parts b12_148_tabs_ok
    rfl
    b12_148_integral_ok
    b12_148_c0_ok

/-- Branch `b12_149` passes up to the trim. -/
theorem b12_149_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_149_top b12_149 = true :=
  branchOK_of_parts b12_149_tabs_ok
    rfl
    b12_149_integral_ok
    b12_149_c0_ok

/-- Branch `b12_150` passes up to the trim. -/
theorem b12_150_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_150_top b12_150 = true :=
  branchOK_of_parts b12_150_tabs_ok
    rfl
    b12_150_integral_ok
    b12_150_c0_ok

/-- Branch `b12_151` passes up to the trim. -/
theorem b12_151_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_151_top b12_151 = true :=
  branchOK_of_parts b12_151_tabs_ok
    rfl
    b12_151_integral_ok
    b12_151_c0_ok

/-- Branch `b12_152` passes up to the trim. -/
theorem b12_152_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_152_top b12_152 = true :=
  branchOK_of_parts b12_152_tabs_ok
    rfl
    b12_152_integral_ok
    b12_152_c0_ok

/-- Branch `b12_153` passes up to the trim. -/
theorem b12_153_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_153_top b12_153 = true :=
  branchOK_of_parts b12_153_tabs_ok
    rfl
    b12_153_integral_ok
    b12_153_c0_ok

/-- Branch `b12_154` passes up to the trim. -/
theorem b12_154_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_154_top b12_154 = true :=
  branchOK_of_parts b12_154_tabs_ok
    rfl
    b12_154_integral_ok
    b12_154_c0_ok

/-- Branch `b12_155` passes up to the trim. -/
theorem b12_155_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_155_top b12_155 = true :=
  branchOK_of_parts b12_155_tabs_ok
    rfl
    b12_155_integral_ok
    b12_155_c0_ok

/-- Branch `b12_156` passes up to the trim. -/
theorem b12_156_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_156_top b12_156 = true :=
  branchOK_of_parts b12_156_tabs_ok
    rfl
    b12_156_integral_ok
    b12_156_c0_ok

/-- Branch `b12_157` passes up to the trim. -/
theorem b12_157_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_157_top b12_157 = true :=
  branchOK_of_parts b12_157_tabs_ok
    rfl
    b12_157_integral_ok
    b12_157_c0_ok

/-- Branch `b12_158` passes up to the trim. -/
theorem b12_158_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_158_top b12_158 = true :=
  branchOK_of_parts b12_158_tabs_ok
    rfl
    b12_158_integral_ok
    b12_158_c0_ok

/-- Branch `b12_159` passes up to the trim. -/
theorem b12_159_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_159_top b12_159 = true :=
  branchOK_of_parts b12_159_tabs_ok
    rfl
    b12_159_integral_ok
    b12_159_c0_ok

/-- Branch `b12_160` passes up to the trim. -/
theorem b12_160_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_160_top b12_160 = true :=
  branchOK_of_parts b12_160_tabs_ok
    rfl
    b12_160_integral_ok
    b12_160_c0_ok

/-- Branch `b12_161` passes up to the trim. -/
theorem b12_161_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_161_top b12_161 = true :=
  branchOK_of_parts b12_161_tabs_ok
    rfl
    b12_161_integral_ok
    b12_161_c0_ok

/-- Branch `b12_162` passes up to the trim. -/
theorem b12_162_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_162_top b12_162 = true :=
  branchOK_of_parts b12_162_tabs_ok
    rfl
    b12_162_integral_ok
    b12_162_c0_ok

/-- Branch `b12_163` passes up to the trim. -/
theorem b12_163_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_163_top b12_163 = true :=
  branchOK_of_parts b12_163_tabs_ok
    rfl
    b12_163_integral_ok
    b12_163_c0_ok

/-- Branch `b12_164` passes up to the trim. -/
theorem b12_164_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_164_top b12_164 = true :=
  branchOK_of_parts b12_164_tabs_ok
    rfl
    b12_164_integral_ok
    b12_164_c0_ok

/-- Branch `b12_165` passes up to the trim. -/
theorem b12_165_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_165_top b12_165 = true :=
  branchOK_of_parts b12_165_tabs_ok
    rfl
    b12_165_integral_ok
    b12_165_c0_ok

/-- Branch `b12_166` passes up to the trim. -/
theorem b12_166_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_166_top b12_166 = true :=
  branchOK_of_parts b12_166_tabs_ok
    rfl
    b12_166_integral_ok
    b12_166_c0_ok

/-- Branch `b12_167` passes up to the trim. -/
theorem b12_167_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_167_top b12_167 = true :=
  branchOK_of_parts b12_167_tabs_ok
    rfl
    b12_167_integral_ok
    b12_167_c0_ok

/-- Branch `b12_168` passes up to the trim. -/
theorem b12_168_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_168_top b12_168 = true :=
  branchOK_of_parts b12_168_tabs_ok
    rfl
    b12_168_integral_ok
    b12_168_c0_ok

/-- Branch `b12_169` passes up to the trim. -/
theorem b12_169_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_169_top b12_169 = true :=
  branchOK_of_parts b12_169_tabs_ok
    rfl
    b12_169_integral_ok
    b12_169_c0_ok

/-- Branch `b12_170` passes up to the trim. -/
theorem b12_170_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_170_top b12_170 = true :=
  branchOK_of_parts b12_170_tabs_ok
    rfl
    b12_170_integral_ok
    b12_170_c0_ok

/-- Branch `b12_171` passes up to the trim. -/
theorem b12_171_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_171_top b12_171 = true :=
  branchOK_of_parts b12_171_tabs_ok
    rfl
    b12_171_integral_ok
    b12_171_c0_ok

/-- Branch `b12_172` passes up to the trim. -/
theorem b12_172_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_172_top b12_172 = true :=
  branchOK_of_parts b12_172_tabs_ok
    rfl
    b12_172_integral_ok
    b12_172_c0_ok

/-- Branch `b12_173` passes up to the trim. -/
theorem b12_173_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_173_top b12_173 = true :=
  branchOK_of_parts b12_173_tabs_ok
    rfl
    b12_173_integral_ok
    b12_173_c0_ok

/-- Branch `b12_174` passes up to the trim. -/
theorem b12_174_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_174_top b12_174 = true :=
  branchOK_of_parts b12_174_tabs_ok
    rfl
    b12_174_integral_ok
    b12_174_c0_ok

/-- Branch `b12_175` passes up to the trim. -/
theorem b12_175_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_175_top b12_175 = true :=
  branchOK_of_parts b12_175_tabs_ok
    rfl
    b12_175_integral_ok
    b12_175_c0_ok

/-- Branch `b12_176` passes up to the trim. -/
theorem b12_176_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_176_top b12_176 = true :=
  branchOK_of_parts b12_176_tabs_ok
    rfl
    b12_176_integral_ok
    b12_176_c0_ok

/-- Branch `b12_177` passes up to the trim. -/
theorem b12_177_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_177_top b12_177 = true :=
  branchOK_of_parts b12_177_tabs_ok
    rfl
    b12_177_integral_ok
    b12_177_c0_ok

/-- Branch `b12_178` passes up to the trim. -/
theorem b12_178_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_178_top b12_178 = true :=
  branchOK_of_parts b12_178_tabs_ok
    rfl
    b12_178_integral_ok
    b12_178_c0_ok

/-- Branch `b12_179` passes up to the trim. -/
theorem b12_179_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_179_top b12_179 = true :=
  branchOK_of_parts b12_179_tabs_ok
    rfl
    b12_179_integral_ok
    b12_179_c0_ok

/-- Branch `b12_180` passes up to the trim. -/
theorem b12_180_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_180_top b12_180 = true :=
  branchOK_of_parts b12_180_tabs_ok
    rfl
    b12_180_integral_ok
    b12_180_c0_ok

/-- Branch `b12_181` passes up to the trim. -/
theorem b12_181_ok :
    branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ b12_181_top b12_181 = true :=
  branchOK_of_parts b12_181_tabs_ok
    rfl
    b12_181_integral_ok
    b12_181_c0_ok

/-- Top alternatives and branches 0 of band 12. -/
def band12Pairs0 : List (Spec × Branch) := [
  (b12_0_top, b12_0),
  (b12_1_top, b12_1),
  (b12_2_top, b12_2),
  (b12_3_top, b12_3),
  (b12_4_top, b12_4),
  (b12_5_top, b12_5),
  (b12_6_top, b12_6),
  (b12_7_top, b12_7),
  (b12_8_top, b12_8),
  (b12_9_top, b12_9),
  (b12_10_top, b12_10),
  (b12_11_top, b12_11),
  (b12_12_top, b12_12),
  (b12_13_top, b12_13),
  (b12_14_top, b12_14),
  (b12_15_top, b12_15),
  (b12_16_top, b12_16),
  (b12_17_top, b12_17),
  (b12_18_top, b12_18),
  (b12_19_top, b12_19),
  (b12_20_top, b12_20),
  (b12_21_top, b12_21),
  (b12_22_top, b12_22),
  (b12_23_top, b12_23),
  (b12_24_top, b12_24),
  (b12_25_top, b12_25),
  (b12_26_top, b12_26),
  (b12_27_top, b12_27),
  (b12_28_top, b12_28),
  (b12_29_top, b12_29),
  (b12_30_top, b12_30),
  (b12_31_top, b12_31)]

/-- The branches 0 of band 12 pass up to the trim. -/
theorem band12Pairs0_ok :
    ∀ q ∈ band12Pairs0, branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ q.1 q.2 = true :=
  List.forall_mem_cons.mpr <| And.intro b12_0_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_1_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_2_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_3_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_4_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_5_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_6_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_7_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_8_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_9_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_10_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_11_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_12_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_13_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_14_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_15_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_16_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_17_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_18_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_19_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_20_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_21_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_22_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_23_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_24_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_25_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_26_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_27_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_28_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_29_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_30_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_31_ok <|
    List.forall_mem_nil _

/-- Top alternatives and branches 1 of band 12. -/
def band12Pairs1 : List (Spec × Branch) := [
  (b12_32_top, b12_32),
  (b12_33_top, b12_33),
  (b12_34_top, b12_34),
  (b12_35_top, b12_35),
  (b12_36_top, b12_36),
  (b12_37_top, b12_37),
  (b12_38_top, b12_38),
  (b12_39_top, b12_39),
  (b12_40_top, b12_40),
  (b12_41_top, b12_41),
  (b12_42_top, b12_42),
  (b12_43_top, b12_43),
  (b12_44_top, b12_44),
  (b12_45_top, b12_45),
  (b12_46_top, b12_46),
  (b12_47_top, b12_47),
  (b12_48_top, b12_48),
  (b12_49_top, b12_49),
  (b12_50_top, b12_50),
  (b12_51_top, b12_51),
  (b12_52_top, b12_52),
  (b12_53_top, b12_53),
  (b12_54_top, b12_54),
  (b12_55_top, b12_55),
  (b12_56_top, b12_56),
  (b12_57_top, b12_57),
  (b12_58_top, b12_58),
  (b12_59_top, b12_59),
  (b12_60_top, b12_60),
  (b12_61_top, b12_61),
  (b12_62_top, b12_62),
  (b12_63_top, b12_63)]

/-- The branches 1 of band 12 pass up to the trim. -/
theorem band12Pairs1_ok :
    ∀ q ∈ band12Pairs1, branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ q.1 q.2 = true :=
  List.forall_mem_cons.mpr <| And.intro b12_32_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_33_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_34_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_35_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_36_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_37_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_38_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_39_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_40_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_41_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_42_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_43_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_44_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_45_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_46_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_47_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_48_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_49_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_50_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_51_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_52_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_53_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_54_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_55_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_56_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_57_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_58_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_59_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_60_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_61_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_62_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_63_ok <|
    List.forall_mem_nil _

/-- Top alternatives and branches 2 of band 12. -/
def band12Pairs2 : List (Spec × Branch) := [
  (b12_64_top, b12_64),
  (b12_65_top, b12_65),
  (b12_66_top, b12_66),
  (b12_67_top, b12_67),
  (b12_68_top, b12_68),
  (b12_69_top, b12_69),
  (b12_70_top, b12_70),
  (b12_71_top, b12_71),
  (b12_72_top, b12_72),
  (b12_73_top, b12_73),
  (b12_74_top, b12_74),
  (b12_75_top, b12_75),
  (b12_76_top, b12_76),
  (b12_77_top, b12_77),
  (b12_78_top, b12_78),
  (b12_79_top, b12_79),
  (b12_80_top, b12_80),
  (b12_81_top, b12_81),
  (b12_82_top, b12_82),
  (b12_83_top, b12_83),
  (b12_84_top, b12_84),
  (b12_85_top, b12_85),
  (b12_86_top, b12_86),
  (b12_87_top, b12_87),
  (b12_88_top, b12_88),
  (b12_89_top, b12_89),
  (b12_90_top, b12_90),
  (b12_91_top, b12_91),
  (b12_92_top, b12_92),
  (b12_93_top, b12_93),
  (b12_94_top, b12_94),
  (b12_95_top, b12_95)]

/-- The branches 2 of band 12 pass up to the trim. -/
theorem band12Pairs2_ok :
    ∀ q ∈ band12Pairs2, branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ q.1 q.2 = true :=
  List.forall_mem_cons.mpr <| And.intro b12_64_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_65_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_66_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_67_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_68_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_69_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_70_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_71_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_72_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_73_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_74_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_75_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_76_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_77_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_78_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_79_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_80_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_81_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_82_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_83_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_84_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_85_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_86_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_87_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_88_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_89_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_90_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_91_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_92_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_93_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_94_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_95_ok <|
    List.forall_mem_nil _

/-- Top alternatives and branches 3 of band 12. -/
def band12Pairs3 : List (Spec × Branch) := [
  (b12_96_top, b12_96),
  (b12_97_top, b12_97),
  (b12_98_top, b12_98),
  (b12_99_top, b12_99),
  (b12_100_top, b12_100),
  (b12_101_top, b12_101),
  (b12_102_top, b12_102),
  (b12_103_top, b12_103),
  (b12_104_top, b12_104),
  (b12_105_top, b12_105),
  (b12_106_top, b12_106),
  (b12_107_top, b12_107),
  (b12_108_top, b12_108),
  (b12_109_top, b12_109),
  (b12_110_top, b12_110),
  (b12_111_top, b12_111),
  (b12_112_top, b12_112),
  (b12_113_top, b12_113),
  (b12_114_top, b12_114),
  (b12_115_top, b12_115),
  (b12_116_top, b12_116),
  (b12_117_top, b12_117),
  (b12_118_top, b12_118),
  (b12_119_top, b12_119),
  (b12_120_top, b12_120),
  (b12_121_top, b12_121),
  (b12_122_top, b12_122),
  (b12_123_top, b12_123),
  (b12_124_top, b12_124),
  (b12_125_top, b12_125),
  (b12_126_top, b12_126),
  (b12_127_top, b12_127)]

/-- The branches 3 of band 12 pass up to the trim. -/
theorem band12Pairs3_ok :
    ∀ q ∈ band12Pairs3, branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ q.1 q.2 = true :=
  List.forall_mem_cons.mpr <| And.intro b12_96_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_97_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_98_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_99_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_100_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_101_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_102_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_103_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_104_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_105_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_106_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_107_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_108_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_109_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_110_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_111_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_112_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_113_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_114_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_115_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_116_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_117_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_118_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_119_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_120_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_121_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_122_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_123_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_124_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_125_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_126_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_127_ok <|
    List.forall_mem_nil _

/-- Top alternatives and branches 4 of band 12. -/
def band12Pairs4 : List (Spec × Branch) := [
  (b12_128_top, b12_128),
  (b12_129_top, b12_129),
  (b12_130_top, b12_130),
  (b12_131_top, b12_131),
  (b12_132_top, b12_132),
  (b12_133_top, b12_133),
  (b12_134_top, b12_134),
  (b12_135_top, b12_135),
  (b12_136_top, b12_136),
  (b12_137_top, b12_137),
  (b12_138_top, b12_138),
  (b12_139_top, b12_139),
  (b12_140_top, b12_140),
  (b12_141_top, b12_141),
  (b12_142_top, b12_142),
  (b12_143_top, b12_143),
  (b12_144_top, b12_144),
  (b12_145_top, b12_145),
  (b12_146_top, b12_146),
  (b12_147_top, b12_147),
  (b12_148_top, b12_148),
  (b12_149_top, b12_149),
  (b12_150_top, b12_150),
  (b12_151_top, b12_151),
  (b12_152_top, b12_152),
  (b12_153_top, b12_153),
  (b12_154_top, b12_154),
  (b12_155_top, b12_155),
  (b12_156_top, b12_156),
  (b12_157_top, b12_157),
  (b12_158_top, b12_158),
  (b12_159_top, b12_159)]

/-- The branches 4 of band 12 pass up to the trim. -/
theorem band12Pairs4_ok :
    ∀ q ∈ band12Pairs4, branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ q.1 q.2 = true :=
  List.forall_mem_cons.mpr <| And.intro b12_128_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_129_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_130_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_131_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_132_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_133_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_134_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_135_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_136_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_137_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_138_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_139_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_140_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_141_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_142_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_143_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_144_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_145_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_146_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_147_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_148_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_149_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_150_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_151_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_152_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_153_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_154_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_155_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_156_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_157_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_158_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_159_ok <|
    List.forall_mem_nil _

/-- Top alternatives and branches 5 of band 12. -/
def band12Pairs5 : List (Spec × Branch) := [
  (b12_160_top, b12_160),
  (b12_161_top, b12_161),
  (b12_162_top, b12_162),
  (b12_163_top, b12_163),
  (b12_164_top, b12_164),
  (b12_165_top, b12_165),
  (b12_166_top, b12_166),
  (b12_167_top, b12_167),
  (b12_168_top, b12_168),
  (b12_169_top, b12_169),
  (b12_170_top, b12_170),
  (b12_171_top, b12_171),
  (b12_172_top, b12_172),
  (b12_173_top, b12_173),
  (b12_174_top, b12_174),
  (b12_175_top, b12_175),
  (b12_176_top, b12_176),
  (b12_177_top, b12_177),
  (b12_178_top, b12_178),
  (b12_179_top, b12_179),
  (b12_180_top, b12_180),
  (b12_181_top, b12_181)]

/-- The branches 5 of band 12 pass up to the trim. -/
theorem band12Pairs5_ok :
    ∀ q ∈ band12Pairs5, branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ q.1 q.2 = true :=
  List.forall_mem_cons.mpr <| And.intro b12_160_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_161_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_162_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_163_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_164_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_165_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_166_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_167_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_168_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_169_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_170_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_171_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_172_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_173_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_174_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_175_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_176_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_177_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_178_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_179_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_180_ok <|
    List.forall_mem_cons.mpr <| And.intro b12_181_ok <|
    List.forall_mem_nil _

/-- The top alternatives and branches of band 12. -/
def band12Pairs : List (Spec × Branch) :=
  band12Pairs0 ++
  (band12Pairs1 ++
  (band12Pairs2 ++
  (band12Pairs3 ++
  (band12Pairs4 ++
  band12Pairs5))))

/-- The listed tops of band 12 are its top alternatives. -/
theorem band12_tops :
    specsSame (topSpecs 360360 12) (band12Pairs.map Prod.fst) = true := by
  decide +kernel

/-- Every top alternative of band 12 has a branch passing up to the trim. -/
theorem band12_branches :
    ∀ tp ∈ topSpecs 360360 12,
      ∃ b, branchOK 360360 12 ⟨23656394484723, 499999999999999⟩ tp b = true :=
  exists_branchOK band12_tops
    (List.forall_mem_append.mpr <| And.intro band12Pairs0_ok <|
    List.forall_mem_append.mpr <| And.intro band12Pairs1_ok <|
    List.forall_mem_append.mpr <| And.intro band12Pairs2_ok <|
    List.forall_mem_append.mpr <| And.intro band12Pairs3_ok <|
    List.forall_mem_append.mpr <| And.intro band12Pairs4_ok <|
    band12Pairs5_ok)

end Erdos361.Certificates.BandsCoupled
