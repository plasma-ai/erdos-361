module

public import Erdos361.Certificates.BandsCoupled.BranchSound
public import Erdos361.Certificates.BandsCoupled.Band10Check0
public import Erdos361.Certificates.BandsCoupled.Band10Check1
public import Erdos361.Certificates.BandsCoupled.Band10Check2
public import Erdos361.Certificates.BandsCoupled.Band10Check3
public import Erdos361.Certificates.BandsCoupled.Band10Check4
public import Erdos361.Certificates.BandsCoupled.Band10Check5
public import Erdos361.Certificates.BandsCoupled.Band10Check6
public import Erdos361.Certificates.BandsCoupled.Band10Check7
public import Erdos361.Certificates.BandsCoupled.Band10Check8

/-! # The coupled certificate of band 10 -/

@[expose] public section

namespace Erdos361.Certificates.BandsCoupled

/-- Branch `b10_0` passes up to the trim. -/
theorem b10_0_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_0_top b10_0 = true :=
  branchOK_of_parts b10_0_tabs_ok
    (anchorsOK_cons_of (anchorsOK_single b10_0_a0_h_ok (n := 64) (by decide +kernel)
      (altsOK_append (lo := 0) (n₁ := 15) (n₂ := 49)
        b10_0_a0_s0_ok <|
      altsOK_append (lo := 15) (n₁ := 13) (n₂ := 36)
        b10_0_a0_s1_ok <|
      altsOK_append (lo := 28) (n₁ := 11) (n₂ := 25)
        b10_0_a0_s2_ok <|
      altsOK_append (lo := 39) (n₁ := 10) (n₂ := 15)
        b10_0_a0_s3_ok <|
      altsOK_append (lo := 49) (n₁ := 8) (n₂ := 7)
        b10_0_a0_s4_ok <|
      altsOK_append (lo := 57) (n₁ := 6) (n₂ := 1)
        b10_0_a0_s5_ok <|
      b10_0_a0_s6_ok))
    (anchorsOK_cons_of (anchorsOK_single b10_0_a1_h_ok (n := 59) (by decide +kernel)
      (altsOK_append (lo := 0) (n₁ := 13) (n₂ := 46)
        b10_0_a1_s0_ok <|
      altsOK_append (lo := 13) (n₁ := 10) (n₂ := 36)
        b10_0_a1_s1_ok <|
      altsOK_append (lo := 23) (n₁ := 11) (n₂ := 25)
        b10_0_a1_s2_ok <|
      altsOK_append (lo := 34) (n₁ := 7) (n₂ := 18)
        b10_0_a1_s3_ok <|
      altsOK_append (lo := 41) (n₁ := 7) (n₂ := 11)
        b10_0_a1_s4_ok <|
      altsOK_append (lo := 48) (n₁ := 8) (n₂ := 3)
        b10_0_a1_s5_ok <|
      b10_0_a1_s6_ok))
    (anchorsOK_cons_of (anchorsOK_single b10_0_a2_h_ok (n := 60) (by decide +kernel)
      (altsOK_append (lo := 0) (n₁ := 13) (n₂ := 47)
        b10_0_a2_s0_ok <|
      altsOK_append (lo := 13) (n₁ := 12) (n₂ := 35)
        b10_0_a2_s1_ok <|
      altsOK_append (lo := 25) (n₁ := 10) (n₂ := 25)
        b10_0_a2_s2_ok <|
      altsOK_append (lo := 35) (n₁ := 9) (n₂ := 16)
        b10_0_a2_s3_ok <|
      altsOK_append (lo := 44) (n₁ := 8) (n₂ := 8)
        b10_0_a2_s4_ok <|
      altsOK_append (lo := 52) (n₁ := 7) (n₂ := 1)
        b10_0_a2_s5_ok <|
      b10_0_a2_s6_ok))
    rfl)))
    b10_0_integral_ok
    b10_0_c0_ok

/-- Branch `b10_1` passes up to the trim. -/
theorem b10_1_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_1_top b10_1 = true :=
  branchOK_of_parts b10_1_tabs_ok
    (anchorsOK_cons_of (anchorsOK_single b10_1_a0_h_ok (n := 64) (by decide +kernel)
      (altsOK_append (lo := 0) (n₁ := 15) (n₂ := 49)
        b10_1_a0_s0_ok <|
      altsOK_append (lo := 15) (n₁ := 13) (n₂ := 36)
        b10_1_a0_s1_ok <|
      altsOK_append (lo := 28) (n₁ := 11) (n₂ := 25)
        b10_1_a0_s2_ok <|
      altsOK_append (lo := 39) (n₁ := 10) (n₂ := 15)
        b10_1_a0_s3_ok <|
      altsOK_append (lo := 49) (n₁ := 8) (n₂ := 7)
        b10_1_a0_s4_ok <|
      altsOK_append (lo := 57) (n₁ := 6) (n₂ := 1)
        b10_1_a0_s5_ok <|
      b10_1_a0_s6_ok))
    (anchorsOK_cons_of (anchorsOK_single b10_1_a1_h_ok (n := 59) (by decide +kernel)
      (altsOK_append (lo := 0) (n₁ := 13) (n₂ := 46)
        b10_1_a1_s0_ok <|
      altsOK_append (lo := 13) (n₁ := 10) (n₂ := 36)
        b10_1_a1_s1_ok <|
      altsOK_append (lo := 23) (n₁ := 11) (n₂ := 25)
        b10_1_a1_s2_ok <|
      altsOK_append (lo := 34) (n₁ := 7) (n₂ := 18)
        b10_1_a1_s3_ok <|
      altsOK_append (lo := 41) (n₁ := 7) (n₂ := 11)
        b10_1_a1_s4_ok <|
      altsOK_append (lo := 48) (n₁ := 8) (n₂ := 3)
        b10_1_a1_s5_ok <|
      b10_1_a1_s6_ok))
    (anchorsOK_cons_of (anchorsOK_single b10_1_a2_h_ok (n := 61) (by decide +kernel)
      (altsOK_append (lo := 0) (n₁ := 16) (n₂ := 45)
        b10_1_a2_s0_ok <|
      altsOK_append (lo := 16) (n₁ := 12) (n₂ := 33)
        b10_1_a2_s1_ok <|
      altsOK_append (lo := 28) (n₁ := 9) (n₂ := 24)
        b10_1_a2_s2_ok <|
      altsOK_append (lo := 37) (n₁ := 12) (n₂ := 12)
        b10_1_a2_s3_ok <|
      altsOK_append (lo := 49) (n₁ := 7) (n₂ := 5)
        b10_1_a2_s4_ok <|
      b10_1_a2_s5_ok))
    rfl)))
    b10_1_integral_ok
    (cellsOK_append (mid := ⟨13, 527⟩) b10_1_c0_ok rfl
      b10_1_c1_ok)

/-- Branch `b10_2` passes up to the trim. -/
theorem b10_2_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_2_top b10_2 = true :=
  branchOK_of_parts b10_2_tabs_ok
    (anchorsOK_cons_of (anchorsOK_single b10_2_a0_h_ok (n := 64) (by decide +kernel)
      (altsOK_append (lo := 0) (n₁ := 5) (n₂ := 59)
        b10_2_a0_s0_ok <|
      altsOK_append (lo := 5) (n₁ := 5) (n₂ := 54)
        b10_2_a0_s1_ok <|
      altsOK_append (lo := 10) (n₁ := 4) (n₂ := 50)
        b10_2_a0_s2_ok <|
      altsOK_append (lo := 14) (n₁ := 5) (n₂ := 45)
        b10_2_a0_s3_ok <|
      altsOK_append (lo := 19) (n₁ := 4) (n₂ := 41)
        b10_2_a0_s4_ok <|
      altsOK_append (lo := 23) (n₁ := 4) (n₂ := 37)
        b10_2_a0_s5_ok <|
      altsOK_append (lo := 27) (n₁ := 4) (n₂ := 33)
        b10_2_a0_s6_ok <|
      altsOK_append (lo := 31) (n₁ := 3) (n₂ := 30)
        b10_2_a0_s7_ok <|
      altsOK_append (lo := 34) (n₁ := 4) (n₂ := 26)
        b10_2_a0_s8_ok <|
      altsOK_append (lo := 38) (n₁ := 2) (n₂ := 24)
        b10_2_a0_s9_ok <|
      altsOK_append (lo := 40) (n₁ := 3) (n₂ := 21)
        b10_2_a0_s10_ok <|
      altsOK_append (lo := 43) (n₁ := 3) (n₂ := 18)
        b10_2_a0_s11_ok <|
      altsOK_append (lo := 46) (n₁ := 3) (n₂ := 15)
        b10_2_a0_s12_ok <|
      altsOK_append (lo := 49) (n₁ := 3) (n₂ := 12)
        b10_2_a0_s13_ok <|
      altsOK_append (lo := 52) (n₁ := 3) (n₂ := 9)
        b10_2_a0_s14_ok <|
      altsOK_append (lo := 55) (n₁ := 3) (n₂ := 6)
        b10_2_a0_s15_ok <|
      altsOK_append (lo := 58) (n₁ := 3) (n₂ := 3)
        b10_2_a0_s16_ok <|
      b10_2_a0_s17_ok))
    rfl)
    b10_2_integral_ok
    b10_2_c0_ok

/-- Branch `b10_3` passes up to the trim. -/
theorem b10_3_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_3_top b10_3 = true :=
  branchOK_of_parts b10_3_tabs_ok
    rfl
    b10_3_integral_ok
    b10_3_c0_ok

/-- Branch `b10_4` passes up to the trim. -/
theorem b10_4_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_4_top b10_4 = true :=
  branchOK_of_parts b10_4_tabs_ok
    rfl
    b10_4_integral_ok
    b10_4_c0_ok

/-- Branch `b10_5` passes up to the trim. -/
theorem b10_5_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_5_top b10_5 = true :=
  branchOK_of_parts b10_5_tabs_ok
    rfl
    b10_5_integral_ok
    b10_5_c0_ok

/-- Branch `b10_6` passes up to the trim. -/
theorem b10_6_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_6_top b10_6 = true :=
  branchOK_of_parts b10_6_tabs_ok
    rfl
    b10_6_integral_ok
    b10_6_c0_ok

/-- Branch `b10_7` passes up to the trim. -/
theorem b10_7_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_7_top b10_7 = true :=
  branchOK_of_parts b10_7_tabs_ok
    rfl
    b10_7_integral_ok
    b10_7_c0_ok

/-- Branch `b10_8` passes up to the trim. -/
theorem b10_8_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_8_top b10_8 = true :=
  branchOK_of_parts b10_8_tabs_ok
    rfl
    b10_8_integral_ok
    b10_8_c0_ok

/-- Branch `b10_9` passes up to the trim. -/
theorem b10_9_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_9_top b10_9 = true :=
  branchOK_of_parts b10_9_tabs_ok
    rfl
    b10_9_integral_ok
    b10_9_c0_ok

/-- Branch `b10_10` passes up to the trim. -/
theorem b10_10_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_10_top b10_10 = true :=
  branchOK_of_parts b10_10_tabs_ok
    rfl
    b10_10_integral_ok
    b10_10_c0_ok

/-- Branch `b10_11` passes up to the trim. -/
theorem b10_11_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_11_top b10_11 = true :=
  branchOK_of_parts b10_11_tabs_ok
    rfl
    b10_11_integral_ok
    b10_11_c0_ok

/-- Branch `b10_12` passes up to the trim. -/
theorem b10_12_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_12_top b10_12 = true :=
  branchOK_of_parts b10_12_tabs_ok
    rfl
    b10_12_integral_ok
    b10_12_c0_ok

/-- Branch `b10_13` passes up to the trim. -/
theorem b10_13_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_13_top b10_13 = true :=
  branchOK_of_parts b10_13_tabs_ok
    rfl
    b10_13_integral_ok
    b10_13_c0_ok

/-- Branch `b10_14` passes up to the trim. -/
theorem b10_14_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_14_top b10_14 = true :=
  branchOK_of_parts b10_14_tabs_ok
    rfl
    b10_14_integral_ok
    b10_14_c0_ok

/-- Branch `b10_15` passes up to the trim. -/
theorem b10_15_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_15_top b10_15 = true :=
  branchOK_of_parts b10_15_tabs_ok
    rfl
    b10_15_integral_ok
    b10_15_c0_ok

/-- Branch `b10_16` passes up to the trim. -/
theorem b10_16_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_16_top b10_16 = true :=
  branchOK_of_parts b10_16_tabs_ok
    rfl
    b10_16_integral_ok
    b10_16_c0_ok

/-- Branch `b10_17` passes up to the trim. -/
theorem b10_17_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_17_top b10_17 = true :=
  branchOK_of_parts b10_17_tabs_ok
    rfl
    b10_17_integral_ok
    b10_17_c0_ok

/-- Branch `b10_18` passes up to the trim. -/
theorem b10_18_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_18_top b10_18 = true :=
  branchOK_of_parts b10_18_tabs_ok
    rfl
    b10_18_integral_ok
    b10_18_c0_ok

/-- Branch `b10_19` passes up to the trim. -/
theorem b10_19_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_19_top b10_19 = true :=
  branchOK_of_parts b10_19_tabs_ok
    rfl
    b10_19_integral_ok
    b10_19_c0_ok

/-- Branch `b10_20` passes up to the trim. -/
theorem b10_20_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_20_top b10_20 = true :=
  branchOK_of_parts b10_20_tabs_ok
    rfl
    b10_20_integral_ok
    b10_20_c0_ok

/-- Branch `b10_21` passes up to the trim. -/
theorem b10_21_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_21_top b10_21 = true :=
  branchOK_of_parts b10_21_tabs_ok
    rfl
    b10_21_integral_ok
    b10_21_c0_ok

/-- Branch `b10_22` passes up to the trim. -/
theorem b10_22_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_22_top b10_22 = true :=
  branchOK_of_parts b10_22_tabs_ok
    rfl
    b10_22_integral_ok
    b10_22_c0_ok

/-- Branch `b10_23` passes up to the trim. -/
theorem b10_23_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_23_top b10_23 = true :=
  branchOK_of_parts b10_23_tabs_ok
    rfl
    b10_23_integral_ok
    b10_23_c0_ok

/-- Branch `b10_24` passes up to the trim. -/
theorem b10_24_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_24_top b10_24 = true :=
  branchOK_of_parts b10_24_tabs_ok
    rfl
    b10_24_integral_ok
    b10_24_c0_ok

/-- Branch `b10_25` passes up to the trim. -/
theorem b10_25_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_25_top b10_25 = true :=
  branchOK_of_parts b10_25_tabs_ok
    rfl
    b10_25_integral_ok
    b10_25_c0_ok

/-- Branch `b10_26` passes up to the trim. -/
theorem b10_26_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_26_top b10_26 = true :=
  branchOK_of_parts b10_26_tabs_ok
    rfl
    b10_26_integral_ok
    b10_26_c0_ok

/-- Branch `b10_27` passes up to the trim. -/
theorem b10_27_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_27_top b10_27 = true :=
  branchOK_of_parts b10_27_tabs_ok
    rfl
    b10_27_integral_ok
    b10_27_c0_ok

/-- Branch `b10_28` passes up to the trim. -/
theorem b10_28_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_28_top b10_28 = true :=
  branchOK_of_parts b10_28_tabs_ok
    rfl
    b10_28_integral_ok
    b10_28_c0_ok

/-- Branch `b10_29` passes up to the trim. -/
theorem b10_29_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_29_top b10_29 = true :=
  branchOK_of_parts b10_29_tabs_ok
    rfl
    b10_29_integral_ok
    b10_29_c0_ok

/-- Branch `b10_30` passes up to the trim. -/
theorem b10_30_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_30_top b10_30 = true :=
  branchOK_of_parts b10_30_tabs_ok
    rfl
    b10_30_integral_ok
    b10_30_c0_ok

/-- Branch `b10_31` passes up to the trim. -/
theorem b10_31_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_31_top b10_31 = true :=
  branchOK_of_parts b10_31_tabs_ok
    rfl
    b10_31_integral_ok
    b10_31_c0_ok

/-- Branch `b10_32` passes up to the trim. -/
theorem b10_32_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_32_top b10_32 = true :=
  branchOK_of_parts b10_32_tabs_ok
    rfl
    b10_32_integral_ok
    b10_32_c0_ok

/-- Branch `b10_33` passes up to the trim. -/
theorem b10_33_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_33_top b10_33 = true :=
  branchOK_of_parts b10_33_tabs_ok
    rfl
    b10_33_integral_ok
    b10_33_c0_ok

/-- Branch `b10_34` passes up to the trim. -/
theorem b10_34_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_34_top b10_34 = true :=
  branchOK_of_parts b10_34_tabs_ok
    rfl
    b10_34_integral_ok
    b10_34_c0_ok

/-- Branch `b10_35` passes up to the trim. -/
theorem b10_35_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_35_top b10_35 = true :=
  branchOK_of_parts b10_35_tabs_ok
    rfl
    b10_35_integral_ok
    b10_35_c0_ok

/-- Branch `b10_36` passes up to the trim. -/
theorem b10_36_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_36_top b10_36 = true :=
  branchOK_of_parts b10_36_tabs_ok
    rfl
    b10_36_integral_ok
    b10_36_c0_ok

/-- Branch `b10_37` passes up to the trim. -/
theorem b10_37_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_37_top b10_37 = true :=
  branchOK_of_parts b10_37_tabs_ok
    rfl
    b10_37_integral_ok
    b10_37_c0_ok

/-- Branch `b10_38` passes up to the trim. -/
theorem b10_38_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_38_top b10_38 = true :=
  branchOK_of_parts b10_38_tabs_ok
    rfl
    b10_38_integral_ok
    b10_38_c0_ok

/-- Branch `b10_39` passes up to the trim. -/
theorem b10_39_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_39_top b10_39 = true :=
  branchOK_of_parts b10_39_tabs_ok
    rfl
    b10_39_integral_ok
    b10_39_c0_ok

/-- Branch `b10_40` passes up to the trim. -/
theorem b10_40_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_40_top b10_40 = true :=
  branchOK_of_parts b10_40_tabs_ok
    rfl
    b10_40_integral_ok
    b10_40_c0_ok

/-- Branch `b10_41` passes up to the trim. -/
theorem b10_41_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_41_top b10_41 = true :=
  branchOK_of_parts b10_41_tabs_ok
    rfl
    b10_41_integral_ok
    b10_41_c0_ok

/-- Branch `b10_42` passes up to the trim. -/
theorem b10_42_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_42_top b10_42 = true :=
  branchOK_of_parts b10_42_tabs_ok
    rfl
    b10_42_integral_ok
    b10_42_c0_ok

/-- Branch `b10_43` passes up to the trim. -/
theorem b10_43_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_43_top b10_43 = true :=
  branchOK_of_parts b10_43_tabs_ok
    rfl
    b10_43_integral_ok
    b10_43_c0_ok

/-- Branch `b10_44` passes up to the trim. -/
theorem b10_44_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_44_top b10_44 = true :=
  branchOK_of_parts b10_44_tabs_ok
    rfl
    b10_44_integral_ok
    b10_44_c0_ok

/-- Branch `b10_45` passes up to the trim. -/
theorem b10_45_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_45_top b10_45 = true :=
  branchOK_of_parts b10_45_tabs_ok
    rfl
    b10_45_integral_ok
    b10_45_c0_ok

/-- Branch `b10_46` passes up to the trim. -/
theorem b10_46_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_46_top b10_46 = true :=
  branchOK_of_parts b10_46_tabs_ok
    rfl
    b10_46_integral_ok
    b10_46_c0_ok

/-- Branch `b10_47` passes up to the trim. -/
theorem b10_47_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_47_top b10_47 = true :=
  branchOK_of_parts b10_47_tabs_ok
    rfl
    b10_47_integral_ok
    b10_47_c0_ok

/-- Branch `b10_48` passes up to the trim. -/
theorem b10_48_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_48_top b10_48 = true :=
  branchOK_of_parts b10_48_tabs_ok
    rfl
    b10_48_integral_ok
    b10_48_c0_ok

/-- Branch `b10_49` passes up to the trim. -/
theorem b10_49_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_49_top b10_49 = true :=
  branchOK_of_parts b10_49_tabs_ok
    rfl
    b10_49_integral_ok
    b10_49_c0_ok

/-- Branch `b10_50` passes up to the trim. -/
theorem b10_50_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_50_top b10_50 = true :=
  branchOK_of_parts b10_50_tabs_ok
    rfl
    b10_50_integral_ok
    b10_50_c0_ok

/-- Branch `b10_51` passes up to the trim. -/
theorem b10_51_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_51_top b10_51 = true :=
  branchOK_of_parts b10_51_tabs_ok
    rfl
    b10_51_integral_ok
    b10_51_c0_ok

/-- Branch `b10_52` passes up to the trim. -/
theorem b10_52_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_52_top b10_52 = true :=
  branchOK_of_parts b10_52_tabs_ok
    rfl
    b10_52_integral_ok
    b10_52_c0_ok

/-- Branch `b10_53` passes up to the trim. -/
theorem b10_53_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_53_top b10_53 = true :=
  branchOK_of_parts b10_53_tabs_ok
    rfl
    b10_53_integral_ok
    b10_53_c0_ok

/-- Branch `b10_54` passes up to the trim. -/
theorem b10_54_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_54_top b10_54 = true :=
  branchOK_of_parts b10_54_tabs_ok
    rfl
    b10_54_integral_ok
    b10_54_c0_ok

/-- Branch `b10_55` passes up to the trim. -/
theorem b10_55_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_55_top b10_55 = true :=
  branchOK_of_parts b10_55_tabs_ok
    rfl
    b10_55_integral_ok
    b10_55_c0_ok

/-- Branch `b10_56` passes up to the trim. -/
theorem b10_56_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_56_top b10_56 = true :=
  branchOK_of_parts b10_56_tabs_ok
    rfl
    b10_56_integral_ok
    b10_56_c0_ok

/-- Branch `b10_57` passes up to the trim. -/
theorem b10_57_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_57_top b10_57 = true :=
  branchOK_of_parts b10_57_tabs_ok
    rfl
    b10_57_integral_ok
    b10_57_c0_ok

/-- Branch `b10_58` passes up to the trim. -/
theorem b10_58_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_58_top b10_58 = true :=
  branchOK_of_parts b10_58_tabs_ok
    rfl
    b10_58_integral_ok
    b10_58_c0_ok

/-- Branch `b10_59` passes up to the trim. -/
theorem b10_59_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_59_top b10_59 = true :=
  branchOK_of_parts b10_59_tabs_ok
    rfl
    b10_59_integral_ok
    b10_59_c0_ok

/-- Branch `b10_60` passes up to the trim. -/
theorem b10_60_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_60_top b10_60 = true :=
  branchOK_of_parts b10_60_tabs_ok
    rfl
    b10_60_integral_ok
    b10_60_c0_ok

/-- Branch `b10_61` passes up to the trim. -/
theorem b10_61_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_61_top b10_61 = true :=
  branchOK_of_parts b10_61_tabs_ok
    rfl
    b10_61_integral_ok
    b10_61_c0_ok

/-- Branch `b10_62` passes up to the trim. -/
theorem b10_62_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_62_top b10_62 = true :=
  branchOK_of_parts b10_62_tabs_ok
    rfl
    b10_62_integral_ok
    b10_62_c0_ok

/-- Branch `b10_63` passes up to the trim. -/
theorem b10_63_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_63_top b10_63 = true :=
  branchOK_of_parts b10_63_tabs_ok
    rfl
    b10_63_integral_ok
    b10_63_c0_ok

/-- Branch `b10_64` passes up to the trim. -/
theorem b10_64_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_64_top b10_64 = true :=
  branchOK_of_parts b10_64_tabs_ok
    rfl
    b10_64_integral_ok
    b10_64_c0_ok

/-- Branch `b10_65` passes up to the trim. -/
theorem b10_65_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_65_top b10_65 = true :=
  branchOK_of_parts b10_65_tabs_ok
    rfl
    b10_65_integral_ok
    b10_65_c0_ok

/-- Branch `b10_66` passes up to the trim. -/
theorem b10_66_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_66_top b10_66 = true :=
  branchOK_of_parts b10_66_tabs_ok
    rfl
    b10_66_integral_ok
    b10_66_c0_ok

/-- Branch `b10_67` passes up to the trim. -/
theorem b10_67_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_67_top b10_67 = true :=
  branchOK_of_parts b10_67_tabs_ok
    rfl
    b10_67_integral_ok
    b10_67_c0_ok

/-- Branch `b10_68` passes up to the trim. -/
theorem b10_68_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_68_top b10_68 = true :=
  branchOK_of_parts b10_68_tabs_ok
    rfl
    b10_68_integral_ok
    b10_68_c0_ok

/-- Branch `b10_69` passes up to the trim. -/
theorem b10_69_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_69_top b10_69 = true :=
  branchOK_of_parts b10_69_tabs_ok
    rfl
    b10_69_integral_ok
    b10_69_c0_ok

/-- Branch `b10_70` passes up to the trim. -/
theorem b10_70_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_70_top b10_70 = true :=
  branchOK_of_parts b10_70_tabs_ok
    rfl
    b10_70_integral_ok
    b10_70_c0_ok

/-- Branch `b10_71` passes up to the trim. -/
theorem b10_71_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_71_top b10_71 = true :=
  branchOK_of_parts b10_71_tabs_ok
    rfl
    b10_71_integral_ok
    b10_71_c0_ok

/-- Branch `b10_72` passes up to the trim. -/
theorem b10_72_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_72_top b10_72 = true :=
  branchOK_of_parts b10_72_tabs_ok
    rfl
    b10_72_integral_ok
    b10_72_c0_ok

/-- Branch `b10_73` passes up to the trim. -/
theorem b10_73_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_73_top b10_73 = true :=
  branchOK_of_parts b10_73_tabs_ok
    rfl
    b10_73_integral_ok
    b10_73_c0_ok

/-- Branch `b10_74` passes up to the trim. -/
theorem b10_74_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_74_top b10_74 = true :=
  branchOK_of_parts b10_74_tabs_ok
    rfl
    b10_74_integral_ok
    b10_74_c0_ok

/-- Branch `b10_75` passes up to the trim. -/
theorem b10_75_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_75_top b10_75 = true :=
  branchOK_of_parts b10_75_tabs_ok
    rfl
    b10_75_integral_ok
    b10_75_c0_ok

/-- Branch `b10_76` passes up to the trim. -/
theorem b10_76_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_76_top b10_76 = true :=
  branchOK_of_parts b10_76_tabs_ok
    rfl
    b10_76_integral_ok
    b10_76_c0_ok

/-- Branch `b10_77` passes up to the trim. -/
theorem b10_77_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_77_top b10_77 = true :=
  branchOK_of_parts b10_77_tabs_ok
    rfl
    b10_77_integral_ok
    b10_77_c0_ok

/-- Branch `b10_78` passes up to the trim. -/
theorem b10_78_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_78_top b10_78 = true :=
  branchOK_of_parts b10_78_tabs_ok
    rfl
    b10_78_integral_ok
    b10_78_c0_ok

/-- Branch `b10_79` passes up to the trim. -/
theorem b10_79_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_79_top b10_79 = true :=
  branchOK_of_parts b10_79_tabs_ok
    rfl
    b10_79_integral_ok
    b10_79_c0_ok

/-- Branch `b10_80` passes up to the trim. -/
theorem b10_80_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_80_top b10_80 = true :=
  branchOK_of_parts b10_80_tabs_ok
    rfl
    b10_80_integral_ok
    b10_80_c0_ok

/-- Branch `b10_81` passes up to the trim. -/
theorem b10_81_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_81_top b10_81 = true :=
  branchOK_of_parts b10_81_tabs_ok
    rfl
    b10_81_integral_ok
    b10_81_c0_ok

/-- Branch `b10_82` passes up to the trim. -/
theorem b10_82_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_82_top b10_82 = true :=
  branchOK_of_parts b10_82_tabs_ok
    rfl
    b10_82_integral_ok
    b10_82_c0_ok

/-- Branch `b10_83` passes up to the trim. -/
theorem b10_83_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_83_top b10_83 = true :=
  branchOK_of_parts b10_83_tabs_ok
    rfl
    b10_83_integral_ok
    b10_83_c0_ok

/-- Branch `b10_84` passes up to the trim. -/
theorem b10_84_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_84_top b10_84 = true :=
  branchOK_of_parts b10_84_tabs_ok
    rfl
    b10_84_integral_ok
    b10_84_c0_ok

/-- Branch `b10_85` passes up to the trim. -/
theorem b10_85_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_85_top b10_85 = true :=
  branchOK_of_parts b10_85_tabs_ok
    rfl
    b10_85_integral_ok
    b10_85_c0_ok

/-- Branch `b10_86` passes up to the trim. -/
theorem b10_86_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_86_top b10_86 = true :=
  branchOK_of_parts b10_86_tabs_ok
    rfl
    b10_86_integral_ok
    b10_86_c0_ok

/-- Branch `b10_87` passes up to the trim. -/
theorem b10_87_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_87_top b10_87 = true :=
  branchOK_of_parts b10_87_tabs_ok
    rfl
    b10_87_integral_ok
    b10_87_c0_ok

/-- Branch `b10_88` passes up to the trim. -/
theorem b10_88_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_88_top b10_88 = true :=
  branchOK_of_parts b10_88_tabs_ok
    rfl
    b10_88_integral_ok
    b10_88_c0_ok

/-- Branch `b10_89` passes up to the trim. -/
theorem b10_89_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_89_top b10_89 = true :=
  branchOK_of_parts b10_89_tabs_ok
    rfl
    b10_89_integral_ok
    b10_89_c0_ok

/-- Branch `b10_90` passes up to the trim. -/
theorem b10_90_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_90_top b10_90 = true :=
  branchOK_of_parts b10_90_tabs_ok
    rfl
    b10_90_integral_ok
    b10_90_c0_ok

/-- Branch `b10_91` passes up to the trim. -/
theorem b10_91_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_91_top b10_91 = true :=
  branchOK_of_parts b10_91_tabs_ok
    rfl
    b10_91_integral_ok
    b10_91_c0_ok

/-- Branch `b10_92` passes up to the trim. -/
theorem b10_92_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_92_top b10_92 = true :=
  branchOK_of_parts b10_92_tabs_ok
    rfl
    b10_92_integral_ok
    b10_92_c0_ok

/-- Branch `b10_93` passes up to the trim. -/
theorem b10_93_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_93_top b10_93 = true :=
  branchOK_of_parts b10_93_tabs_ok
    rfl
    b10_93_integral_ok
    b10_93_c0_ok

/-- Branch `b10_94` passes up to the trim. -/
theorem b10_94_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_94_top b10_94 = true :=
  branchOK_of_parts b10_94_tabs_ok
    rfl
    b10_94_integral_ok
    b10_94_c0_ok

/-- Branch `b10_95` passes up to the trim. -/
theorem b10_95_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_95_top b10_95 = true :=
  branchOK_of_parts b10_95_tabs_ok
    rfl
    b10_95_integral_ok
    b10_95_c0_ok

/-- Branch `b10_96` passes up to the trim. -/
theorem b10_96_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_96_top b10_96 = true :=
  branchOK_of_parts b10_96_tabs_ok
    rfl
    b10_96_integral_ok
    b10_96_c0_ok

/-- Branch `b10_97` passes up to the trim. -/
theorem b10_97_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_97_top b10_97 = true :=
  branchOK_of_parts b10_97_tabs_ok
    rfl
    b10_97_integral_ok
    b10_97_c0_ok

/-- Branch `b10_98` passes up to the trim. -/
theorem b10_98_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_98_top b10_98 = true :=
  branchOK_of_parts b10_98_tabs_ok
    rfl
    b10_98_integral_ok
    b10_98_c0_ok

/-- Branch `b10_99` passes up to the trim. -/
theorem b10_99_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_99_top b10_99 = true :=
  branchOK_of_parts b10_99_tabs_ok
    rfl
    b10_99_integral_ok
    b10_99_c0_ok

/-- Branch `b10_100` passes up to the trim. -/
theorem b10_100_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_100_top b10_100 = true :=
  branchOK_of_parts b10_100_tabs_ok
    rfl
    b10_100_integral_ok
    b10_100_c0_ok

/-- Branch `b10_101` passes up to the trim. -/
theorem b10_101_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_101_top b10_101 = true :=
  branchOK_of_parts b10_101_tabs_ok
    rfl
    b10_101_integral_ok
    b10_101_c0_ok

/-- Branch `b10_102` passes up to the trim. -/
theorem b10_102_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_102_top b10_102 = true :=
  branchOK_of_parts b10_102_tabs_ok
    rfl
    b10_102_integral_ok
    b10_102_c0_ok

/-- Branch `b10_103` passes up to the trim. -/
theorem b10_103_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_103_top b10_103 = true :=
  branchOK_of_parts b10_103_tabs_ok
    rfl
    b10_103_integral_ok
    b10_103_c0_ok

/-- Branch `b10_104` passes up to the trim. -/
theorem b10_104_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_104_top b10_104 = true :=
  branchOK_of_parts b10_104_tabs_ok
    rfl
    b10_104_integral_ok
    b10_104_c0_ok

/-- Branch `b10_105` passes up to the trim. -/
theorem b10_105_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_105_top b10_105 = true :=
  branchOK_of_parts b10_105_tabs_ok
    rfl
    b10_105_integral_ok
    b10_105_c0_ok

/-- Branch `b10_106` passes up to the trim. -/
theorem b10_106_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_106_top b10_106 = true :=
  branchOK_of_parts b10_106_tabs_ok
    rfl
    b10_106_integral_ok
    b10_106_c0_ok

/-- Branch `b10_107` passes up to the trim. -/
theorem b10_107_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_107_top b10_107 = true :=
  branchOK_of_parts b10_107_tabs_ok
    rfl
    b10_107_integral_ok
    b10_107_c0_ok

/-- Branch `b10_108` passes up to the trim. -/
theorem b10_108_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_108_top b10_108 = true :=
  branchOK_of_parts b10_108_tabs_ok
    rfl
    b10_108_integral_ok
    b10_108_c0_ok

/-- Branch `b10_109` passes up to the trim. -/
theorem b10_109_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_109_top b10_109 = true :=
  branchOK_of_parts b10_109_tabs_ok
    rfl
    b10_109_integral_ok
    b10_109_c0_ok

/-- Branch `b10_110` passes up to the trim. -/
theorem b10_110_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_110_top b10_110 = true :=
  branchOK_of_parts b10_110_tabs_ok
    rfl
    b10_110_integral_ok
    b10_110_c0_ok

/-- Branch `b10_111` passes up to the trim. -/
theorem b10_111_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_111_top b10_111 = true :=
  branchOK_of_parts b10_111_tabs_ok
    rfl
    b10_111_integral_ok
    b10_111_c0_ok

/-- Branch `b10_112` passes up to the trim. -/
theorem b10_112_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_112_top b10_112 = true :=
  branchOK_of_parts b10_112_tabs_ok
    rfl
    b10_112_integral_ok
    b10_112_c0_ok

/-- Branch `b10_113` passes up to the trim. -/
theorem b10_113_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_113_top b10_113 = true :=
  branchOK_of_parts b10_113_tabs_ok
    rfl
    b10_113_integral_ok
    b10_113_c0_ok

/-- Branch `b10_114` passes up to the trim. -/
theorem b10_114_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_114_top b10_114 = true :=
  branchOK_of_parts b10_114_tabs_ok
    rfl
    b10_114_integral_ok
    b10_114_c0_ok

/-- Branch `b10_115` passes up to the trim. -/
theorem b10_115_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_115_top b10_115 = true :=
  branchOK_of_parts b10_115_tabs_ok
    rfl
    b10_115_integral_ok
    b10_115_c0_ok

/-- Branch `b10_116` passes up to the trim. -/
theorem b10_116_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_116_top b10_116 = true :=
  branchOK_of_parts b10_116_tabs_ok
    rfl
    b10_116_integral_ok
    b10_116_c0_ok

/-- Branch `b10_117` passes up to the trim. -/
theorem b10_117_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_117_top b10_117 = true :=
  branchOK_of_parts b10_117_tabs_ok
    rfl
    b10_117_integral_ok
    b10_117_c0_ok

/-- Branch `b10_118` passes up to the trim. -/
theorem b10_118_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_118_top b10_118 = true :=
  branchOK_of_parts b10_118_tabs_ok
    rfl
    b10_118_integral_ok
    b10_118_c0_ok

/-- Branch `b10_119` passes up to the trim. -/
theorem b10_119_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_119_top b10_119 = true :=
  branchOK_of_parts b10_119_tabs_ok
    rfl
    b10_119_integral_ok
    b10_119_c0_ok

/-- Branch `b10_120` passes up to the trim. -/
theorem b10_120_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_120_top b10_120 = true :=
  branchOK_of_parts b10_120_tabs_ok
    rfl
    b10_120_integral_ok
    b10_120_c0_ok

/-- Branch `b10_121` passes up to the trim. -/
theorem b10_121_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_121_top b10_121 = true :=
  branchOK_of_parts b10_121_tabs_ok
    rfl
    b10_121_integral_ok
    b10_121_c0_ok

/-- Branch `b10_122` passes up to the trim. -/
theorem b10_122_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_122_top b10_122 = true :=
  branchOK_of_parts b10_122_tabs_ok
    rfl
    b10_122_integral_ok
    b10_122_c0_ok

/-- Branch `b10_123` passes up to the trim. -/
theorem b10_123_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_123_top b10_123 = true :=
  branchOK_of_parts b10_123_tabs_ok
    rfl
    b10_123_integral_ok
    b10_123_c0_ok

/-- Branch `b10_124` passes up to the trim. -/
theorem b10_124_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_124_top b10_124 = true :=
  branchOK_of_parts b10_124_tabs_ok
    rfl
    b10_124_integral_ok
    b10_124_c0_ok

/-- Branch `b10_125` passes up to the trim. -/
theorem b10_125_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_125_top b10_125 = true :=
  branchOK_of_parts b10_125_tabs_ok
    rfl
    b10_125_integral_ok
    b10_125_c0_ok

/-- Branch `b10_126` passes up to the trim. -/
theorem b10_126_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_126_top b10_126 = true :=
  branchOK_of_parts b10_126_tabs_ok
    rfl
    b10_126_integral_ok
    b10_126_c0_ok

/-- Branch `b10_127` passes up to the trim. -/
theorem b10_127_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_127_top b10_127 = true :=
  branchOK_of_parts b10_127_tabs_ok
    rfl
    b10_127_integral_ok
    b10_127_c0_ok

/-- Branch `b10_128` passes up to the trim. -/
theorem b10_128_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_128_top b10_128 = true :=
  branchOK_of_parts b10_128_tabs_ok
    rfl
    b10_128_integral_ok
    b10_128_c0_ok

/-- Branch `b10_129` passes up to the trim. -/
theorem b10_129_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_129_top b10_129 = true :=
  branchOK_of_parts b10_129_tabs_ok
    rfl
    b10_129_integral_ok
    b10_129_c0_ok

/-- Branch `b10_130` passes up to the trim. -/
theorem b10_130_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_130_top b10_130 = true :=
  branchOK_of_parts b10_130_tabs_ok
    rfl
    b10_130_integral_ok
    b10_130_c0_ok

/-- Branch `b10_131` passes up to the trim. -/
theorem b10_131_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_131_top b10_131 = true :=
  branchOK_of_parts b10_131_tabs_ok
    rfl
    b10_131_integral_ok
    b10_131_c0_ok

/-- Branch `b10_132` passes up to the trim. -/
theorem b10_132_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_132_top b10_132 = true :=
  branchOK_of_parts b10_132_tabs_ok
    rfl
    b10_132_integral_ok
    b10_132_c0_ok

/-- Branch `b10_133` passes up to the trim. -/
theorem b10_133_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_133_top b10_133 = true :=
  branchOK_of_parts b10_133_tabs_ok
    rfl
    b10_133_integral_ok
    b10_133_c0_ok

/-- Branch `b10_134` passes up to the trim. -/
theorem b10_134_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_134_top b10_134 = true :=
  branchOK_of_parts b10_134_tabs_ok
    rfl
    b10_134_integral_ok
    b10_134_c0_ok

/-- Branch `b10_135` passes up to the trim. -/
theorem b10_135_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_135_top b10_135 = true :=
  branchOK_of_parts b10_135_tabs_ok
    rfl
    b10_135_integral_ok
    b10_135_c0_ok

/-- Branch `b10_136` passes up to the trim. -/
theorem b10_136_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_136_top b10_136 = true :=
  branchOK_of_parts b10_136_tabs_ok
    rfl
    b10_136_integral_ok
    b10_136_c0_ok

/-- Branch `b10_137` passes up to the trim. -/
theorem b10_137_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_137_top b10_137 = true :=
  branchOK_of_parts b10_137_tabs_ok
    rfl
    b10_137_integral_ok
    b10_137_c0_ok

/-- Branch `b10_138` passes up to the trim. -/
theorem b10_138_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_138_top b10_138 = true :=
  branchOK_of_parts b10_138_tabs_ok
    rfl
    b10_138_integral_ok
    b10_138_c0_ok

/-- Branch `b10_139` passes up to the trim. -/
theorem b10_139_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_139_top b10_139 = true :=
  branchOK_of_parts b10_139_tabs_ok
    rfl
    b10_139_integral_ok
    b10_139_c0_ok

/-- Branch `b10_140` passes up to the trim. -/
theorem b10_140_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_140_top b10_140 = true :=
  branchOK_of_parts b10_140_tabs_ok
    rfl
    b10_140_integral_ok
    b10_140_c0_ok

/-- Branch `b10_141` passes up to the trim. -/
theorem b10_141_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_141_top b10_141 = true :=
  branchOK_of_parts b10_141_tabs_ok
    rfl
    b10_141_integral_ok
    b10_141_c0_ok

/-- Branch `b10_142` passes up to the trim. -/
theorem b10_142_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_142_top b10_142 = true :=
  branchOK_of_parts b10_142_tabs_ok
    rfl
    b10_142_integral_ok
    b10_142_c0_ok

/-- Branch `b10_143` passes up to the trim. -/
theorem b10_143_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_143_top b10_143 = true :=
  branchOK_of_parts b10_143_tabs_ok
    rfl
    b10_143_integral_ok
    b10_143_c0_ok

/-- Branch `b10_144` passes up to the trim. -/
theorem b10_144_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_144_top b10_144 = true :=
  branchOK_of_parts b10_144_tabs_ok
    rfl
    b10_144_integral_ok
    b10_144_c0_ok

/-- Branch `b10_145` passes up to the trim. -/
theorem b10_145_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_145_top b10_145 = true :=
  branchOK_of_parts b10_145_tabs_ok
    rfl
    b10_145_integral_ok
    b10_145_c0_ok

/-- Branch `b10_146` passes up to the trim. -/
theorem b10_146_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_146_top b10_146 = true :=
  branchOK_of_parts b10_146_tabs_ok
    rfl
    b10_146_integral_ok
    b10_146_c0_ok

/-- Branch `b10_147` passes up to the trim. -/
theorem b10_147_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_147_top b10_147 = true :=
  branchOK_of_parts b10_147_tabs_ok
    rfl
    b10_147_integral_ok
    b10_147_c0_ok

/-- Branch `b10_148` passes up to the trim. -/
theorem b10_148_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_148_top b10_148 = true :=
  branchOK_of_parts b10_148_tabs_ok
    rfl
    b10_148_integral_ok
    b10_148_c0_ok

/-- Branch `b10_149` passes up to the trim. -/
theorem b10_149_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_149_top b10_149 = true :=
  branchOK_of_parts b10_149_tabs_ok
    rfl
    b10_149_integral_ok
    b10_149_c0_ok

/-- Branch `b10_150` passes up to the trim. -/
theorem b10_150_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_150_top b10_150 = true :=
  branchOK_of_parts b10_150_tabs_ok
    rfl
    b10_150_integral_ok
    b10_150_c0_ok

/-- Branch `b10_151` passes up to the trim. -/
theorem b10_151_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_151_top b10_151 = true :=
  branchOK_of_parts b10_151_tabs_ok
    rfl
    b10_151_integral_ok
    b10_151_c0_ok

/-- Branch `b10_152` passes up to the trim. -/
theorem b10_152_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_152_top b10_152 = true :=
  branchOK_of_parts b10_152_tabs_ok
    rfl
    b10_152_integral_ok
    b10_152_c0_ok

/-- Branch `b10_153` passes up to the trim. -/
theorem b10_153_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_153_top b10_153 = true :=
  branchOK_of_parts b10_153_tabs_ok
    rfl
    b10_153_integral_ok
    b10_153_c0_ok

/-- Branch `b10_154` passes up to the trim. -/
theorem b10_154_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_154_top b10_154 = true :=
  branchOK_of_parts b10_154_tabs_ok
    rfl
    b10_154_integral_ok
    b10_154_c0_ok

/-- Branch `b10_155` passes up to the trim. -/
theorem b10_155_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_155_top b10_155 = true :=
  branchOK_of_parts b10_155_tabs_ok
    rfl
    b10_155_integral_ok
    b10_155_c0_ok

/-- Branch `b10_156` passes up to the trim. -/
theorem b10_156_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_156_top b10_156 = true :=
  branchOK_of_parts b10_156_tabs_ok
    rfl
    b10_156_integral_ok
    b10_156_c0_ok

/-- Branch `b10_157` passes up to the trim. -/
theorem b10_157_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_157_top b10_157 = true :=
  branchOK_of_parts b10_157_tabs_ok
    rfl
    b10_157_integral_ok
    b10_157_c0_ok

/-- Branch `b10_158` passes up to the trim. -/
theorem b10_158_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_158_top b10_158 = true :=
  branchOK_of_parts b10_158_tabs_ok
    rfl
    b10_158_integral_ok
    b10_158_c0_ok

/-- Branch `b10_159` passes up to the trim. -/
theorem b10_159_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_159_top b10_159 = true :=
  branchOK_of_parts b10_159_tabs_ok
    rfl
    b10_159_integral_ok
    b10_159_c0_ok

/-- Branch `b10_160` passes up to the trim. -/
theorem b10_160_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_160_top b10_160 = true :=
  branchOK_of_parts b10_160_tabs_ok
    rfl
    b10_160_integral_ok
    b10_160_c0_ok

/-- Branch `b10_161` passes up to the trim. -/
theorem b10_161_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_161_top b10_161 = true :=
  branchOK_of_parts b10_161_tabs_ok
    rfl
    b10_161_integral_ok
    b10_161_c0_ok

/-- Branch `b10_162` passes up to the trim. -/
theorem b10_162_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_162_top b10_162 = true :=
  branchOK_of_parts b10_162_tabs_ok
    rfl
    b10_162_integral_ok
    b10_162_c0_ok

/-- Branch `b10_163` passes up to the trim. -/
theorem b10_163_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_163_top b10_163 = true :=
  branchOK_of_parts b10_163_tabs_ok
    rfl
    b10_163_integral_ok
    b10_163_c0_ok

/-- Branch `b10_164` passes up to the trim. -/
theorem b10_164_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_164_top b10_164 = true :=
  branchOK_of_parts b10_164_tabs_ok
    rfl
    b10_164_integral_ok
    b10_164_c0_ok

/-- Branch `b10_165` passes up to the trim. -/
theorem b10_165_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_165_top b10_165 = true :=
  branchOK_of_parts b10_165_tabs_ok
    rfl
    b10_165_integral_ok
    b10_165_c0_ok

/-- Branch `b10_166` passes up to the trim. -/
theorem b10_166_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_166_top b10_166 = true :=
  branchOK_of_parts b10_166_tabs_ok
    rfl
    b10_166_integral_ok
    b10_166_c0_ok

/-- Branch `b10_167` passes up to the trim. -/
theorem b10_167_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_167_top b10_167 = true :=
  branchOK_of_parts b10_167_tabs_ok
    rfl
    b10_167_integral_ok
    b10_167_c0_ok

/-- Branch `b10_168` passes up to the trim. -/
theorem b10_168_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_168_top b10_168 = true :=
  branchOK_of_parts b10_168_tabs_ok
    rfl
    b10_168_integral_ok
    b10_168_c0_ok

/-- Branch `b10_169` passes up to the trim. -/
theorem b10_169_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_169_top b10_169 = true :=
  branchOK_of_parts b10_169_tabs_ok
    rfl
    b10_169_integral_ok
    b10_169_c0_ok

/-- Branch `b10_170` passes up to the trim. -/
theorem b10_170_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_170_top b10_170 = true :=
  branchOK_of_parts b10_170_tabs_ok
    rfl
    b10_170_integral_ok
    b10_170_c0_ok

/-- Branch `b10_171` passes up to the trim. -/
theorem b10_171_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_171_top b10_171 = true :=
  branchOK_of_parts b10_171_tabs_ok
    rfl
    b10_171_integral_ok
    b10_171_c0_ok

/-- Branch `b10_172` passes up to the trim. -/
theorem b10_172_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_172_top b10_172 = true :=
  branchOK_of_parts b10_172_tabs_ok
    rfl
    b10_172_integral_ok
    b10_172_c0_ok

/-- Branch `b10_173` passes up to the trim. -/
theorem b10_173_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_173_top b10_173 = true :=
  branchOK_of_parts b10_173_tabs_ok
    rfl
    b10_173_integral_ok
    b10_173_c0_ok

/-- Branch `b10_174` passes up to the trim. -/
theorem b10_174_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_174_top b10_174 = true :=
  branchOK_of_parts b10_174_tabs_ok
    rfl
    b10_174_integral_ok
    b10_174_c0_ok

/-- Branch `b10_175` passes up to the trim. -/
theorem b10_175_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_175_top b10_175 = true :=
  branchOK_of_parts b10_175_tabs_ok
    rfl
    b10_175_integral_ok
    b10_175_c0_ok

/-- Branch `b10_176` passes up to the trim. -/
theorem b10_176_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_176_top b10_176 = true :=
  branchOK_of_parts b10_176_tabs_ok
    rfl
    b10_176_integral_ok
    b10_176_c0_ok

/-- Branch `b10_177` passes up to the trim. -/
theorem b10_177_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_177_top b10_177 = true :=
  branchOK_of_parts b10_177_tabs_ok
    rfl
    b10_177_integral_ok
    b10_177_c0_ok

/-- Branch `b10_178` passes up to the trim. -/
theorem b10_178_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_178_top b10_178 = true :=
  branchOK_of_parts b10_178_tabs_ok
    rfl
    b10_178_integral_ok
    b10_178_c0_ok

/-- Branch `b10_179` passes up to the trim. -/
theorem b10_179_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_179_top b10_179 = true :=
  branchOK_of_parts b10_179_tabs_ok
    rfl
    b10_179_integral_ok
    b10_179_c0_ok

/-- Branch `b10_180` passes up to the trim. -/
theorem b10_180_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_180_top b10_180 = true :=
  branchOK_of_parts b10_180_tabs_ok
    rfl
    b10_180_integral_ok
    b10_180_c0_ok

/-- Branch `b10_181` passes up to the trim. -/
theorem b10_181_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_181_top b10_181 = true :=
  branchOK_of_parts b10_181_tabs_ok
    rfl
    b10_181_integral_ok
    b10_181_c0_ok

/-- Branch `b10_182` passes up to the trim. -/
theorem b10_182_ok :
    branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ b10_182_top b10_182 = true :=
  branchOK_of_parts b10_182_tabs_ok
    rfl
    b10_182_integral_ok
    b10_182_c0_ok

/-- Top alternatives and branches 0 of band 10. -/
def band10Pairs0 : List (Spec × Branch) := [
  (b10_0_top, b10_0),
  (b10_1_top, b10_1),
  (b10_2_top, b10_2),
  (b10_3_top, b10_3),
  (b10_4_top, b10_4),
  (b10_5_top, b10_5),
  (b10_6_top, b10_6),
  (b10_7_top, b10_7),
  (b10_8_top, b10_8),
  (b10_9_top, b10_9),
  (b10_10_top, b10_10),
  (b10_11_top, b10_11),
  (b10_12_top, b10_12),
  (b10_13_top, b10_13),
  (b10_14_top, b10_14),
  (b10_15_top, b10_15),
  (b10_16_top, b10_16),
  (b10_17_top, b10_17),
  (b10_18_top, b10_18),
  (b10_19_top, b10_19),
  (b10_20_top, b10_20),
  (b10_21_top, b10_21),
  (b10_22_top, b10_22),
  (b10_23_top, b10_23),
  (b10_24_top, b10_24),
  (b10_25_top, b10_25),
  (b10_26_top, b10_26),
  (b10_27_top, b10_27),
  (b10_28_top, b10_28),
  (b10_29_top, b10_29),
  (b10_30_top, b10_30),
  (b10_31_top, b10_31)]

/-- The branches 0 of band 10 pass up to the trim. -/
theorem band10Pairs0_ok :
    ∀ q ∈ band10Pairs0, branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ q.1 q.2 = true :=
  List.forall_mem_cons.mpr <| And.intro b10_0_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_1_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_2_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_3_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_4_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_5_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_6_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_7_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_8_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_9_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_10_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_11_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_12_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_13_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_14_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_15_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_16_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_17_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_18_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_19_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_20_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_21_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_22_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_23_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_24_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_25_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_26_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_27_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_28_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_29_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_30_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_31_ok <|
    List.forall_mem_nil _

/-- Top alternatives and branches 1 of band 10. -/
def band10Pairs1 : List (Spec × Branch) := [
  (b10_32_top, b10_32),
  (b10_33_top, b10_33),
  (b10_34_top, b10_34),
  (b10_35_top, b10_35),
  (b10_36_top, b10_36),
  (b10_37_top, b10_37),
  (b10_38_top, b10_38),
  (b10_39_top, b10_39),
  (b10_40_top, b10_40),
  (b10_41_top, b10_41),
  (b10_42_top, b10_42),
  (b10_43_top, b10_43),
  (b10_44_top, b10_44),
  (b10_45_top, b10_45),
  (b10_46_top, b10_46),
  (b10_47_top, b10_47),
  (b10_48_top, b10_48),
  (b10_49_top, b10_49),
  (b10_50_top, b10_50),
  (b10_51_top, b10_51),
  (b10_52_top, b10_52),
  (b10_53_top, b10_53),
  (b10_54_top, b10_54),
  (b10_55_top, b10_55),
  (b10_56_top, b10_56),
  (b10_57_top, b10_57),
  (b10_58_top, b10_58),
  (b10_59_top, b10_59),
  (b10_60_top, b10_60),
  (b10_61_top, b10_61),
  (b10_62_top, b10_62),
  (b10_63_top, b10_63)]

/-- The branches 1 of band 10 pass up to the trim. -/
theorem band10Pairs1_ok :
    ∀ q ∈ band10Pairs1, branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ q.1 q.2 = true :=
  List.forall_mem_cons.mpr <| And.intro b10_32_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_33_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_34_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_35_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_36_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_37_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_38_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_39_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_40_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_41_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_42_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_43_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_44_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_45_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_46_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_47_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_48_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_49_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_50_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_51_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_52_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_53_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_54_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_55_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_56_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_57_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_58_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_59_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_60_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_61_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_62_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_63_ok <|
    List.forall_mem_nil _

/-- Top alternatives and branches 2 of band 10. -/
def band10Pairs2 : List (Spec × Branch) := [
  (b10_64_top, b10_64),
  (b10_65_top, b10_65),
  (b10_66_top, b10_66),
  (b10_67_top, b10_67),
  (b10_68_top, b10_68),
  (b10_69_top, b10_69),
  (b10_70_top, b10_70),
  (b10_71_top, b10_71),
  (b10_72_top, b10_72),
  (b10_73_top, b10_73),
  (b10_74_top, b10_74),
  (b10_75_top, b10_75),
  (b10_76_top, b10_76),
  (b10_77_top, b10_77),
  (b10_78_top, b10_78),
  (b10_79_top, b10_79),
  (b10_80_top, b10_80),
  (b10_81_top, b10_81),
  (b10_82_top, b10_82),
  (b10_83_top, b10_83),
  (b10_84_top, b10_84),
  (b10_85_top, b10_85),
  (b10_86_top, b10_86),
  (b10_87_top, b10_87),
  (b10_88_top, b10_88),
  (b10_89_top, b10_89),
  (b10_90_top, b10_90),
  (b10_91_top, b10_91),
  (b10_92_top, b10_92),
  (b10_93_top, b10_93),
  (b10_94_top, b10_94),
  (b10_95_top, b10_95)]

/-- The branches 2 of band 10 pass up to the trim. -/
theorem band10Pairs2_ok :
    ∀ q ∈ band10Pairs2, branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ q.1 q.2 = true :=
  List.forall_mem_cons.mpr <| And.intro b10_64_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_65_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_66_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_67_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_68_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_69_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_70_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_71_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_72_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_73_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_74_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_75_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_76_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_77_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_78_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_79_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_80_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_81_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_82_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_83_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_84_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_85_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_86_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_87_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_88_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_89_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_90_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_91_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_92_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_93_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_94_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_95_ok <|
    List.forall_mem_nil _

/-- Top alternatives and branches 3 of band 10. -/
def band10Pairs3 : List (Spec × Branch) := [
  (b10_96_top, b10_96),
  (b10_97_top, b10_97),
  (b10_98_top, b10_98),
  (b10_99_top, b10_99),
  (b10_100_top, b10_100),
  (b10_101_top, b10_101),
  (b10_102_top, b10_102),
  (b10_103_top, b10_103),
  (b10_104_top, b10_104),
  (b10_105_top, b10_105),
  (b10_106_top, b10_106),
  (b10_107_top, b10_107),
  (b10_108_top, b10_108),
  (b10_109_top, b10_109),
  (b10_110_top, b10_110),
  (b10_111_top, b10_111),
  (b10_112_top, b10_112),
  (b10_113_top, b10_113),
  (b10_114_top, b10_114),
  (b10_115_top, b10_115),
  (b10_116_top, b10_116),
  (b10_117_top, b10_117),
  (b10_118_top, b10_118),
  (b10_119_top, b10_119),
  (b10_120_top, b10_120),
  (b10_121_top, b10_121),
  (b10_122_top, b10_122),
  (b10_123_top, b10_123),
  (b10_124_top, b10_124),
  (b10_125_top, b10_125),
  (b10_126_top, b10_126),
  (b10_127_top, b10_127)]

/-- The branches 3 of band 10 pass up to the trim. -/
theorem band10Pairs3_ok :
    ∀ q ∈ band10Pairs3, branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ q.1 q.2 = true :=
  List.forall_mem_cons.mpr <| And.intro b10_96_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_97_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_98_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_99_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_100_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_101_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_102_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_103_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_104_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_105_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_106_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_107_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_108_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_109_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_110_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_111_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_112_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_113_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_114_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_115_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_116_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_117_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_118_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_119_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_120_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_121_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_122_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_123_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_124_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_125_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_126_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_127_ok <|
    List.forall_mem_nil _

/-- Top alternatives and branches 4 of band 10. -/
def band10Pairs4 : List (Spec × Branch) := [
  (b10_128_top, b10_128),
  (b10_129_top, b10_129),
  (b10_130_top, b10_130),
  (b10_131_top, b10_131),
  (b10_132_top, b10_132),
  (b10_133_top, b10_133),
  (b10_134_top, b10_134),
  (b10_135_top, b10_135),
  (b10_136_top, b10_136),
  (b10_137_top, b10_137),
  (b10_138_top, b10_138),
  (b10_139_top, b10_139),
  (b10_140_top, b10_140),
  (b10_141_top, b10_141),
  (b10_142_top, b10_142),
  (b10_143_top, b10_143),
  (b10_144_top, b10_144),
  (b10_145_top, b10_145),
  (b10_146_top, b10_146),
  (b10_147_top, b10_147),
  (b10_148_top, b10_148),
  (b10_149_top, b10_149),
  (b10_150_top, b10_150),
  (b10_151_top, b10_151),
  (b10_152_top, b10_152),
  (b10_153_top, b10_153),
  (b10_154_top, b10_154),
  (b10_155_top, b10_155),
  (b10_156_top, b10_156),
  (b10_157_top, b10_157),
  (b10_158_top, b10_158),
  (b10_159_top, b10_159)]

/-- The branches 4 of band 10 pass up to the trim. -/
theorem band10Pairs4_ok :
    ∀ q ∈ band10Pairs4, branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ q.1 q.2 = true :=
  List.forall_mem_cons.mpr <| And.intro b10_128_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_129_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_130_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_131_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_132_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_133_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_134_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_135_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_136_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_137_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_138_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_139_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_140_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_141_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_142_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_143_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_144_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_145_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_146_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_147_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_148_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_149_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_150_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_151_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_152_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_153_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_154_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_155_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_156_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_157_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_158_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_159_ok <|
    List.forall_mem_nil _

/-- Top alternatives and branches 5 of band 10. -/
def band10Pairs5 : List (Spec × Branch) := [
  (b10_160_top, b10_160),
  (b10_161_top, b10_161),
  (b10_162_top, b10_162),
  (b10_163_top, b10_163),
  (b10_164_top, b10_164),
  (b10_165_top, b10_165),
  (b10_166_top, b10_166),
  (b10_167_top, b10_167),
  (b10_168_top, b10_168),
  (b10_169_top, b10_169),
  (b10_170_top, b10_170),
  (b10_171_top, b10_171),
  (b10_172_top, b10_172),
  (b10_173_top, b10_173),
  (b10_174_top, b10_174),
  (b10_175_top, b10_175),
  (b10_176_top, b10_176),
  (b10_177_top, b10_177),
  (b10_178_top, b10_178),
  (b10_179_top, b10_179),
  (b10_180_top, b10_180),
  (b10_181_top, b10_181),
  (b10_182_top, b10_182)]

/-- The branches 5 of band 10 pass up to the trim. -/
theorem band10Pairs5_ok :
    ∀ q ∈ band10Pairs5, branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ q.1 q.2 = true :=
  List.forall_mem_cons.mpr <| And.intro b10_160_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_161_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_162_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_163_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_164_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_165_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_166_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_167_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_168_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_169_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_170_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_171_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_172_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_173_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_174_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_175_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_176_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_177_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_178_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_179_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_180_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_181_ok <|
    List.forall_mem_cons.mpr <| And.intro b10_182_ok <|
    List.forall_mem_nil _

/-- The top alternatives and branches of band 10. -/
def band10Pairs : List (Spec × Branch) :=
  band10Pairs0 ++
  (band10Pairs1 ++
  (band10Pairs2 ++
  (band10Pairs3 ++
  (band10Pairs4 ++
  band10Pairs5))))

/-- The listed tops of band 10 are its top alternatives. -/
theorem band10_tops :
    specsSame (topSpecs 27720 10) (band10Pairs.map Prod.fst) = true := by
  decide +kernel

/-- Every top alternative of band 10 has a branch passing up to the trim. -/
theorem band10_branches :
    ∀ tp ∈ topSpecs 27720 10,
      ∃ b, branchOK 27720 10 ⟨60666666667607, 999999999999999⟩ tp b = true :=
  exists_branchOK band10_tops
    (List.forall_mem_append.mpr <| And.intro band10Pairs0_ok <|
    List.forall_mem_append.mpr <| And.intro band10Pairs1_ok <|
    List.forall_mem_append.mpr <| And.intro band10Pairs2_ok <|
    List.forall_mem_append.mpr <| And.intro band10Pairs3_ok <|
    List.forall_mem_append.mpr <| And.intro band10Pairs4_ok <|
    band10Pairs5_ok)

end Erdos361.Certificates.BandsCoupled
