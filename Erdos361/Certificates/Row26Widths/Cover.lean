module

public import Erdos361.Certificates.Row26Widths.Small0
public import Erdos361.Certificates.Row26Widths.Small1
public import Erdos361.Certificates.Row26Widths.Small2
public import Erdos361.Certificates.Row26Widths.Small3
public import Erdos361.Certificates.Row26Widths.Shifted0
public import Erdos361.Certificates.Row26Widths.Shifted1
public import Erdos361.Certificates.Row26Widths.Shifted2
public import Erdos361.Certificates.Row26Widths.Shifted3
public import Erdos361.Certificates.T6TripledWidths.CoreCoverage

/-! # Row 26 width certificates at the listed cores (generated) -/

@[expose] public section

namespace Erdos361.Certificates.Row26Widths

open MovingWidths T6TripledWidths

/-- The small-minimum certificates with their orders. -/
def smallCerts : List (ℕ × CoreCert) :=
  [(13, small13_0), (13, small13_1), (13, small13_2), (13, small13_3), (13, small13_4),
   (13, small13_5), (13, small13_6), (13, small13_7), (13, small13_8), (13, small13_9),
   (16, small16_0), (16, small16_1), (16, small16_2), (16, small16_3), (16, small16_4),
   (16, small16_5), (16, small16_6), (16, small16_7), (16, small16_8), (16, small16_9),
   (16, small16_10), (16, small16_11), (16, small16_12), (16, small16_13), (16, small16_14),
   (16, small16_15), (16, small16_16), (16, small16_17), (16, small16_18), (16, small16_19),
   (16, small16_20), (16, small16_21), (16, small16_22), (16, small16_23), (16, small16_24),
   (16, small16_25), (16, small16_26), (16, small16_27), (16, small16_28), (16, small16_29),
   (16, small16_30), (16, small16_31), (16, small16_32), (16, small16_33), (16, small16_34),
   (16, small16_35), (16, small16_36), (16, small16_37), (16, small16_38), (16, small16_39),
   (16, small16_40), (16, small16_41), (16, small16_42), (16, small16_43), (16, small16_44),
   (16, small16_45), (16, small16_46), (16, small16_47), (16, small16_48), (16, small16_49),
   (16, small16_50), (16, small16_51), (16, small16_52), (16, small16_53), (16, small16_54),
   (16, small16_55), (16, small16_56), (16, small16_57), (16, small16_58), (16, small16_59),
   (16, small16_60), (16, small16_61), (16, small16_62), (16, small16_63), (16, small16_64),
   (17, small17_0), (17, small17_1), (17, small17_2), (17, small17_3), (18, small18_0),
   (18, small18_1), (18, small18_2), (19, small19_0), (19, small19_1), (19, small19_2),
   (19, small19_3), (19, small19_4), (19, small19_5), (19, small19_6), (19, small19_7),
   (19, small19_8), (19, small19_9), (19, small19_10), (19, small19_11), (19, small19_12),
   (19, small19_13), (19, small19_14), (19, small19_15), (19, small19_16), (19, small19_17),
   (19, small19_18), (19, small19_19), (19, small19_20), (23, small23_0), (23, small23_1),
   (23, small23_2), (23, small23_3), (24, small24_0), (24, small24_1), (24, small24_2),
   (24, small24_3), (26, small26_0), (26, small26_1), (26, small26_2), (26, small26_3),
   (26, small26_4), (26, small26_5), (26, small26_6), (26, small26_7), (26, small26_8),
   (26, small26_9), (29, small29_0), (29, small29_1), (29, small29_2), (29, small29_3),
   (29, small29_4), (29, small29_5), (32, small32_0), (32, small32_1), (32, small32_2),
   (32, small32_3), (32, small32_4), (32, small32_5), (32, small32_6), (32, small32_7),
   (32, small32_8), (32, small32_9), (32, small32_10), (32, small32_11), (32, small32_12),
   (32, small32_13), (32, small32_14), (32, small32_15), (32, small32_16), (32, small32_17),
   (32, small32_18), (32, small32_19), (32, small32_20), (32, small32_21), (32, small32_22),
   (32, small32_23), (32, small32_24), (32, small32_25), (32, small32_26), (32, small32_27),
   (32, small32_28), (32, small32_29), (32, small32_30), (32, small32_31), (32, small32_32),
   (32, small32_33), (32, small32_34), (32, small32_35), (36, small36_0), (36, small36_1),
   (36, small36_2), (38, small38_0), (38, small38_1), (38, small38_2), (38, small38_3),
   (38, small38_4), (38, small38_5), (38, small38_6), (38, small38_7), (38, small38_8),
   (38, small38_9), (38, small38_10), (38, small38_11), (38, small38_12), (38, small38_13),
   (38, small38_14), (38, small38_15), (38, small38_16), (38, small38_17), (41, small41_0),
   (41, small41_1), (41, small41_2), (41, small41_3), (41, small41_4), (41, small41_5),
   (41, small41_6), (41, small41_7), (41, small41_8), (41, small41_9), (41, small41_10),
   (41, small41_11), (41, small41_12), (41, small41_13), (47, small47_0), (47, small47_1),
   (47, small47_2), (47, small47_3), (47, small47_4), (47, small47_5), (47, small47_6),
   (47, small47_7), (47, small47_8), (47, small47_9), (47, small47_10), (47, small47_11),
   (47, small47_12), (47, small47_13), (47, small47_14), (47, small47_15), (13, small13_10),
   (13, small13_11), (13, small13_12), (13, small13_13), (13, small13_14), (16, small16_65),
   (16, small16_66), (16, small16_67), (16, small16_68), (16, small16_69), (17, small17_4),
   (17, small17_5), (19, small19_21), (19, small19_22), (19, small19_23), (23, small23_4),
   (23, small23_5), (23, small23_6), (23, small23_7), (26, small26_10), (26, small26_11),
   (29, small29_6), (29, small29_7), (29, small29_8), (29, small29_9)]

set_option maxRecDepth 100000 in
/-- Every small-minimum certificate passes. -/
theorem smallCerts_ok :
    smallCerts.all (fun p => coreOK (smallSetting p.1) start finish p.2) = true := by
  simp only [smallCerts, List.all_cons, List.all_nil, Bool.true_and, small13_0_ok, small13_1_ok,
    small13_2_ok, small13_3_ok, small13_4_ok, small13_5_ok, small13_6_ok, small13_7_ok,
    small13_8_ok, small13_9_ok, small16_0_ok, small16_1_ok, small16_2_ok, small16_3_ok,
    small16_4_ok, small16_5_ok, small16_6_ok, small16_7_ok, small16_8_ok, small16_9_ok,
    small16_10_ok, small16_11_ok, small16_12_ok, small16_13_ok, small16_14_ok, small16_15_ok,
    small16_16_ok, small16_17_ok, small16_18_ok, small16_19_ok, small16_20_ok, small16_21_ok,
    small16_22_ok, small16_23_ok, small16_24_ok, small16_25_ok, small16_26_ok, small16_27_ok,
    small16_28_ok, small16_29_ok, small16_30_ok, small16_31_ok, small16_32_ok, small16_33_ok,
    small16_34_ok, small16_35_ok, small16_36_ok, small16_37_ok, small16_38_ok, small16_39_ok,
    small16_40_ok, small16_41_ok, small16_42_ok, small16_43_ok, small16_44_ok, small16_45_ok,
    small16_46_ok, small16_47_ok, small16_48_ok, small16_49_ok, small16_50_ok, small16_51_ok,
    small16_52_ok, small16_53_ok, small16_54_ok, small16_55_ok, small16_56_ok, small16_57_ok,
    small16_58_ok, small16_59_ok, small16_60_ok, small16_61_ok, small16_62_ok, small16_63_ok,
    small16_64_ok, small17_0_ok, small17_1_ok, small17_2_ok, small17_3_ok, small18_0_ok,
    small18_1_ok, small18_2_ok, small19_0_ok, small19_1_ok, small19_2_ok, small19_3_ok,
    small19_4_ok, small19_5_ok, small19_6_ok, small19_7_ok, small19_8_ok, small19_9_ok,
    small19_10_ok, small19_11_ok, small19_12_ok, small19_13_ok, small19_14_ok, small19_15_ok,
    small19_16_ok, small19_17_ok, small19_18_ok, small19_19_ok, small19_20_ok, small23_0_ok,
    small23_1_ok, small23_2_ok, small23_3_ok, small24_0_ok, small24_1_ok, small24_2_ok,
    small24_3_ok, small26_0_ok, small26_1_ok, small26_2_ok, small26_3_ok, small26_4_ok,
    small26_5_ok, small26_6_ok, small26_7_ok, small26_8_ok, small26_9_ok, small29_0_ok,
    small29_1_ok, small29_2_ok, small29_3_ok, small29_4_ok, small29_5_ok, small32_0_ok,
    small32_1_ok, small32_2_ok, small32_3_ok, small32_4_ok, small32_5_ok, small32_6_ok,
    small32_7_ok, small32_8_ok, small32_9_ok, small32_10_ok, small32_11_ok, small32_12_ok,
    small32_13_ok, small32_14_ok, small32_15_ok, small32_16_ok, small32_17_ok, small32_18_ok,
    small32_19_ok, small32_20_ok, small32_21_ok, small32_22_ok, small32_23_ok, small32_24_ok,
    small32_25_ok, small32_26_ok, small32_27_ok, small32_28_ok, small32_29_ok, small32_30_ok,
    small32_31_ok, small32_32_ok, small32_33_ok, small32_34_ok, small32_35_ok, small36_0_ok,
    small36_1_ok, small36_2_ok, small38_0_ok, small38_1_ok, small38_2_ok, small38_3_ok,
    small38_4_ok, small38_5_ok, small38_6_ok, small38_7_ok, small38_8_ok, small38_9_ok,
    small38_10_ok, small38_11_ok, small38_12_ok, small38_13_ok, small38_14_ok, small38_15_ok,
    small38_16_ok, small38_17_ok, small41_0_ok, small41_1_ok, small41_2_ok, small41_3_ok,
    small41_4_ok, small41_5_ok, small41_6_ok, small41_7_ok, small41_8_ok, small41_9_ok,
    small41_10_ok, small41_11_ok, small41_12_ok, small41_13_ok, small47_0_ok, small47_1_ok,
    small47_2_ok, small47_3_ok, small47_4_ok, small47_5_ok, small47_6_ok, small47_7_ok,
    small47_8_ok, small47_9_ok, small47_10_ok, small47_11_ok, small47_12_ok, small47_13_ok,
    small47_14_ok, small47_15_ok, small13_10_ok, small13_11_ok, small13_12_ok, small13_13_ok,
    small13_14_ok, small16_65_ok, small16_66_ok, small16_67_ok, small16_68_ok, small16_69_ok,
    small17_4_ok, small17_5_ok, small19_21_ok, small19_22_ok, small19_23_ok, small23_4_ok,
    small23_5_ok, small23_6_ok, small23_7_ok, small26_10_ok, small26_11_ok, small29_6_ok,
    small29_7_ok, small29_8_ok, small29_9_ok]

/-- Every listed core key at a tripled order of row 26 has a small-minimum certificate. -/
theorem small_covered : knownKeys.all (fun key => !orders.contains key.order ||
    smallCerts.any fun p => p.1 == key.order && p.2.target == key.target &&
      p.2.support == key.support && p.2.support.contains 0) = true := by
  decide +kernel

/-- The shifted-minimum certificates with their orders. -/
def shiftedCerts : List (ℕ × CoreCert) :=
  [(13, shifted13_0), (13, shifted13_1), (13, shifted13_2), (13, shifted13_3), (13, shifted13_4),
   (13, shifted13_5), (13, shifted13_6), (13, shifted13_7), (13, shifted13_8), (13, shifted13_9),
   (16, shifted16_0), (16, shifted16_1), (16, shifted16_2), (16, shifted16_3), (16, shifted16_4),
   (16, shifted16_5), (16, shifted16_6), (16, shifted16_7), (16, shifted16_8), (16, shifted16_9),
   (16, shifted16_10), (16, shifted16_11), (16, shifted16_12), (16, shifted16_13),
   (16, shifted16_14), (16, shifted16_15), (16, shifted16_16), (16, shifted16_17),
   (16, shifted16_18), (16, shifted16_19), (16, shifted16_20), (16, shifted16_21),
   (16, shifted16_22), (16, shifted16_23), (16, shifted16_24), (16, shifted16_25),
   (16, shifted16_26), (16, shifted16_27), (16, shifted16_28), (16, shifted16_29),
   (16, shifted16_30), (16, shifted16_31), (16, shifted16_32), (16, shifted16_33),
   (16, shifted16_34), (16, shifted16_35), (16, shifted16_36), (16, shifted16_37),
   (16, shifted16_38), (16, shifted16_39), (16, shifted16_40), (16, shifted16_41),
   (16, shifted16_42), (16, shifted16_43), (16, shifted16_44), (16, shifted16_45),
   (16, shifted16_46), (16, shifted16_47), (16, shifted16_48), (16, shifted16_49),
   (16, shifted16_50), (16, shifted16_51), (16, shifted16_52), (16, shifted16_53),
   (16, shifted16_54), (16, shifted16_55), (16, shifted16_56), (16, shifted16_57),
   (16, shifted16_58), (16, shifted16_59), (16, shifted16_60), (16, shifted16_61),
   (16, shifted16_62), (16, shifted16_63), (16, shifted16_64), (17, shifted17_0),
   (17, shifted17_1), (17, shifted17_2), (17, shifted17_3), (18, shifted18_0), (18, shifted18_1),
   (18, shifted18_2), (19, shifted19_0), (19, shifted19_1), (19, shifted19_2), (19, shifted19_3),
   (19, shifted19_4), (19, shifted19_5), (19, shifted19_6), (19, shifted19_7), (19, shifted19_8),
   (19, shifted19_9), (19, shifted19_10), (19, shifted19_11), (19, shifted19_12),
   (19, shifted19_13), (19, shifted19_14), (19, shifted19_15), (19, shifted19_16),
   (19, shifted19_17), (19, shifted19_18), (19, shifted19_19), (19, shifted19_20),
   (23, shifted23_0), (23, shifted23_1), (23, shifted23_2), (23, shifted23_3), (24, shifted24_0),
   (24, shifted24_1), (24, shifted24_2), (24, shifted24_3), (26, shifted26_0), (26, shifted26_1),
   (26, shifted26_2), (26, shifted26_3), (26, shifted26_4), (26, shifted26_5), (26, shifted26_6),
   (26, shifted26_7), (26, shifted26_8), (26, shifted26_9), (29, shifted29_0), (29, shifted29_1),
   (29, shifted29_2), (29, shifted29_3), (29, shifted29_4), (29, shifted29_5), (32, shifted32_0),
   (32, shifted32_1), (32, shifted32_2), (32, shifted32_3), (32, shifted32_4), (32, shifted32_5),
   (32, shifted32_6), (32, shifted32_7), (32, shifted32_8), (32, shifted32_9), (32, shifted32_10),
   (32, shifted32_11), (32, shifted32_12), (32, shifted32_13), (32, shifted32_14),
   (32, shifted32_15), (32, shifted32_16), (32, shifted32_17), (32, shifted32_18),
   (32, shifted32_19), (32, shifted32_20), (32, shifted32_21), (32, shifted32_22),
   (32, shifted32_23), (32, shifted32_24), (32, shifted32_25), (32, shifted32_26),
   (32, shifted32_27), (32, shifted32_28), (32, shifted32_29), (32, shifted32_30),
   (32, shifted32_31), (32, shifted32_32), (32, shifted32_33), (32, shifted32_34),
   (32, shifted32_35), (36, shifted36_0), (36, shifted36_1), (36, shifted36_2), (38, shifted38_0),
   (38, shifted38_1), (38, shifted38_2), (38, shifted38_3), (38, shifted38_4), (38, shifted38_5),
   (38, shifted38_6), (38, shifted38_7), (38, shifted38_8), (38, shifted38_9), (38, shifted38_10),
   (38, shifted38_11), (38, shifted38_12), (38, shifted38_13), (38, shifted38_14),
   (38, shifted38_15), (38, shifted38_16), (38, shifted38_17), (41, shifted41_0),
   (41, shifted41_1), (41, shifted41_2), (41, shifted41_3), (41, shifted41_4), (41, shifted41_5),
   (41, shifted41_6), (41, shifted41_7), (41, shifted41_8), (41, shifted41_9), (41, shifted41_10),
   (41, shifted41_11), (41, shifted41_12), (41, shifted41_13), (47, shifted47_0),
   (47, shifted47_1), (47, shifted47_2), (47, shifted47_3), (47, shifted47_4), (47, shifted47_5),
   (47, shifted47_6), (47, shifted47_7), (47, shifted47_8), (47, shifted47_9), (47, shifted47_10),
   (47, shifted47_11), (47, shifted47_12), (47, shifted47_13), (47, shifted47_14),
   (47, shifted47_15), (13, shifted13_10), (13, shifted13_11), (13, shifted13_12),
   (13, shifted13_13), (13, shifted13_14), (16, shifted16_65), (16, shifted16_66),
   (16, shifted16_67), (16, shifted16_68), (16, shifted16_69), (17, shifted17_4),
   (17, shifted17_5), (19, shifted19_21), (19, shifted19_22), (19, shifted19_23),
   (23, shifted23_4), (23, shifted23_5), (23, shifted23_6), (23, shifted23_7), (26, shifted26_10),
   (26, shifted26_11), (29, shifted29_6), (29, shifted29_7), (29, shifted29_8), (29, shifted29_9)]

set_option maxRecDepth 100000 in
/-- Every shifted-minimum certificate passes. -/
theorem shiftedCerts_ok :
    shiftedCerts.all (fun p => coreOK (shiftedSetting p.1) start finish p.2) = true := by
  simp only [shiftedCerts, List.all_cons, List.all_nil, Bool.true_and, shifted13_0_ok,
    shifted13_1_ok, shifted13_2_ok, shifted13_3_ok, shifted13_4_ok, shifted13_5_ok, shifted13_6_ok,
    shifted13_7_ok, shifted13_8_ok, shifted13_9_ok, shifted16_0_ok, shifted16_1_ok, shifted16_2_ok,
    shifted16_3_ok, shifted16_4_ok, shifted16_5_ok, shifted16_6_ok, shifted16_7_ok, shifted16_8_ok,
    shifted16_9_ok, shifted16_10_ok, shifted16_11_ok, shifted16_12_ok, shifted16_13_ok,
    shifted16_14_ok, shifted16_15_ok, shifted16_16_ok, shifted16_17_ok, shifted16_18_ok,
    shifted16_19_ok, shifted16_20_ok, shifted16_21_ok, shifted16_22_ok, shifted16_23_ok,
    shifted16_24_ok, shifted16_25_ok, shifted16_26_ok, shifted16_27_ok, shifted16_28_ok,
    shifted16_29_ok, shifted16_30_ok, shifted16_31_ok, shifted16_32_ok, shifted16_33_ok,
    shifted16_34_ok, shifted16_35_ok, shifted16_36_ok, shifted16_37_ok, shifted16_38_ok,
    shifted16_39_ok, shifted16_40_ok, shifted16_41_ok, shifted16_42_ok, shifted16_43_ok,
    shifted16_44_ok, shifted16_45_ok, shifted16_46_ok, shifted16_47_ok, shifted16_48_ok,
    shifted16_49_ok, shifted16_50_ok, shifted16_51_ok, shifted16_52_ok, shifted16_53_ok,
    shifted16_54_ok, shifted16_55_ok, shifted16_56_ok, shifted16_57_ok, shifted16_58_ok,
    shifted16_59_ok, shifted16_60_ok, shifted16_61_ok, shifted16_62_ok, shifted16_63_ok,
    shifted16_64_ok, shifted17_0_ok, shifted17_1_ok, shifted17_2_ok, shifted17_3_ok,
    shifted18_0_ok, shifted18_1_ok, shifted18_2_ok, shifted19_0_ok, shifted19_1_ok, shifted19_2_ok,
    shifted19_3_ok, shifted19_4_ok, shifted19_5_ok, shifted19_6_ok, shifted19_7_ok, shifted19_8_ok,
    shifted19_9_ok, shifted19_10_ok, shifted19_11_ok, shifted19_12_ok, shifted19_13_ok,
    shifted19_14_ok, shifted19_15_ok, shifted19_16_ok, shifted19_17_ok, shifted19_18_ok,
    shifted19_19_ok, shifted19_20_ok, shifted23_0_ok, shifted23_1_ok, shifted23_2_ok,
    shifted23_3_ok, shifted24_0_ok, shifted24_1_ok, shifted24_2_ok, shifted24_3_ok, shifted26_0_ok,
    shifted26_1_ok, shifted26_2_ok, shifted26_3_ok, shifted26_4_ok, shifted26_5_ok, shifted26_6_ok,
    shifted26_7_ok, shifted26_8_ok, shifted26_9_ok, shifted29_0_ok, shifted29_1_ok, shifted29_2_ok,
    shifted29_3_ok, shifted29_4_ok, shifted29_5_ok, shifted32_0_ok, shifted32_1_ok, shifted32_2_ok,
    shifted32_3_ok, shifted32_4_ok, shifted32_5_ok, shifted32_6_ok, shifted32_7_ok, shifted32_8_ok,
    shifted32_9_ok, shifted32_10_ok, shifted32_11_ok, shifted32_12_ok, shifted32_13_ok,
    shifted32_14_ok, shifted32_15_ok, shifted32_16_ok, shifted32_17_ok, shifted32_18_ok,
    shifted32_19_ok, shifted32_20_ok, shifted32_21_ok, shifted32_22_ok, shifted32_23_ok,
    shifted32_24_ok, shifted32_25_ok, shifted32_26_ok, shifted32_27_ok, shifted32_28_ok,
    shifted32_29_ok, shifted32_30_ok, shifted32_31_ok, shifted32_32_ok, shifted32_33_ok,
    shifted32_34_ok, shifted32_35_ok, shifted36_0_ok, shifted36_1_ok, shifted36_2_ok,
    shifted38_0_ok, shifted38_1_ok, shifted38_2_ok, shifted38_3_ok, shifted38_4_ok, shifted38_5_ok,
    shifted38_6_ok, shifted38_7_ok, shifted38_8_ok, shifted38_9_ok, shifted38_10_ok,
    shifted38_11_ok, shifted38_12_ok, shifted38_13_ok, shifted38_14_ok, shifted38_15_ok,
    shifted38_16_ok, shifted38_17_ok, shifted41_0_ok, shifted41_1_ok, shifted41_2_ok,
    shifted41_3_ok, shifted41_4_ok, shifted41_5_ok, shifted41_6_ok, shifted41_7_ok, shifted41_8_ok,
    shifted41_9_ok, shifted41_10_ok, shifted41_11_ok, shifted41_12_ok, shifted41_13_ok,
    shifted47_0_ok, shifted47_1_ok, shifted47_2_ok, shifted47_3_ok, shifted47_4_ok, shifted47_5_ok,
    shifted47_6_ok, shifted47_7_ok, shifted47_8_ok, shifted47_9_ok, shifted47_10_ok,
    shifted47_11_ok, shifted47_12_ok, shifted47_13_ok, shifted47_14_ok, shifted47_15_ok,
    shifted13_10_ok, shifted13_11_ok, shifted13_12_ok, shifted13_13_ok, shifted13_14_ok,
    shifted16_65_ok, shifted16_66_ok, shifted16_67_ok, shifted16_68_ok, shifted16_69_ok,
    shifted17_4_ok, shifted17_5_ok, shifted19_21_ok, shifted19_22_ok, shifted19_23_ok,
    shifted23_4_ok, shifted23_5_ok, shifted23_6_ok, shifted23_7_ok, shifted26_10_ok,
    shifted26_11_ok, shifted29_6_ok, shifted29_7_ok, shifted29_8_ok, shifted29_9_ok]

/-- Every listed core key at a tripled order of row 26 has a shifted-minimum certificate. -/
theorem shifted_covered : knownKeys.all (fun key => !orders.contains key.order ||
    shiftedCerts.any fun p => p.1 == key.order && p.2.target == key.target &&
      p.2.support == key.support && p.2.support.contains 0) = true := by
  decide +kernel

end Erdos361.Certificates.Row26Widths
