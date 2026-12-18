module

public import Erdos361.Certificates.Row24Signed.Cover
public import Erdos361.Certificates.Row24Signed.Four.Strip1_000
public import Erdos361.Certificates.Row24Signed.Four.Strip1_001
public import Erdos361.Certificates.Row24Signed.Four.Strip1_002
public import Erdos361.Certificates.Row24Signed.Four.Strip1_003
public import Erdos361.Certificates.Row24Signed.Four.Strip1_004
public import Erdos361.Certificates.Row24Signed.Four.Strip1_005
public import Erdos361.Certificates.Row24Signed.Four.Strip1_006
public import Erdos361.Certificates.Row24Signed.Four.Strip1_007
public import Erdos361.Certificates.Row24Signed.Four.Strip1_008
public import Erdos361.Certificates.Row24Signed.Four.Strip1_009
public import Erdos361.Certificates.Row24Signed.Four.Strip1_010
public import Erdos361.Certificates.Row24Signed.Four.Strip1_011
public import Erdos361.Certificates.Row24Signed.Four.Strip1_012
public import Erdos361.Certificates.Row24Signed.Four.Strip1_013
public import Erdos361.Certificates.Row24Signed.Four.Strip1_014
public import Erdos361.Certificates.Row24Signed.Four.Strip1_015
public import Erdos361.Certificates.Row24Signed.Four.Strip1_016
public import Erdos361.Certificates.Row24Signed.Four.Strip1_017
public import Erdos361.Certificates.Row24Signed.Four.Strip1_018
public import Erdos361.Certificates.Row24Signed.Four.Strip1_019
public import Erdos361.Certificates.Row24Signed.Four.Strip1_020
public import Erdos361.Certificates.Row24Signed.Four.Strip1_021
public import Erdos361.Certificates.Row24Signed.Four.Strip1_022
public import Erdos361.Certificates.Row24Signed.Four.Strip1_023
public import Erdos361.Certificates.Row24Signed.Four.Strip1_024
public import Erdos361.Certificates.Row24Signed.Four.Strip1_025
public import Erdos361.Certificates.Row24Signed.Four.Strip1_026
public import Erdos361.Certificates.Row24Signed.Four.Strip1_027
public import Erdos361.Certificates.Row24Signed.Four.Strip1_028
public import Erdos361.Certificates.Row24Signed.Four.Strip1_029
public import Erdos361.Certificates.Row24Signed.Four.Strip1_030
public import Erdos361.Certificates.Row24Signed.Four.Strip1_031
public import Erdos361.Certificates.Row24Signed.Four.Strip1_032
public import Erdos361.Certificates.Row24Signed.Four.Strip1_033
public import Erdos361.Certificates.Row24Signed.Four.Strip1_034
public import Erdos361.Certificates.Row24Signed.Four.Strip1_035
public import Erdos361.Certificates.Row24Signed.Four.Strip1_036
public import Erdos361.Certificates.Row24Signed.Four.Strip1_037
public import Erdos361.Certificates.Row24Signed.Four.Strip1_038
public import Erdos361.Certificates.Row24Signed.Four.Strip1_039
public import Erdos361.Certificates.Row24Signed.Four.Strip1_040
public import Erdos361.Certificates.Row24Signed.Four.Strip1_041
public import Erdos361.Certificates.Row24Signed.Four.Strip1_042
public import Erdos361.Certificates.Row24Signed.Four.Strip1_043
public import Erdos361.Certificates.Row24Signed.Four.Strip1_044

/-! # Step-four donor certificates and exact region cover -/

@[expose] public section

namespace Erdos361.Certificates.Row24Signed

def fourArchive1 : List CheckedFourStrip := [
  checkedFourStrip1_0,
  checkedFourStrip1_1,
  checkedFourStrip1_2,
  checkedFourStrip1_3,
  checkedFourStrip1_4,
  checkedFourStrip1_5,
  checkedFourStrip1_6,
  checkedFourStrip1_7,
  checkedFourStrip1_8,
  checkedFourStrip1_9,
  checkedFourStrip1_10,
  checkedFourStrip1_11,
  checkedFourStrip1_12,
  checkedFourStrip1_13,
  checkedFourStrip1_14,
  checkedFourStrip1_15,
  checkedFourStrip1_16,
  checkedFourStrip1_17,
  checkedFourStrip1_18,
  checkedFourStrip1_19,
  checkedFourStrip1_20,
  checkedFourStrip1_21,
  checkedFourStrip1_22,
  checkedFourStrip1_23,
  checkedFourStrip1_24,
  checkedFourStrip1_25,
  checkedFourStrip1_26,
  checkedFourStrip1_27,
  checkedFourStrip1_28,
  checkedFourStrip1_29,
  checkedFourStrip1_30,
  checkedFourStrip1_31,
  checkedFourStrip1_32,
  checkedFourStrip1_33,
  checkedFourStrip1_34,
  checkedFourStrip1_35,
  checkedFourStrip1_36,
  checkedFourStrip1_37,
  checkedFourStrip1_38,
  checkedFourStrip1_39,
  checkedFourStrip1_40,
  checkedFourStrip1_41,
  checkedFourStrip1_42,
  checkedFourStrip1_43,
  checkedFourStrip1_44
]

def fourRSlabs1 : List Slab := [
  ⟨⟨(36989 / 84000), (7432 / 16875), (-3277847 / 17000000), (8991 / 13600), (-60268313 / 139000000), (4242 / 3475), 1⟩, [0]⟩,
  ⟨⟨(7432 / 16875), (44609 / 101250), (-3277847 / 17000000), (8991 / 13600), (-60268313 / 139000000), (4242 / 3475), 1⟩, [1]⟩,
  ⟨⟨(44609 / 101250), (46271 / 105000), (-3277847 / 17000000), (8991 / 13600), (-60268313 / 139000000), (4242 / 3475), 1⟩, [2]⟩,
  ⟨⟨(46271 / 105000), (22313 / 50625), (-3277847 / 17000000), (8991 / 13600), (-76185537 / 139000000), (1029 / 695), 1⟩, [3]⟩,
  ⟨⟨(22313 / 50625), (14881 / 33750), (-3277847 / 17000000), (8991 / 13600), (-76185537 / 139000000), (1029 / 695), 1⟩, [4]⟩,
  ⟨⟨(14881 / 33750), (61741 / 140000), (-3277847 / 17000000), (8991 / 13600), (-76185537 / 139000000), (1029 / 695), 1⟩, [5]⟩,
  ⟨⟨(61741 / 140000), (4466 / 10125), (-3277847 / 17000000), (8991 / 13600), (-241808709 / 439000000), (16317 / 10975), 1⟩, [6]⟩,
  ⟨⟨(4466 / 10125), (1297 / 2940), (-3277847 / 17000000), (8991 / 13600), (-241808709 / 439000000), (16317 / 10975), 1⟩, [7]⟩,
  ⟨⟨(1297 / 2940), (44677 / 101250), (-3277847 / 17000000), (8991 / 13600), (-1774257 / 3250000), (38367 / 26000), 1⟩, [8]⟩,
  ⟨⟨(44677 / 101250), (331 / 750), (-3277847 / 17000000), (8991 / 13600), (-1774257 / 3250000), (38367 / 26000), 1⟩, [9]⟩,
  ⟨⟨(331 / 750), (92681 / 210000), (-3277847 / 17000000), (8991 / 13600), (-63611 / 100000), (42 / 25), 1⟩, [10]⟩,
  ⟨⟨(92681 / 210000), (2483 / 5625), (-3277847 / 17000000), (8991 / 13600), (-38092699 / 69500000), (1029 / 695), 1⟩, [11]⟩,
  ⟨⟨(2483 / 5625), (44711 / 101250), (-3277847 / 17000000), (8991 / 13600), (-38092699 / 69500000), (1029 / 695), 1⟩, [12]⟩,
  ⟨⟨(44711 / 101250), (185501 / 420000), (-3277847 / 17000000), (8991 / 13600), (-38092699 / 69500000), (1029 / 695), 1⟩, [13]⟩,
  ⟨⟨(185501 / 420000), (22364 / 50625), (-3277847 / 17000000), (8991 / 13600), (-5259911 / 13900000), (7623 / 6950), 1⟩, [14]⟩,
  ⟨⟨(22364 / 50625), (2983 / 6750), (-3277847 / 17000000), (8991 / 13600), (-5259911 / 13900000), (7623 / 6950), 1⟩, [15]⟩,
  ⟨⟨(2983 / 6750), (221 / 500), (-19299 / 100000), (1323 / 2000), (-5259911 / 13900000), (7623 / 6950), 1⟩, [16]⟩,
  ⟨⟨(221 / 500), (22381 / 50625), (-3660843 / 19000000), (2511 / 3800), (-2321931 / 11000000), (987 / 1375), 1⟩, [17]⟩,
  ⟨⟨(22381 / 50625), (44779 / 101250), (-3277847 / 17000000), (8991 / 13600), (-2321931 / 11000000), (987 / 1375), 1⟩, [18]⟩,
  ⟨⟨(44779 / 101250), (743 / 1680), (-3277847 / 17000000), (8991 / 13600), (-2321931 / 11000000), (987 / 1375), 1⟩, [29, 30, 31, 32, 33]⟩,
  ⟨⟨(743 / 1680), (7466 / 16875), (-3277847 / 17000000), (8991 / 13600), (-2293697 / 11000000), (48951 / 68750), 1⟩, [19]⟩,
  ⟨⟨(7466 / 16875), (44813 / 101250), (-3098663 / 17000000), (8667 / 13600), (-2293697 / 11000000), (48951 / 68750), 1⟩, [20]⟩,
  ⟨⟨(44813 / 101250), (2677 / 6048), (844881 / 17000000), (1539 / 13600), (-2293697 / 11000000), (48951 / 68750), 1⟩, [21]⟩,
  ⟨⟨(2677 / 6048), (4483 / 10125), (844881 / 17000000), (1539 / 13600), (-1153541 / 5500000), (4914 / 6875), 1⟩, [22]⟩,
  ⟨⟨(4483 / 10125), (1661 / 3750), (800051 / 17000000), (81 / 680), (-1153541 / 5500000), (4914 / 6875), 1⟩, [23]⟩,
  ⟨⟨(1661 / 3750), (3349 / 7560), (800051 / 17000000), (81 / 680), (-1153541 / 5500000), (4914 / 6875), 1⟩, [24]⟩,
  ⟨⟨(3349 / 7560), (107179 / 241920), (800051 / 17000000), (81 / 680), (-107303 / 500000), (2268 / 3125), 1⟩, [25]⟩,
  ⟨⟨(107179 / 241920), (397 / 896), (800051 / 17000000), (81 / 680), (-2253487 / 11000000), (24192 / 34375), 1⟩, [26]⟩,
  ⟨⟨(397 / 896), (22432 / 50625), (800051 / 17000000), (81 / 680), (-1153541 / 5500000), (4914 / 6875), 1⟩, [27]⟩,
  ⟨⟨(22432 / 50625), (3829 / 8640), (168983 / 3400000), (1539 / 13600), (-1153541 / 5500000), (4914 / 6875), 1⟩, [28]⟩,
  ⟨⟨(3829 / 8640), (44881 / 101250), (168983 / 3400000), (1539 / 13600), (-1153541 / 5500000), (4914 / 6875), 1⟩, [34]⟩,
  ⟨⟨(44881 / 101250), (4469 / 10080), (400017 / 8500000), (81 / 680), (-1153541 / 5500000), (4914 / 6875), 1⟩, [35]⟩,
  ⟨⟨(4469 / 10080), (7483 / 16875), (400017 / 8500000), (81 / 680), (-1153541 / 5500000), (4914 / 6875), 1⟩, [36]⟩,
  ⟨⟨(7483 / 16875), (8983 / 20250), (211233 / 4250000), (1539 / 13600), (-1153541 / 5500000), (4914 / 6875), 1⟩, [37]⟩,
  ⟨⟨(8983 / 20250), (6709 / 15120), (800017 / 17000000), (81 / 680), (-1153541 / 5500000), (4914 / 6875), 1⟩, [38]⟩,
  ⟨⟨(6709 / 15120), (22466 / 50625), (800017 / 17000000), (81 / 680), (-1153541 / 5500000), (4914 / 6875), 1⟩, [39]⟩,
  ⟨⟨(22466 / 50625), (14983 / 33750), (800017 / 17000000), (81 / 680), (-1153541 / 5500000), (4914 / 6875), 1⟩, [40]⟩,
  ⟨⟨(14983 / 33750), (13429 / 30240), (422483 / 8500000), (1539 / 13600), (-1153541 / 5500000), (4914 / 6875), 1⟩, [41]⟩,
  ⟨⟨(13429 / 30240), (22483 / 50625), (422483 / 8500000), (1539 / 13600), (-1153541 / 5500000), (4914 / 6875), 1⟩, [42]⟩,
  ⟨⟨(22483 / 50625), (44983 / 101250), (4 / 85), (81 / 680), (-1153541 / 5500000), (4914 / 6875), 1⟩, [44]⟩,
  ⟨⟨(44983 / 101250), (4 / 9), (4 / 85), (81 / 680), (-1153541 / 5500000), (4914 / 6875), 1⟩, [43]⟩
]

set_option maxRecDepth 12000 in
theorem fourRSlabs1_ok : fourRSlabs1.all (Slab.okFor (fourArchive1.map CheckedFourStrip.cell)) = true := by
  decide +kernel

set_option maxRecDepth 12000 in
theorem fourArchive1_labels : fourArchive1.all (fun strip => decide (strip.label = 1)) = true := by
  decide +kernel

end Erdos361.Certificates.Row24Signed
