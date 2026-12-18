module

public import Erdos361.Certificates.Row24Signed.X7Checker
import Mathlib.Tactic.IntervalCases

/-! # Donor cuts for the lower packing wedge -/

@[expose] public section

namespace Erdos361.Certificates.Row24Signed

def x7Wedge3Cell : Cell := ⟨(22228 / 50625), (44473 / 101250), (18 / 77), (-24 / 77), (-3277847 / 17000000), (8991 / 13600), 0⟩

def x7Wedge3D1K1G1C0 : X7Evidence := .floor [(0, (2831805 / 1309)), (1, (2833335 / 1309)), (2, 2), (6, 1), (10, (1 / 2))]

def x7Wedge3D1K1G1C1 : X7Evidence := .floor [(0, (2454231 / 1309)), (1, (2455557 / 1309)), (2, (3 / 2)), (6, 1), (11, (1 / 2))]

def x7Wedge3D1K1G1C2 : X7Evidence := .floor [(0, (188787 / 119)), (1, (188889 / 119)), (2, 1), (6, 1), (12, (1 / 2))]

def x7Wedge3D1K1G1C3 : X7Evidence := .floor [(0, (1699083 / 1309)), (1, (1700001 / 1309)), (2, (1 / 2)), (6, 1), (13, (1 / 2))]

def x7Wedge3D1K1G1C4 : X7Evidence := .floor [(0, (188787 / 187)), (1, (188889 / 187)), (6, 1), (14, (1 / 2))]

def x7Wedge3D1K1G1C5 : X7Evidence := .floor [(0, (764634 / 1309)), (1, (765348 / 1309)), (4, (1 / 7)), (6, 1), (15, (3 / 7))]

def x7Wedge3D1K1G1C6 : X7Evidence := .floor [(1, (399935 / 1088136)), (3, (26594500 / 21386673)), (4, (1232510 / 3055239)), (15, (1 / 7)), (16, (6648625 / 42773346))]

def x7Wedge3D1K1G1C7 : X7Evidence := .floor [(1, (30900665 / 91172224)), (3, (1810375 / 1508364)), (4, (6560707 / 13575276)), (16, (1 / 8)), (17, (1810375 / 13575276))]

def x7Wedge3D1K1G1C8 : X7Evidence := .floor [(1, (5045 / 26752)), (3, (65875 / 67716)), (4, (39493 / 67716)), (17, (1 / 9)), (18, (13175 / 135432))]

def x7Wedge3D1K1G1C9 : X7Evidence := .floor [(0, (5 / 11)), (4, (87169 / 111375)), (17, (1931 / 22275)), (18, (272 / 12375))]

def x7Wedge3D1K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge3D1K1G1C0
  | 1 => x7Wedge3D1K1G1C0
  | 2 => x7Wedge3D1K1G1C0
  | 3 => x7Wedge3D1K1G1C1
  | 4 => x7Wedge3D1K1G1C2
  | 5 => x7Wedge3D1K1G1C3
  | 6 => x7Wedge3D1K1G1C4
  | 7 => x7Wedge3D1K1G1C5
  | 8 => x7Wedge3D1K1G1C6
  | 9 => x7Wedge3D1K1G1C7
  | 10 => x7Wedge3D1K1G1C8
  | 11 => x7Wedge3D1K1G1C9
  | _ => .floor []

def x7Wedge3D1K2G1C0 : X7Evidence := .floor [(1, (151875 / 397439)), (2, 1), (4, (168922 / 397439)), (6, (208652 / 397439)), (10, (19865 / 794878))]

def x7Wedge3D1K2G1C1 : X7Evidence := .floor [(0, (1480568 / 3927)), (1, (1482421 / 3927)), (2, (5 / 6)), (6, (2 / 3)), (11, (1 / 6))]

def x7Wedge3D1K2G1C2 : X7Evidence := .floor [(0, (64882 / 231)), (1, (64979 / 231)), (2, (2 / 3)), (6, (2 / 3)), (12, (1 / 6))]

def x7Wedge3D1K2G1C3 : X7Evidence := .floor [(0, (725420 / 3927)), (1, (726865 / 3927)), (2, (1 / 2)), (6, (2 / 3)), (13, (1 / 6))]

def x7Wedge3D1K2G1C4 : X7Evidence := .floor [(0, (347846 / 3927)), (1, (349087 / 3927)), (2, (1 / 3)), (6, (2 / 3)), (14, (1 / 6))]

def x7Wedge3D1K2G1C5 : X7Evidence := .floor [(1, (1029395 / 11851312)), (3, (262750 / 320841)), (4, (678622 / 5882085)), (14, (2771387 / 35292510)), (15, (876727 / 17646255))]

def x7Wedge3D1K2G1C6 : X7Evidence := .floor [(0, (28337360 / 168775541)), (3, (348676000 / 804165813)), (4, (80620729 / 268055271)), (14, (50344691 / 1608331626)), (15, (28234561 / 804165813))]

def x7Wedge3D1K2G1C7 : X7Evidence := .floor [(0, (28337360 / 168775541)), (3, (348676000 / 804165813)), (4, (80620729 / 268055271)), (14, (50344691 / 1608331626)), (15, (28234561 / 804165813))]

def x7Wedge3D1K2G1 : ℕ → X7Evidence
  | 0 => x7Wedge3D1K2G1C0
  | 1 => x7Wedge3D1K2G1C0
  | 2 => x7Wedge3D1K2G1C0
  | 3 => x7Wedge3D1K2G1C0
  | 4 => x7Wedge3D1K2G1C0
  | 5 => x7Wedge3D1K2G1C1
  | 6 => x7Wedge3D1K2G1C2
  | 7 => x7Wedge3D1K2G1C3
  | 8 => x7Wedge3D1K2G1C4
  | 9 => x7Wedge3D1K2G1C5
  | 10 => x7Wedge3D1K2G1C6
  | 11 => x7Wedge3D1K2G1C7
  | _ => .floor []

def x7Wedge3D1K3G1C0 : X7Evidence := .floor [(1, (16875 / 614426)), (2, (225785 / 614426)), (4, (81428 / 307213)), (6, (225785 / 614426)), (10, (62929 / 3686556))]

def x7Wedge3D1K3G1C1 : X7Evidence := .floor [(1, (16875 / 425639)), (2, (914207 / 2553834)), (4, (99927 / 425639)), (6, (162856 / 425639)), (11, (62929 / 2553834))]

def x7Wedge3D1K3G1C2 : X7Evidence := .floor [(1, (16875 / 236852)), (2, (1 / 3)), (4, (18499 / 118426)), (6, (99927 / 236852)), (12, (62929 / 1421112))]

def x7Wedge3D1K3G1C3 : X7Evidence := .floor [(0, (60 / 711161)), (3, (6988000 / 10165419)), (4, (611 / 10165419)), (12, (1270601 / 20330838)), (13, (70555 / 3388473))]

def x7Wedge3D1K3G1C4 : X7Evidence := .floor [(0, (2147245 / 25091847)), (3, (200176000 / 358665813)), (4, (41686187 / 358665813)), (12, (16715626 / 358665813)), (13, (917215 / 119555271))]

def x7Wedge3D1K3G1C5 : X7Evidence := .floor [(0, (2147245 / 25091847)), (3, (200176000 / 358665813)), (4, (41686187 / 358665813)), (12, (16715626 / 358665813)), (13, (917215 / 119555271))]

def x7Wedge3D1K3G1 : ℕ → X7Evidence
  | 0 => x7Wedge3D1K3G1C0
  | 1 => x7Wedge3D1K3G1C0
  | 2 => x7Wedge3D1K3G1C0
  | 3 => x7Wedge3D1K3G1C0
  | 4 => x7Wedge3D1K3G1C0
  | 5 => x7Wedge3D1K3G1C0
  | 6 => x7Wedge3D1K3G1C0
  | 7 => x7Wedge3D1K3G1C1
  | 8 => x7Wedge3D1K3G1C2
  | 9 => x7Wedge3D1K3G1C3
  | 10 => x7Wedge3D1K3G1C4
  | 11 => x7Wedge3D1K3G1C5
  | _ => .floor []

def x7Wedge3D1K4G1C0 : X7Evidence := .floor [(0, (50625 / 366092)), (2, (5712 / 91523)), (4, (62963 / 366092)), (6, (108659 / 366092)), (10, (1428 / 91523))]

def x7Wedge3D1K4G1C1 : X7Evidence := .floor [(0, (1843317 / 23053756)), (3, (2937600 / 5763439)), (4, (867439 / 23053756)), (6, (867439 / 23053756)), (10, (244800 / 5763439))]

def x7Wedge3D1K4G1C2 : X7Evidence := .floor [(0, (1843317 / 23053756)), (3, (2937600 / 5763439)), (4, (867439 / 23053756)), (6, (867439 / 23053756)), (10, (244800 / 5763439))]

def x7Wedge3D1K4G1C3 : X7Evidence := .floor [(0, (1843317 / 23053756)), (3, (2937600 / 5763439)), (4, (867439 / 23053756)), (6, (867439 / 23053756)), (10, (244800 / 5763439))]

def x7Wedge3D1K4G1 : ℕ → X7Evidence
  | 0 => x7Wedge3D1K4G1C0
  | 1 => x7Wedge3D1K4G1C0
  | 2 => x7Wedge3D1K4G1C0
  | 3 => x7Wedge3D1K4G1C0
  | 4 => x7Wedge3D1K4G1C0
  | 5 => x7Wedge3D1K4G1C0
  | 6 => x7Wedge3D1K4G1C0
  | 7 => x7Wedge3D1K4G1C0
  | 8 => x7Wedge3D1K4G1C0
  | 9 => x7Wedge3D1K4G1C1
  | 10 => x7Wedge3D1K4G1C2
  | 11 => x7Wedge3D1K4G1C3
  | _ => .floor []

def x7Wedge3D1K5G1C0 : X7Evidence := .floor [(0, (192641 / 23375)), (1, (6073013 / 748000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge3D1K5G1C1 : X7Evidence := .floor [(0, (192641 / 23375)), (1, (6073013 / 748000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge3D1K5G1 : ℕ → X7Evidence
  | 0 => x7Wedge3D1K5G1C0
  | 1 => x7Wedge3D1K5G1C0
  | 2 => x7Wedge3D1K5G1C0
  | 3 => x7Wedge3D1K5G1C0
  | 4 => x7Wedge3D1K5G1C0
  | 5 => x7Wedge3D1K5G1C0
  | 6 => x7Wedge3D1K5G1C0
  | 7 => x7Wedge3D1K5G1C0
  | 8 => x7Wedge3D1K5G1C0
  | 9 => x7Wedge3D1K5G1C0
  | 10 => x7Wedge3D1K5G1C0
  | 11 => x7Wedge3D1K5G1C1
  | _ => .floor []

def x7Wedge3D2K1G2C0 : X7Evidence := .floor [(0, (1462231 / 1309)), (1, (2924989 / 2618)), (2, (1 / 2)), (6, (1 / 2)), (10, (1 / 4))]

def x7Wedge3D2K1G2C1 : X7Evidence := .floor [(0, (1273444 / 1309)), (1, (2547211 / 2618)), (2, (1 / 4)), (6, (1 / 2)), (11, (1 / 4))]

def x7Wedge3D2K1G2C2 : X7Evidence := .floor [(0, (154951 / 187)), (1, (309919 / 374)), (6, (1 / 2)), (12, (1 / 4))]

def x7Wedge3D2K1G2C3 : X7Evidence := .floor [(0, (198527 / 374)), (1, (99272 / 187)), (4, (1 / 10)), (6, (1 / 2)), (13, (1 / 5))]

def x7Wedge3D2K1G2C4 : X7Evidence := .floor [(0, (124277 / 374)), (1, (62147 / 187)), (4, (1 / 6)), (6, (1 / 2)), (14, (1 / 6))]

def x7Wedge3D2K1G2C5 : X7Evidence := .floor [(0, (498689 / 2618)), (1, (249404 / 1309)), (4, (3 / 14)), (6, (1 / 2)), (15, (1 / 7))]

def x7Wedge3D2K1G2C6 : X7Evidence := .floor [(1, (1326355 / 8705088)), (3, (39267125 / 42773346)), (4, (771863 / 3055239)), (15, (1 / 14)), (16, (4470113 / 85546692))]

def x7Wedge3D2K1G2C7 : X7Evidence := .floor [(0, (11795 / 183838952)), (3, (8363500 / 12165813)), (4, (291987455 / 875938536)), (16, (1 / 16)), (17, (4561187 / 218984634))]

def x7Wedge3D2K1G2C8 : X7Evidence := .floor [(0, (37099 / 299200)), (3, (1 / 2)), (4, (338686187 / 891000000)), (16, (7813813 / 198000000)), (17, (4561187 / 222750000))]

def x7Wedge3D2K1G2C9 : X7Evidence := .floor [(0, (37099 / 299200)), (3, (1 / 2)), (4, (338686187 / 891000000)), (16, (7813813 / 198000000)), (17, (4561187 / 222750000))]

def x7Wedge3D2K1G2 : ℕ → X7Evidence
  | 0 => x7Wedge3D2K1G2C0
  | 1 => x7Wedge3D2K1G2C0
  | 2 => x7Wedge3D2K1G2C0
  | 3 => x7Wedge3D2K1G2C1
  | 4 => x7Wedge3D2K1G2C2
  | 5 => x7Wedge3D2K1G2C3
  | 6 => x7Wedge3D2K1G2C4
  | 7 => x7Wedge3D2K1G2C5
  | 8 => x7Wedge3D2K1G2C6
  | 9 => x7Wedge3D2K1G2C7
  | 10 => x7Wedge3D2K1G2C8
  | 11 => x7Wedge3D2K1G2C9
  | _ => .floor []

def x7Wedge3D2K1G1C0 : X7Evidence := .floor [(0, (1462231 / 1309)), (1, (2924989 / 2618)), (2, (1 / 2)), (6, (1 / 2)), (10, (1 / 4))]

def x7Wedge3D2K1G1C1 : X7Evidence := .floor [(0, (154951 / 187)), (1, (309919 / 374)), (6, (1 / 2)), (11, (1 / 4))]

def x7Wedge3D2K1G1C2 : X7Evidence := .floor [(0, (124277 / 374)), (1, (62147 / 187)), (4, (1 / 6)), (6, (1 / 2)), (12, (1 / 6))]

def x7Wedge3D2K1G1C3 : X7Evidence := .floor [(0, (62929 / 748)), (1, (62963 / 748)), (4, (1 / 4)), (6, (1 / 2)), (13, (1 / 8))]

def x7Wedge3D2K1G1C4 : X7Evidence := .floor [(1, (2059745 / 3638272)), (3, (836375 / 541728)), (4, (450229 / 2708640)), (13, (1 / 16)), (14, (565511 / 5417280))]

def x7Wedge3D2K1G1C5 : X7Evidence := .floor [(0, (37099 / 299200)), (3, (1 / 2)), (4, (338686187 / 891000000)), (13, (17713813 / 356400000)), (14, (4561187 / 445500000))]

def x7Wedge3D2K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge3D2K1G1C0
  | 1 => x7Wedge3D2K1G1C0
  | 2 => x7Wedge3D2K1G1C0
  | 3 => x7Wedge3D2K1G1C1
  | 4 => x7Wedge3D2K1G1C1
  | 5 => x7Wedge3D2K1G1C2
  | 6 => x7Wedge3D2K1G1C2
  | 7 => x7Wedge3D2K1G1C3
  | 8 => x7Wedge3D2K1G1C3
  | 9 => x7Wedge3D2K1G1C4
  | 10 => x7Wedge3D2K1G1C4
  | 11 => x7Wedge3D2K1G1C5
  | _ => .floor []

def x7Wedge3D2K2G2C0 : X7Evidence := .floor [(0, (253125 / 1249468)), (4, (305023 / 1249468)), (6, (314815 / 1249468)), (10, (612 / 312367))]

def x7Wedge3D2K2G2C1 : X7Evidence := .floor [(0, (331364439 / 1651812052)), (3, (979200 / 412953013)), (4, (401202613 / 1651812052)), (6, (416869813 / 1651812052)), (11, (979200 / 412953013))]

def x7Wedge3D2K2G2C2 : X7Evidence := .floor [(0, (11714949 / 59294332)), (3, (979200 / 163059413)), (4, (157184213 / 652237652)), (6, (165017813 / 652237652)), (12, (489600 / 163059413))]

def x7Wedge3D2K2G2C3 : X7Evidence := .floor [(0, (184093317 / 957138556)), (3, (172800 / 14075567)), (4, (13384367 / 56302268)), (6, (14305967 / 56302268)), (13, (57600 / 14075567))]

def x7Wedge3D2K2G2C4 : X7Evidence := .floor [(0, (27614439 / 152450452)), (3, (979200 / 38112613)), (4, (35175013 / 152450452)), (6, (39091813 / 152450452)), (14, (244800 / 38112613))]

def x7Wedge3D2K2G2C5 : X7Evidence := .floor [(0, (3314439 / 22161172)), (3, (979200 / 5540293)), (4, (4952773 / 22161172)), (6, (4169413 / 22161172)), (14, (48960 / 5540293))]

def x7Wedge3D2K2G2C6 : X7Evidence := .floor [(0, (3314439 / 22161172)), (3, (979200 / 5540293)), (4, (4952773 / 22161172)), (6, (4169413 / 22161172)), (14, (48960 / 5540293))]

def x7Wedge3D2K2G2C7 : X7Evidence := .floor [(0, (3314439 / 22161172)), (3, (979200 / 5540293)), (4, (4952773 / 22161172)), (6, (4169413 / 22161172)), (14, (48960 / 5540293))]

def x7Wedge3D2K2G2 : ℕ → X7Evidence
  | 0 => x7Wedge3D2K2G2C0
  | 1 => x7Wedge3D2K2G2C0
  | 2 => x7Wedge3D2K2G2C0
  | 3 => x7Wedge3D2K2G2C0
  | 4 => x7Wedge3D2K2G2C0
  | 5 => x7Wedge3D2K2G2C1
  | 6 => x7Wedge3D2K2G2C2
  | 7 => x7Wedge3D2K2G2C3
  | 8 => x7Wedge3D2K2G2C4
  | 9 => x7Wedge3D2K2G2C5
  | 10 => x7Wedge3D2K2G2C6
  | 11 => x7Wedge3D2K2G2C7
  | _ => .floor []

def x7Wedge3D2K2G1C0 : X7Evidence := .floor [(0, (253125 / 1249468)), (4, (305023 / 1249468)), (6, (314815 / 1249468)), (10, (612 / 312367))]

def x7Wedge3D2K2G1C1 : X7Evidence := .floor [(0, (11714949 / 59294332)), (3, (979200 / 163059413)), (4, (157184213 / 652237652)), (6, (165017813 / 652237652)), (11, (489600 / 163059413))]

def x7Wedge3D2K2G1C2 : X7Evidence := .floor [(0, (27614439 / 152450452)), (3, (979200 / 38112613)), (4, (35175013 / 152450452)), (6, (39091813 / 152450452)), (12, (244800 / 38112613))]

def x7Wedge3D2K2G1C3 : X7Evidence := .floor [(0, (3314439 / 22161172)), (3, (979200 / 5540293)), (4, (4952773 / 22161172)), (6, (4169413 / 22161172)), (12, (48960 / 5540293))]

def x7Wedge3D2K2G1C4 : X7Evidence := .floor [(0, (3314439 / 22161172)), (3, (979200 / 5540293)), (4, (4952773 / 22161172)), (6, (4169413 / 22161172)), (12, (48960 / 5540293))]

def x7Wedge3D2K2G1 : ℕ → X7Evidence
  | 0 => x7Wedge3D2K2G1C0
  | 1 => x7Wedge3D2K2G1C0
  | 2 => x7Wedge3D2K2G1C0
  | 3 => x7Wedge3D2K2G1C0
  | 4 => x7Wedge3D2K2G1C0
  | 5 => x7Wedge3D2K2G1C1
  | 6 => x7Wedge3D2K2G1C1
  | 7 => x7Wedge3D2K2G1C2
  | 8 => x7Wedge3D2K2G1C2
  | 9 => x7Wedge3D2K2G1C3
  | 10 => x7Wedge3D2K2G1C3
  | 11 => x7Wedge3D2K2G1C4
  | _ => .floor []

def x7Wedge3D3K1G3C0 : X7Evidence := .floor [(0, (431017 / 561)), (1, (430949 / 561)), (6, (1 / 3)), (10, (1 / 6))]

def x7Wedge3D3K1G3C1 : X7Evidence := .floor [(0, (245392 / 561)), (1, (245324 / 561)), (4, (1 / 9)), (6, (1 / 3)), (11, (1 / 9))]

def x7Wedge3D3K1G3C2 : X7Evidence := .floor [(0, (305159 / 1122)), (1, (305023 / 1122)), (4, (1 / 6)), (6, (1 / 3)), (12, (1 / 12))]

def x7Wedge3D3K1G3C3 : X7Evidence := .floor [(0, (96892 / 561)), (1, (96824 / 561)), (4, (1 / 5)), (6, (1 / 3)), (13, (1 / 15))]

def x7Wedge3D3K1G3C4 : X7Evidence := .floor [(0, (59767 / 561)), (1, (59699 / 561)), (4, (2 / 9)), (6, (1 / 3)), (14, (1 / 18))]

def x7Wedge3D3K1G3C5 : X7Evidence := .floor [(0, (232744 / 3927)), (1, (232268 / 3927)), (4, (5 / 21)), (6, (1 / 3)), (15, (1 / 21))]

def x7Wedge3D3K1G3C6 : X7Evidence := .floor [(1, (175495 / 2176272)), (3, (17313250 / 21386673)), (4, (618314 / 3055239)), (15, (1 / 21)), (16, (763867 / 42773346))]

def x7Wedge3D3K1G3C7 : X7Evidence := .floor [(0, (1033 / 74800)), (3, (2 / 3)), (4, (54782729 / 222750000)), (15, (904771 / 55687500)), (16, (12229103 / 445500000))]

def x7Wedge3D3K1G3C8 : X7Evidence := .floor [(0, (1033 / 74800)), (3, (2 / 3)), (4, (54782729 / 222750000)), (15, (904771 / 55687500)), (16, (12229103 / 445500000))]

def x7Wedge3D3K1G3C9 : X7Evidence := .floor [(0, (1033 / 74800)), (3, (2 / 3)), (4, (54782729 / 222750000)), (15, (904771 / 55687500)), (16, (12229103 / 445500000))]

def x7Wedge3D3K1G3 : ℕ → X7Evidence
  | 0 => x7Wedge3D3K1G3C0
  | 1 => x7Wedge3D3K1G3C0
  | 2 => x7Wedge3D3K1G3C0
  | 3 => x7Wedge3D3K1G3C1
  | 4 => x7Wedge3D3K1G3C2
  | 5 => x7Wedge3D3K1G3C3
  | 6 => x7Wedge3D3K1G3C4
  | 7 => x7Wedge3D3K1G3C5
  | 8 => x7Wedge3D3K1G3C6
  | 9 => x7Wedge3D3K1G3C7
  | 10 => x7Wedge3D3K1G3C8
  | 11 => x7Wedge3D3K1G3C9
  | _ => .floor []

def x7Wedge3D3K1G1C0 : X7Evidence := .floor [(0, (245392 / 561)), (1, (245324 / 561)), (4, (1 / 9)), (6, (1 / 3)), (10, (1 / 9))]

def x7Wedge3D3K1G1C1 : X7Evidence := .floor [(0, (59767 / 561)), (1, (59699 / 561)), (4, (2 / 9)), (6, (1 / 3)), (11, (1 / 18))]

def x7Wedge3D3K1G1C2 : X7Evidence := .floor [(0, (363676 / 4055271)), (3, (1740800 / 36497439)), (4, (81679091 / 328476951)), (6, (1 / 3)), (12, (13906613 / 328476951))]

def x7Wedge3D3K1G1C3 : X7Evidence := .floor [(0, (6273411 / 31710239)), (3, (10009600 / 95130717)), (4, (257578925 / 856176453)), (6, (5934542 / 31710239)), (12, (13906613 / 856176453))]

def x7Wedge3D3K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge3D3K1G1C0
  | 1 => x7Wedge3D3K1G1C0
  | 2 => x7Wedge3D3K1G1C0
  | 3 => x7Wedge3D3K1G1C0
  | 4 => x7Wedge3D3K1G1C1
  | 5 => x7Wedge3D3K1G1C1
  | 6 => x7Wedge3D3K1G1C1
  | 7 => x7Wedge3D3K1G1C2
  | 8 => x7Wedge3D3K1G1C2
  | 9 => x7Wedge3D3K1G1C2
  | 10 => x7Wedge3D3K1G1C3
  | 11 => x7Wedge3D3K1G1C3
  | _ => .floor []

def x7Wedge3D4K1G4C0 : X7Evidence := .floor [(0, (132997 / 655996)), (3, (6400 / 2344221)), (4, (2318621 / 9376884)), (6, (1 / 4)), (10, (3200 / 2344221))]

def x7Wedge3D4K1G4C1 : X7Evidence := .floor [(0, (6272757 / 31135676)), (3, (108800 / 23351757)), (4, (69184871 / 280221084)), (6, (1 / 4)), (11, (108800 / 70055271))]

def x7Wedge3D4K1G4C2 : X7Evidence := .floor [(0, (1340919 / 6711892)), (3, (108800 / 15101757)), (4, (14884157 / 60407028)), (6, (1 / 4)), (12, (27200 / 15101757))]

def x7Wedge3D4K1G4C3 : X7Evidence := .floor [(0, (296973 / 1503964)), (3, (108800 / 10151757)), (4, (9977677 / 40607028)), (6, (1 / 4)), (13, (21760 / 10151757))]

def x7Wedge3D4K1G4C4 : X7Evidence := .floor [(0, (1772757 / 9135676)), (3, (108800 / 6851757)), (4, (20120071 / 82221084)), (6, (1 / 4)), (14, (54400 / 20555271))]

def x7Wedge3D4K1G4C5 : X7Evidence := .floor [(0, (2636433 / 13983244)), (3, (761600 / 31462299)), (4, (30591899 / 125849196)), (6, (1 / 4)), (15, (108800 / 31462299))]

def x7Wedge3D4K1G4C6 : X7Evidence := .floor [(1, (779585 / 17410176)), (3, (64612375 / 85546692)), (4, (1083079 / 6110478)), (15, (1 / 28)), (16, (113089 / 171093384))]

def x7Wedge3D4K1G4C7 : X7Evidence := .floor [(1, (24703 / 598400)), (3, (3 / 4)), (4, (2490088 / 13921875)), (15, (1924217 / 55687500)), (16, (113089 / 111375000))]

def x7Wedge3D4K1G4C8 : X7Evidence := .floor [(1, (24703 / 598400)), (3, (3 / 4)), (4, (2490088 / 13921875)), (15, (1924217 / 55687500)), (16, (113089 / 111375000))]

def x7Wedge3D4K1G4C9 : X7Evidence := .floor [(1, (24703 / 598400)), (3, (3 / 4)), (4, (2490088 / 13921875)), (15, (1924217 / 55687500)), (16, (113089 / 111375000))]

def x7Wedge3D4K1G4 : ℕ → X7Evidence
  | 0 => x7Wedge3D4K1G4C0
  | 1 => x7Wedge3D4K1G4C0
  | 2 => x7Wedge3D4K1G4C0
  | 3 => x7Wedge3D4K1G4C1
  | 4 => x7Wedge3D4K1G4C2
  | 5 => x7Wedge3D4K1G4C3
  | 6 => x7Wedge3D4K1G4C4
  | 7 => x7Wedge3D4K1G4C5
  | 8 => x7Wedge3D4K1G4C6
  | 9 => x7Wedge3D4K1G4C7
  | 10 => x7Wedge3D4K1G4C8
  | 11 => x7Wedge3D4K1G4C9
  | _ => .floor []

def x7Wedge3D4K1G1C0 : X7Evidence := .floor [(0, (1340919 / 6711892)), (3, (108800 / 15101757)), (4, (14884157 / 60407028)), (6, (1 / 4)), (10, (27200 / 15101757))]

def x7Wedge3D4K1G1C1 : X7Evidence := .floor [(0, (6543 / 36724)), (3, (108800 / 2726757)), (4, (2617957 / 10907028)), (6, (1 / 4)), (11, (13600 / 2726757))]

def x7Wedge3D4K1G1C2 : X7Evidence := .floor [(0, (11968317 / 77340956)), (3, (172800 / 1137367)), (4, (1079767 / 4549468)), (6, (906967 / 4549468)), (11, (7200 / 1137367))]

def x7Wedge3D4K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge3D4K1G1C0
  | 1 => x7Wedge3D4K1G1C0
  | 2 => x7Wedge3D4K1G1C0
  | 3 => x7Wedge3D4K1G1C0
  | 4 => x7Wedge3D4K1G1C0
  | 5 => x7Wedge3D4K1G1C1
  | 6 => x7Wedge3D4K1G1C1
  | 7 => x7Wedge3D4K1G1C1
  | 8 => x7Wedge3D4K1G1C1
  | 9 => x7Wedge3D4K1G1C2
  | 10 => x7Wedge3D4K1G1C2
  | 11 => x7Wedge3D4K1G1C2
  | _ => .floor []

def x7Wedge3D4K1G2C0 : X7Evidence := .floor [(0, (132997 / 655996)), (3, (6400 / 2344221)), (4, (2318621 / 9376884)), (6, (1 / 4)), (10, (3200 / 2344221))]

def x7Wedge3D4K1G2C1 : X7Evidence := .floor [(0, (1340919 / 6711892)), (3, (108800 / 15101757)), (4, (14884157 / 60407028)), (6, (1 / 4)), (11, (27200 / 15101757))]

def x7Wedge3D4K1G2C2 : X7Evidence := .floor [(0, (1772757 / 9135676)), (3, (108800 / 6851757)), (4, (20120071 / 82221084)), (6, (1 / 4)), (12, (54400 / 20555271))]

def x7Wedge3D4K1G2C3 : X7Evidence := .floor [(0, (6543 / 36724)), (3, (108800 / 2726757)), (4, (2617957 / 10907028)), (6, (1 / 4)), (13, (13600 / 2726757))]

def x7Wedge3D4K1G2C4 : X7Evidence := .floor [(0, (11968317 / 77340956)), (3, (172800 / 1137367)), (4, (1079767 / 4549468)), (6, (906967 / 4549468)), (13, (7200 / 1137367))]

def x7Wedge3D4K1G2C5 : X7Evidence := .floor [(0, (11968317 / 77340956)), (3, (172800 / 1137367)), (4, (1079767 / 4549468)), (6, (906967 / 4549468)), (13, (7200 / 1137367))]

def x7Wedge3D4K1G2 : ℕ → X7Evidence
  | 0 => x7Wedge3D4K1G2C0
  | 1 => x7Wedge3D4K1G2C0
  | 2 => x7Wedge3D4K1G2C0
  | 3 => x7Wedge3D4K1G2C1
  | 4 => x7Wedge3D4K1G2C1
  | 5 => x7Wedge3D4K1G2C2
  | 6 => x7Wedge3D4K1G2C2
  | 7 => x7Wedge3D4K1G2C3
  | 8 => x7Wedge3D4K1G2C3
  | 9 => x7Wedge3D4K1G2C4
  | 10 => x7Wedge3D4K1G2C4
  | 11 => x7Wedge3D4K1G2C5
  | _ => .floor []

def x7Wedge3D5K1G5C0 : X7Evidence := .floor [(0, (192641 / 23375)), (1, (6073013 / 748000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge3D5K1G5C1 : X7Evidence := .floor [(0, (192641 / 23375)), (1, (6073013 / 748000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge3D5K1G5C2 : X7Evidence := .floor [(0, (192641 / 23375)), (1, (6073013 / 748000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge3D5K1G5C3 : X7Evidence := .floor [(0, (192641 / 23375)), (1, (6073013 / 748000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge3D5K1G5C4 : X7Evidence := .floor [(0, (192641 / 23375)), (1, (6073013 / 748000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge3D5K1G5C5 : X7Evidence := .floor [(0, (192641 / 23375)), (1, (6073013 / 748000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge3D5K1G5C6 : X7Evidence := .floor [(0, (192641 / 23375)), (1, (6073013 / 748000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge3D5K1G5C7 : X7Evidence := .floor [(0, (192641 / 23375)), (1, (6073013 / 748000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge3D5K1G5C8 : X7Evidence := .floor [(0, (192641 / 23375)), (1, (6073013 / 748000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge3D5K1G5C9 : X7Evidence := .floor [(0, (192641 / 23375)), (1, (6073013 / 748000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge3D5K1G5 : ℕ → X7Evidence
  | 0 => x7Wedge3D5K1G5C0
  | 1 => x7Wedge3D5K1G5C0
  | 2 => x7Wedge3D5K1G5C0
  | 3 => x7Wedge3D5K1G5C1
  | 4 => x7Wedge3D5K1G5C2
  | 5 => x7Wedge3D5K1G5C3
  | 6 => x7Wedge3D5K1G5C4
  | 7 => x7Wedge3D5K1G5C5
  | 8 => x7Wedge3D5K1G5C6
  | 9 => x7Wedge3D5K1G5C7
  | 10 => x7Wedge3D5K1G5C8
  | 11 => x7Wedge3D5K1G5C9
  | _ => .floor []

def x7Wedge3D5K1G1C0 : X7Evidence := .floor [(0, (192641 / 23375)), (1, (6073013 / 748000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge3D5K1G1C1 : X7Evidence := .floor [(0, (192641 / 23375)), (1, (6073013 / 748000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge3D5K1G1C2 : X7Evidence := .floor [(0, (192641 / 23375)), (1, (6073013 / 748000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge3D5K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge3D5K1G1C0
  | 1 => x7Wedge3D5K1G1C0
  | 2 => x7Wedge3D5K1G1C0
  | 3 => x7Wedge3D5K1G1C0
  | 4 => x7Wedge3D5K1G1C0
  | 5 => x7Wedge3D5K1G1C0
  | 6 => x7Wedge3D5K1G1C1
  | 7 => x7Wedge3D5K1G1C1
  | 8 => x7Wedge3D5K1G1C1
  | 9 => x7Wedge3D5K1G1C1
  | 10 => x7Wedge3D5K1G1C1
  | 11 => x7Wedge3D5K1G1C2
  | _ => .floor []

def x7Wedge3Cases : X7Type → ℕ → X7Evidence
  | ⟨1, 1, 0⟩ => x7Wedge3D1K1G1
  | ⟨1, 2, 0⟩ => x7Wedge3D1K2G1
  | ⟨1, 3, 0⟩ => x7Wedge3D1K3G1
  | ⟨1, 4, 0⟩ => x7Wedge3D1K4G1
  | ⟨1, 5, 0⟩ => x7Wedge3D1K5G1
  | ⟨2, 1, 0⟩ => x7Wedge3D2K1G2
  | ⟨2, 1, 1⟩ => x7Wedge3D2K1G1
  | ⟨2, 2, 0⟩ => x7Wedge3D2K2G2
  | ⟨2, 2, 1⟩ => x7Wedge3D2K2G1
  | ⟨3, 1, 0⟩ => x7Wedge3D3K1G3
  | ⟨3, 1, 1⟩ => x7Wedge3D3K1G1
  | ⟨3, 1, 2⟩ => x7Wedge3D3K1G1
  | ⟨4, 1, 0⟩ => x7Wedge3D4K1G4
  | ⟨4, 1, 1⟩ => x7Wedge3D4K1G1
  | ⟨4, 1, 2⟩ => x7Wedge3D4K1G2
  | ⟨4, 1, 3⟩ => x7Wedge3D4K1G1
  | ⟨5, 1, 0⟩ => x7Wedge3D5K1G5
  | ⟨5, 1, 1⟩ => x7Wedge3D5K1G1
  | ⟨5, 1, 2⟩ => x7Wedge3D5K1G1
  | ⟨5, 1, 3⟩ => x7Wedge3D5K1G1
  | ⟨5, 1, 4⟩ => x7Wedge3D5K1G1
  | _ => fun _ => .floor []

theorem x7Wedge3Cases_ok : ∀ ty ∈ x7Types, ∀ q ≤ 11,
    (x7Wedge3Cases ty q).ok x7Wedge3Cell ty q = true := by
  intro ty hty q hq
  simp only [x7Types, List.mem_cons, List.not_mem_nil, or_false] at hty
  rcases hty with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> interval_cases q <;> decide +kernel

def x7Wedge3Strip : X7Strip x7Types := ⟨x7Wedge3Cell, x7Wedge3Cases, x7Wedge3Cases_ok⟩

end Erdos361.Certificates.Row24Signed
