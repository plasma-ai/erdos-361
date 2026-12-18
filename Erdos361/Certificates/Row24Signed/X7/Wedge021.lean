module

public import Erdos361.Certificates.Row24Signed.X7Checker
import Mathlib.Tactic.IntervalCases

/-! # Donor cuts for the lower packing wedge -/

@[expose] public section

namespace Erdos361.Certificates.Row24Signed

def x7Wedge21Cell : Cell := ⟨(221 / 500), (22381 / 50625), (-1 / 8), (1 / 2), (-3660843 / 19000000), (2511 / 3800), 0⟩

def x7Wedge21D1K1G1C0 : X7Evidence := .floor [(0, (801995 / 209)), (1, (72900 / 19)), (2, 2), (6, 1), (10, (1 / 2))]

def x7Wedge21D1K1G1C1 : X7Evidence := .floor [(0, (2780091 / 836)), (1, (63180 / 19)), (2, (3 / 2)), (6, 1), (11, (1 / 2))]

def x7Wedge21D1K1G1C2 : X7Evidence := .floor [(0, (1176101 / 418)), (1, (53460 / 19)), (2, 1), (6, 1), (12, (1 / 2))]

def x7Wedge21D1K1G1C3 : X7Evidence := .floor [(0, (1924313 / 836)), (1, (43740 / 19)), (2, (1 / 2)), (6, 1), (13, (1 / 2))]

def x7Wedge21D1K1G1C4 : X7Evidence := .floor [(0, (374106 / 209)), (1, (34020 / 19)), (6, 1), (14, (1 / 2))]

def x7Wedge21D1K1G1C5 : X7Evidence := .floor [(0, (1504992 / 1463)), (1, (136890 / 133)), (4, (1 / 7)), (6, 1), (15, (3 / 7))]

def x7Wedge21D1K1G1C6 : X7Evidence := .floor [(1, (2947099 / 7474467)), (3, (40932800 / 31864833)), (4, (12527395 / 31864833)), (15, (1 / 7)), (16, (5116600 / 31864833))]

def x7Wedge21D1K1G1C7 : X7Evidence := .floor [(1, (1725038 / 4385029)), (3, (2665400 / 2077119)), (4, (34759013 / 74776284)), (16, (1 / 8)), (17, (2665400 / 18694071))]

def x7Wedge21D1K1G1C8 : X7Evidence := .floor [(1, (19157 / 22781)), (3, (190400 / 97119)), (4, (37457 / 97119)), (17, (1 / 9)), (18, (19040 / 97119))]

def x7Wedge21D1K1G1C9 : X7Evidence := .floor [(0, (5 / 11)), (4, (39 / 50)), (17, (1 / 10)), (18, (1 / 100))]

def x7Wedge21D1K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge21D1K1G1C0
  | 1 => x7Wedge21D1K1G1C0
  | 2 => x7Wedge21D1K1G1C0
  | 3 => x7Wedge21D1K1G1C1
  | 4 => x7Wedge21D1K1G1C2
  | 5 => x7Wedge21D1K1G1C3
  | 6 => x7Wedge21D1K1G1C4
  | 7 => x7Wedge21D1K1G1C5
  | 8 => x7Wedge21D1K1G1C6
  | 9 => x7Wedge21D1K1G1C7
  | 10 => x7Wedge21D1K1G1C8
  | 11 => x7Wedge21D1K1G1C9
  | _ => .floor []

def x7Wedge21D1K2G1C0 : X7Evidence := .floor [(0, (875 / 2046)), (2, 1), (4, (13 / 31)), (6, (49 / 93)), (10, (5 / 186))]

def x7Wedge21D1K2G1C1 : X7Evidence := .floor [(0, (552591 / 836)), (1, (12555 / 19)), (2, (5 / 6)), (6, (2 / 3)), (11, (1 / 6))]

def x7Wedge21D1K2G1C2 : X7Evidence := .floor [(0, (307471 / 627)), (1, (9315 / 19)), (2, (2 / 3)), (6, (2 / 3)), (12, (1 / 6))]

def x7Wedge21D1K2G1C3 : X7Evidence := .floor [(0, (801995 / 2508)), (1, (6075 / 19)), (2, (1 / 2)), (6, (2 / 3)), (13, (1 / 6))]

def x7Wedge21D1K2G1C4 : X7Evidence := .floor [(0, (62351 / 418)), (1, (2835 / 19)), (2, (1 / 3)), (6, (2 / 3)), (14, (1 / 6))]

def x7Wedge21D1K2G1C5 : X7Evidence := .floor [(1, (459027 / 4430591)), (3, (1450400 / 1717119)), (4, (3278498 / 31480515)), (14, (14920633 / 188883090)), (15, (5001443 / 94441545))]

def x7Wedge21D1K2G1C6 : X7Evidence := .floor [(0, (31696715 / 188226863)), (3, (390000 / 900607)), (4, (269393 / 900607)), (14, (64249 / 1801214)), (15, (28179 / 900607))]

def x7Wedge21D1K2G1C7 : X7Evidence := .floor [(0, (31696715 / 188226863)), (3, (390000 / 900607)), (4, (269393 / 900607)), (14, (64249 / 1801214)), (15, (28179 / 900607))]

def x7Wedge21D1K2G1 : ℕ → X7Evidence
  | 0 => x7Wedge21D1K2G1C0
  | 1 => x7Wedge21D1K2G1C0
  | 2 => x7Wedge21D1K2G1C0
  | 3 => x7Wedge21D1K2G1C0
  | 4 => x7Wedge21D1K2G1C0
  | 5 => x7Wedge21D1K2G1C1
  | 6 => x7Wedge21D1K2G1C2
  | 7 => x7Wedge21D1K2G1C3
  | 8 => x7Wedge21D1K2G1C4
  | 9 => x7Wedge21D1K2G1C5
  | 10 => x7Wedge21D1K2G1C6
  | 11 => x7Wedge21D1K2G1C7
  | _ => .floor []

def x7Wedge21D1K3G1C0 : X7Evidence := .floor [(0, (125 / 462)), (2, (85 / 231)), (4, (61 / 231)), (6, (85 / 231)), (10, (4 / 231))]

def x7Wedge21D1K3G1C1 : X7Evidence := .floor [(0, (875 / 3498)), (2, (19 / 53)), (4, (37 / 159)), (6, (61 / 159)), (11, (4 / 159))]

def x7Wedge21D1K3G1C2 : X7Evidence := .floor [(0, (125 / 638)), (2, (1 / 3)), (4, (13 / 87)), (6, (37 / 87)), (12, (4 / 87))]

def x7Wedge21D1K3G1C3 : X7Evidence := .floor [(0, (7585 / 23310397)), (3, (230000 / 334599)), (4, (31 / 334599)), (12, (41821 / 669198)), (13, (6965 / 334599))]

def x7Wedge21D1K3G1C4 : X7Evidence := .floor [(0, (7214215 / 83726863)), (3, (670000 / 1201821)), (4, (138179 / 1201821)), (12, (58642 / 1201821)), (13, (6965 / 1201821))]

def x7Wedge21D1K3G1C5 : X7Evidence := .floor [(0, (7214215 / 83726863)), (3, (670000 / 1201821)), (4, (138179 / 1201821)), (12, (58642 / 1201821)), (13, (6965 / 1201821))]

def x7Wedge21D1K3G1 : ℕ → X7Evidence
  | 0 => x7Wedge21D1K3G1C0
  | 1 => x7Wedge21D1K3G1C0
  | 2 => x7Wedge21D1K3G1C0
  | 3 => x7Wedge21D1K3G1C0
  | 4 => x7Wedge21D1K3G1C0
  | 5 => x7Wedge21D1K3G1C0
  | 6 => x7Wedge21D1K3G1C0
  | 7 => x7Wedge21D1K3G1C1
  | 8 => x7Wedge21D1K3G1C2
  | 9 => x7Wedge21D1K3G1C3
  | 10 => x7Wedge21D1K3G1C4
  | 11 => x7Wedge21D1K3G1C5
  | _ => .floor []

def x7Wedge21D1K4G1C0 : X7Evidence := .floor [(0, (125 / 638)), (2, (1 / 29)), (4, (6 / 29)), (6, (8 / 29)), (10, (1 / 116))]

def x7Wedge21D1K4G1C1 : X7Evidence := .floor [(0, (432761 / 3612356)), (3, (1500 / 4321)), (4, (1821 / 17284)), (6, (1821 / 17284)), (10, (125 / 4321))]

def x7Wedge21D1K4G1C2 : X7Evidence := .floor [(0, (432761 / 3612356)), (3, (1500 / 4321)), (4, (1821 / 17284)), (6, (1821 / 17284)), (10, (125 / 4321))]

def x7Wedge21D1K4G1C3 : X7Evidence := .floor [(0, (432761 / 3612356)), (3, (1500 / 4321)), (4, (1821 / 17284)), (6, (1821 / 17284)), (10, (125 / 4321))]

def x7Wedge21D1K4G1 : ℕ → X7Evidence
  | 0 => x7Wedge21D1K4G1C0
  | 1 => x7Wedge21D1K4G1C0
  | 2 => x7Wedge21D1K4G1C0
  | 3 => x7Wedge21D1K4G1C0
  | 4 => x7Wedge21D1K4G1C0
  | 5 => x7Wedge21D1K4G1C0
  | 6 => x7Wedge21D1K4G1C0
  | 7 => x7Wedge21D1K4G1C0
  | 8 => x7Wedge21D1K4G1C0
  | 9 => x7Wedge21D1K4G1C1
  | 10 => x7Wedge21D1K4G1C2
  | 11 => x7Wedge21D1K4G1C3
  | _ => .floor []

def x7Wedge21D1K5G1C0 : X7Evidence := .floor [(0, (1543999 / 83600)), (1, (36693 / 2000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge21D1K5G1C1 : X7Evidence := .floor [(0, (1543999 / 83600)), (1, (36693 / 2000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge21D1K5G1 : ℕ → X7Evidence
  | 0 => x7Wedge21D1K5G1C0
  | 1 => x7Wedge21D1K5G1C0
  | 2 => x7Wedge21D1K5G1C0
  | 3 => x7Wedge21D1K5G1C0
  | 4 => x7Wedge21D1K5G1C0
  | 5 => x7Wedge21D1K5G1C0
  | 6 => x7Wedge21D1K5G1C0
  | 7 => x7Wedge21D1K5G1C0
  | 8 => x7Wedge21D1K5G1C0
  | 9 => x7Wedge21D1K5G1C0
  | 10 => x7Wedge21D1K5G1C0
  | 11 => x7Wedge21D1K5G1C1
  | _ => .floor []

def x7Wedge21D2K1G2C0 : X7Evidence := .floor [(0, (1666341 / 836)), (1, (75735 / 38)), (2, (1 / 2)), (6, (1 / 2)), (10, (1 / 4))]

def x7Wedge21D2K1G2C1 : X7Evidence := .floor [(0, (2904793 / 1672)), (1, (66015 / 38)), (2, (1 / 4)), (6, (1 / 2)), (11, (1 / 4))]

def x7Wedge21D2K1G2C2 : X7Evidence := .floor [(0, (309613 / 209)), (1, (56295 / 38)), (6, (1 / 2)), (12, (1 / 4))]

def x7Wedge21D2K1G2C3 : X7Evidence := .floor [(0, (198238 / 209)), (1, (36045 / 38)), (4, (1 / 10)), (6, (1 / 2)), (13, (1 / 5))]

def x7Wedge21D2K1G2C4 : X7Evidence := .floor [(0, (123988 / 209)), (1, (22545 / 38)), (4, (1 / 6)), (6, (1 / 2)), (14, (1 / 6))]

def x7Wedge21D2K1G2C5 : X7Evidence := .floor [(0, (496666 / 1463)), (1, (90315 / 266)), (4, (3 / 14)), (6, (1 / 2)), (15, (1 / 7))]

def x7Wedge21D2K1G2C6 : X7Evidence := .floor [(1, (2441573 / 14948934)), (3, (29795300 / 31864833)), (4, (63316613 / 254918664)), (15, (1 / 14)), (16, (27725767 / 509837328))]

def x7Wedge21D2K1G2C7 : X7Evidence := .floor [(0, (12745 / 44083534)), (3, (72500 / 105463)), (4, (281245 / 843704)), (16, (1 / 16)), (17, (4393 / 210926))]

def x7Wedge21D2K1G2C8 : X7Evidence := .floor [(0, (10379 / 83600)), (3, (1 / 2)), (4, (379393 / 1000000)), (16, (85463 / 2000000)), (17, (4393 / 250000))]

def x7Wedge21D2K1G2C9 : X7Evidence := .floor [(0, (10379 / 83600)), (3, (1 / 2)), (4, (379393 / 1000000)), (16, (85463 / 2000000)), (17, (4393 / 250000))]

def x7Wedge21D2K1G2 : ℕ → X7Evidence
  | 0 => x7Wedge21D2K1G2C0
  | 1 => x7Wedge21D2K1G2C0
  | 2 => x7Wedge21D2K1G2C0
  | 3 => x7Wedge21D2K1G2C1
  | 4 => x7Wedge21D2K1G2C2
  | 5 => x7Wedge21D2K1G2C3
  | 6 => x7Wedge21D2K1G2C4
  | 7 => x7Wedge21D2K1G2C5
  | 8 => x7Wedge21D2K1G2C6
  | 9 => x7Wedge21D2K1G2C7
  | 10 => x7Wedge21D2K1G2C8
  | 11 => x7Wedge21D2K1G2C9
  | _ => .floor []

def x7Wedge21D2K1G1C0 : X7Evidence := .floor [(0, (1666341 / 836)), (1, (75735 / 38)), (2, (1 / 2)), (6, (1 / 2)), (10, (1 / 4))]

def x7Wedge21D2K1G1C1 : X7Evidence := .floor [(0, (309613 / 209)), (1, (56295 / 38)), (6, (1 / 2)), (11, (1 / 4))]

def x7Wedge21D2K1G1C2 : X7Evidence := .floor [(0, (123988 / 209)), (1, (22545 / 38)), (4, (1 / 6)), (6, (1 / 2)), (12, (1 / 6))]

def x7Wedge21D2K1G1C3 : X7Evidence := .floor [(0, (62351 / 418)), (1, (2835 / 19)), (4, (1 / 4)), (6, (1 / 2)), (13, (1 / 8))]

def x7Wedge21D2K1G1C4 : X7Evidence := .shell [(0, (1169483 / 6080)), (1, (5852169 / 30400)), (3, (7 / 4))] [[(1, (42821 / 167200)), (3, (1 / 4))], [(0, (12093109 / 4433726)), (3, (7000 / 10607)), (4, (187533 / 42428)), (5, (60249 / 42428)), (7, (151891 / 21214))], [(1, (97541 / 33440)), (3, (5 / 4)), (5, 1), (6, 1)], [(1, (50625 / 124702)), (2, (4284 / 62351)), (4, (1317939 / 249404)), (5, (1068535 / 249404)), (7, (178485 / 124702))]]

def x7Wedge21D2K1G1C5 : X7Evidence := .floor [(0, (10379 / 83600)), (3, (1 / 2)), (4, (379393 / 1000000)), (13, (20607 / 400000)), (14, (4393 / 500000))]

def x7Wedge21D2K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge21D2K1G1C0
  | 1 => x7Wedge21D2K1G1C0
  | 2 => x7Wedge21D2K1G1C0
  | 3 => x7Wedge21D2K1G1C1
  | 4 => x7Wedge21D2K1G1C1
  | 5 => x7Wedge21D2K1G1C2
  | 6 => x7Wedge21D2K1G1C2
  | 7 => x7Wedge21D2K1G1C3
  | 8 => x7Wedge21D2K1G1C3
  | 9 => x7Wedge21D2K1G1C4
  | 10 => x7Wedge21D2K1G1C4
  | 11 => x7Wedge21D2K1G1C5
  | _ => .floor []

def x7Wedge21D2K2G2C0 : X7Evidence := .floor [(0, (625 / 3069)), (4, (23 / 93)), (6, (70 / 279)), (10, (1 / 1116))]

def x7Wedge21D2K2G2C1 : X7Evidence := .floor [(0, (77727587 / 383395452)), (3, (500 / 458607)), (4, (150869 / 611476)), (6, (460607 / 1834428)), (11, (500 / 458607))]

def x7Wedge21D2K2G2C2 : X7Evidence := .floor [(0, (30227587 / 150151452)), (3, (500 / 179607)), (4, (58869 / 239476)), (6, (180607 / 718428)), (12, (250 / 179607))]

def x7Wedge21D2K2G2C3 : X7Evidence := .floor [(0, (43182761 / 217210356)), (3, (500 / 86607)), (4, (84607 / 346428)), (6, (261821 / 1039284)), (13, (500 / 259821))]

def x7Wedge21D2K2G2C4 : X7Evidence := .floor [(0, (6477587 / 33529452)), (3, (500 / 40107)), (4, (12869 / 53476)), (6, (40607 / 160428)), (14, (125 / 40107))]

def x7Wedge21D2K2G2C5 : X7Evidence := .floor [(0, (777587 / 4436652)), (3, (500 / 5307)), (4, (1669 / 7076)), (6, (4607 / 21228)), (14, (25 / 5307))]

def x7Wedge21D2K2G2C6 : X7Evidence := .floor [(0, (777587 / 4436652)), (3, (500 / 5307)), (4, (1669 / 7076)), (6, (4607 / 21228)), (14, (25 / 5307))]

def x7Wedge21D2K2G2C7 : X7Evidence := .floor [(0, (777587 / 4436652)), (3, (500 / 5307)), (4, (1669 / 7076)), (6, (4607 / 21228)), (14, (25 / 5307))]

def x7Wedge21D2K2G2 : ℕ → X7Evidence
  | 0 => x7Wedge21D2K2G2C0
  | 1 => x7Wedge21D2K2G2C0
  | 2 => x7Wedge21D2K2G2C0
  | 3 => x7Wedge21D2K2G2C0
  | 4 => x7Wedge21D2K2G2C0
  | 5 => x7Wedge21D2K2G2C1
  | 6 => x7Wedge21D2K2G2C2
  | 7 => x7Wedge21D2K2G2C3
  | 8 => x7Wedge21D2K2G2C4
  | 9 => x7Wedge21D2K2G2C5
  | 10 => x7Wedge21D2K2G2C6
  | 11 => x7Wedge21D2K2G2C7
  | _ => .floor []

def x7Wedge21D2K2G1C0 : X7Evidence := .floor [(0, (625 / 3069)), (4, (23 / 93)), (6, (70 / 279)), (10, (1 / 1116))]

def x7Wedge21D2K2G1C1 : X7Evidence := .floor [(0, (30227587 / 150151452)), (3, (500 / 179607)), (4, (58869 / 239476)), (6, (180607 / 718428)), (11, (250 / 179607))]

def x7Wedge21D2K2G1C2 : X7Evidence := .floor [(0, (6477587 / 33529452)), (3, (500 / 40107)), (4, (12869 / 53476)), (6, (40607 / 160428)), (12, (125 / 40107))]

def x7Wedge21D2K2G1C3 : X7Evidence := .floor [(0, (777587 / 4436652)), (3, (500 / 5307)), (4, (1669 / 7076)), (6, (4607 / 21228)), (12, (25 / 5307))]

def x7Wedge21D2K2G1C4 : X7Evidence := .floor [(0, (777587 / 4436652)), (3, (500 / 5307)), (4, (1669 / 7076)), (6, (4607 / 21228)), (12, (25 / 5307))]

def x7Wedge21D2K2G1 : ℕ → X7Evidence
  | 0 => x7Wedge21D2K2G1C0
  | 1 => x7Wedge21D2K2G1C0
  | 2 => x7Wedge21D2K2G1C0
  | 3 => x7Wedge21D2K2G1C0
  | 4 => x7Wedge21D2K2G1C0
  | 5 => x7Wedge21D2K2G1C1
  | 6 => x7Wedge21D2K2G1C1
  | 7 => x7Wedge21D2K2G1C2
  | 8 => x7Wedge21D2K2G1C2
  | 9 => x7Wedge21D2K2G1C3
  | 10 => x7Wedge21D2K2G1C3
  | 11 => x7Wedge21D2K2G1C4
  | _ => .floor []

def x7Wedge21D3K1G3C0 : X7Evidence := .floor [(0, (864346 / 627)), (1, (26190 / 19)), (6, (1 / 3)), (10, (1 / 6))]

def x7Wedge21D3K1G3C1 : X7Evidence := .floor [(0, (493096 / 627)), (1, (14940 / 19)), (4, (1 / 9)), (6, (1 / 3)), (11, (1 / 9))]

def x7Wedge21D3K1G3C2 : X7Evidence := .floor [(0, (307471 / 627)), (1, (9315 / 19)), (4, (1 / 6)), (6, (1 / 3)), (12, (1 / 12))]

def x7Wedge21D3K1G3C3 : X7Evidence := .floor [(0, (196096 / 627)), (1, (5940 / 19)), (4, (1 / 5)), (6, (1 / 3)), (13, (1 / 15))]

def x7Wedge21D3K1G3C4 : X7Evidence := .floor [(0, (121846 / 627)), (1, (3690 / 19)), (4, (2 / 9)), (6, (1 / 3)), (14, (1 / 18))]

def x7Wedge21D3K1G3C5 : X7Evidence := .floor [(0, (481672 / 4389)), (1, (14580 / 133)), (4, (5 / 21)), (6, (1 / 3)), (15, (1 / 21))]

def x7Wedge21D3K1G3C6 : X7Evidence := .floor [(1, (645349 / 7474467)), (3, (26082800 / 31864833)), (4, (12753941 / 63729666)), (15, (1 / 21)), (16, (2419789 / 127459332))]

def x7Wedge21D3K1G3C7 : X7Evidence := .floor [(0, (293 / 20900)), (3, (2 / 3)), (4, (184393 / 750000)), (15, (3107 / 187500)), (16, (40751 / 1500000))]

def x7Wedge21D3K1G3C8 : X7Evidence := .floor [(0, (293 / 20900)), (3, (2 / 3)), (4, (184393 / 750000)), (15, (3107 / 187500)), (16, (40751 / 1500000))]

def x7Wedge21D3K1G3C9 : X7Evidence := .floor [(0, (293 / 20900)), (3, (2 / 3)), (4, (184393 / 750000)), (15, (3107 / 187500)), (16, (40751 / 1500000))]

def x7Wedge21D3K1G3 : ℕ → X7Evidence
  | 0 => x7Wedge21D3K1G3C0
  | 1 => x7Wedge21D3K1G3C0
  | 2 => x7Wedge21D3K1G3C0
  | 3 => x7Wedge21D3K1G3C1
  | 4 => x7Wedge21D3K1G3C2
  | 5 => x7Wedge21D3K1G3C3
  | 6 => x7Wedge21D3K1G3C4
  | 7 => x7Wedge21D3K1G3C5
  | 8 => x7Wedge21D3K1G3C6
  | 9 => x7Wedge21D3K1G3C7
  | 10 => x7Wedge21D3K1G3C8
  | 11 => x7Wedge21D3K1G3C9
  | _ => .floor []

def x7Wedge21D3K1G1C0 : X7Evidence := .floor [(0, (493096 / 627)), (1, (14940 / 19)), (4, (1 / 9)), (6, (1 / 3)), (10, (1 / 9))]

def x7Wedge21D3K1G1C1 : X7Evidence := .floor [(0, (121846 / 627)), (1, (3690 / 19)), (4, (2 / 9)), (6, (1 / 3)), (11, (1 / 18))]

def x7Wedge21D3K1G1C2 : X7Evidence := .floor [(0, (6910348 / 66125301)), (3, (8000 / 316389)), (4, (80249 / 316389)), (6, (1 / 3)), (12, (12607 / 316389))]

def x7Wedge21D3K1G1C3 : X7Evidence := .floor [(0, (39734501 / 184581903)), (3, (46000 / 883167)), (4, (89725 / 294389)), (6, (180926 / 883167)), (12, (12607 / 883167))]

def x7Wedge21D3K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge21D3K1G1C0
  | 1 => x7Wedge21D3K1G1C0
  | 2 => x7Wedge21D3K1G1C0
  | 3 => x7Wedge21D3K1G1C0
  | 4 => x7Wedge21D3K1G1C1
  | 5 => x7Wedge21D3K1G1C1
  | 6 => x7Wedge21D3K1G1C1
  | 7 => x7Wedge21D3K1G1C2
  | 8 => x7Wedge21D3K1G1C2
  | 9 => x7Wedge21D3K1G1C2
  | 10 => x7Wedge21D3K1G1C3
  | 11 => x7Wedge21D3K1G1C3
  | _ => .floor []

def x7Wedge21D4K1G4C0 : X7Evidence := .floor [(0, (68227587 / 334907452)), (3, (500 / 400607)), (4, (398607 / 1602428)), (6, (1 / 4)), (10, (250 / 400607))]

def x7Wedge21D4K1G4C1 : X7Evidence := .floor [(0, (119182761 / 586722356)), (3, (1500 / 701821)), (4, (697821 / 2807284)), (6, (1 / 4)), (11, (500 / 701821))]

def x7Wedge21D4K1G4C2 : X7Evidence := .floor [(0, (25477587 / 125907452)), (3, (500 / 150607)), (4, (149607 / 602428)), (6, (1 / 4)), (12, (125 / 150607))]

def x7Wedge21D4K1G4C3 : X7Evidence := .floor [(0, (16927587 / 84107452)), (3, (500 / 100607)), (4, (99807 / 402428)), (6, (1 / 4)), (13, (100 / 100607))]

def x7Wedge21D4K1G4C4 : X7Evidence := .floor [(0, (33682761 / 168722356)), (3, (1500 / 201821)), (4, (199821 / 807284)), (6, (1 / 4)), (14, (250 / 201821))]

def x7Wedge21D4K1G4C5 : X7Evidence := .floor [(0, (4553919 / 23122924)), (3, (3500 / 304249)), (4, (300249 / 1216996)), (6, (1 / 4)), (15, (500 / 304249))]

def x7Wedge21D4K1G4C6 : X7Evidence := .floor [(1, (1430521 / 29897868)), (3, (24226550 / 31864833)), (4, (89730679 / 509837328)), (15, (1 / 28)), (16, (1311701 / 1019674656))]

def x7Wedge21D4K1G4C7 : X7Evidence := .floor [(1, (6863 / 167200)), (3, (3 / 4)), (4, (63830243 / 356400000)), (15, (2994757 / 89100000)), (16, (1311701 / 712800000))]

def x7Wedge21D4K1G4C8 : X7Evidence := .floor [(1, (6863 / 167200)), (3, (3 / 4)), (4, (63830243 / 356400000)), (15, (2994757 / 89100000)), (16, (1311701 / 712800000))]

def x7Wedge21D4K1G4C9 : X7Evidence := .floor [(1, (6863 / 167200)), (3, (3 / 4)), (4, (63830243 / 356400000)), (15, (2994757 / 89100000)), (16, (1311701 / 712800000))]

def x7Wedge21D4K1G4 : ℕ → X7Evidence
  | 0 => x7Wedge21D4K1G4C0
  | 1 => x7Wedge21D4K1G4C0
  | 2 => x7Wedge21D4K1G4C0
  | 3 => x7Wedge21D4K1G4C1
  | 4 => x7Wedge21D4K1G4C2
  | 5 => x7Wedge21D4K1G4C3
  | 6 => x7Wedge21D4K1G4C4
  | 7 => x7Wedge21D4K1G4C5
  | 8 => x7Wedge21D4K1G4C6
  | 9 => x7Wedge21D4K1G4C7
  | 10 => x7Wedge21D4K1G4C8
  | 11 => x7Wedge21D4K1G4C9
  | _ => .floor []

def x7Wedge21D4K1G1C0 : X7Evidence := .floor [(0, (25477587 / 125907452)), (3, (500 / 150607)), (4, (149607 / 602428)), (6, (1 / 4)), (10, (125 / 150607))]

def x7Wedge21D4K1G1C1 : X7Evidence := .floor [(0, (4102587 / 21407452)), (3, (500 / 25607)), (4, (25107 / 102428)), (6, (1 / 4)), (11, (125 / 51214))]

def x7Wedge21D4K1G1C2 : X7Evidence := .floor [(0, (255251 / 1430396)), (3, (1500 / 18821)), (4, (18321 / 75284)), (6, (16821 / 75284)), (11, (125 / 37642))]

def x7Wedge21D4K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge21D4K1G1C0
  | 1 => x7Wedge21D4K1G1C0
  | 2 => x7Wedge21D4K1G1C0
  | 3 => x7Wedge21D4K1G1C0
  | 4 => x7Wedge21D4K1G1C0
  | 5 => x7Wedge21D4K1G1C1
  | 6 => x7Wedge21D4K1G1C1
  | 7 => x7Wedge21D4K1G1C1
  | 8 => x7Wedge21D4K1G1C1
  | 9 => x7Wedge21D4K1G1C2
  | 10 => x7Wedge21D4K1G1C2
  | 11 => x7Wedge21D4K1G1C2
  | _ => .floor []

def x7Wedge21D4K1G2C0 : X7Evidence := .floor [(0, (68227587 / 334907452)), (3, (500 / 400607)), (4, (398607 / 1602428)), (6, (1 / 4)), (10, (250 / 400607))]

def x7Wedge21D4K1G2C1 : X7Evidence := .floor [(0, (25477587 / 125907452)), (3, (500 / 150607)), (4, (149607 / 602428)), (6, (1 / 4)), (11, (125 / 150607))]

def x7Wedge21D4K1G2C2 : X7Evidence := .floor [(0, (33682761 / 168722356)), (3, (1500 / 201821)), (4, (199821 / 807284)), (6, (1 / 4)), (12, (250 / 201821))]

def x7Wedge21D4K1G2C3 : X7Evidence := .floor [(0, (4102587 / 21407452)), (3, (500 / 25607)), (4, (25107 / 102428)), (6, (1 / 4)), (13, (125 / 51214))]

def x7Wedge21D4K1G2C4 : X7Evidence := .floor [(0, (255251 / 1430396)), (3, (1500 / 18821)), (4, (18321 / 75284)), (6, (16821 / 75284)), (13, (125 / 37642))]

def x7Wedge21D4K1G2C5 : X7Evidence := .floor [(0, (255251 / 1430396)), (3, (1500 / 18821)), (4, (18321 / 75284)), (6, (16821 / 75284)), (13, (125 / 37642))]

def x7Wedge21D4K1G2 : ℕ → X7Evidence
  | 0 => x7Wedge21D4K1G2C0
  | 1 => x7Wedge21D4K1G2C0
  | 2 => x7Wedge21D4K1G2C0
  | 3 => x7Wedge21D4K1G2C1
  | 4 => x7Wedge21D4K1G2C1
  | 5 => x7Wedge21D4K1G2C2
  | 6 => x7Wedge21D4K1G2C2
  | 7 => x7Wedge21D4K1G2C3
  | 8 => x7Wedge21D4K1G2C3
  | 9 => x7Wedge21D4K1G2C4
  | 10 => x7Wedge21D4K1G2C4
  | 11 => x7Wedge21D4K1G2C5
  | _ => .floor []

def x7Wedge21D5K1G5C0 : X7Evidence := .floor [(0, (1543999 / 83600)), (1, (36693 / 2000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge21D5K1G5C1 : X7Evidence := .floor [(0, (1543999 / 83600)), (1, (36693 / 2000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge21D5K1G5C2 : X7Evidence := .floor [(0, (1543999 / 83600)), (1, (36693 / 2000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge21D5K1G5C3 : X7Evidence := .floor [(0, (1543999 / 83600)), (1, (36693 / 2000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge21D5K1G5C4 : X7Evidence := .floor [(0, (1543999 / 83600)), (1, (36693 / 2000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge21D5K1G5C5 : X7Evidence := .floor [(0, (1543999 / 83600)), (1, (36693 / 2000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge21D5K1G5C6 : X7Evidence := .floor [(0, (1543999 / 83600)), (1, (36693 / 2000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge21D5K1G5C7 : X7Evidence := .floor [(0, (1543999 / 83600)), (1, (36693 / 2000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge21D5K1G5C8 : X7Evidence := .floor [(0, (1543999 / 83600)), (1, (36693 / 2000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge21D5K1G5C9 : X7Evidence := .floor [(0, (1543999 / 83600)), (1, (36693 / 2000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge21D5K1G5 : ℕ → X7Evidence
  | 0 => x7Wedge21D5K1G5C0
  | 1 => x7Wedge21D5K1G5C0
  | 2 => x7Wedge21D5K1G5C0
  | 3 => x7Wedge21D5K1G5C1
  | 4 => x7Wedge21D5K1G5C2
  | 5 => x7Wedge21D5K1G5C3
  | 6 => x7Wedge21D5K1G5C4
  | 7 => x7Wedge21D5K1G5C5
  | 8 => x7Wedge21D5K1G5C6
  | 9 => x7Wedge21D5K1G5C7
  | 10 => x7Wedge21D5K1G5C8
  | 11 => x7Wedge21D5K1G5C9
  | _ => .floor []

def x7Wedge21D5K1G1C0 : X7Evidence := .floor [(0, (1543999 / 83600)), (1, (36693 / 2000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge21D5K1G1C1 : X7Evidence := .floor [(0, (1543999 / 83600)), (1, (36693 / 2000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge21D5K1G1C2 : X7Evidence := .floor [(0, (1543999 / 83600)), (1, (36693 / 2000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge21D5K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge21D5K1G1C0
  | 1 => x7Wedge21D5K1G1C0
  | 2 => x7Wedge21D5K1G1C0
  | 3 => x7Wedge21D5K1G1C0
  | 4 => x7Wedge21D5K1G1C0
  | 5 => x7Wedge21D5K1G1C0
  | 6 => x7Wedge21D5K1G1C1
  | 7 => x7Wedge21D5K1G1C1
  | 8 => x7Wedge21D5K1G1C1
  | 9 => x7Wedge21D5K1G1C1
  | 10 => x7Wedge21D5K1G1C1
  | 11 => x7Wedge21D5K1G1C2
  | _ => .floor []

def x7Wedge21Cases : X7Type → ℕ → X7Evidence
  | ⟨1, 1, 0⟩ => x7Wedge21D1K1G1
  | ⟨1, 2, 0⟩ => x7Wedge21D1K2G1
  | ⟨1, 3, 0⟩ => x7Wedge21D1K3G1
  | ⟨1, 4, 0⟩ => x7Wedge21D1K4G1
  | ⟨1, 5, 0⟩ => x7Wedge21D1K5G1
  | ⟨2, 1, 0⟩ => x7Wedge21D2K1G2
  | ⟨2, 1, 1⟩ => x7Wedge21D2K1G1
  | ⟨2, 2, 0⟩ => x7Wedge21D2K2G2
  | ⟨2, 2, 1⟩ => x7Wedge21D2K2G1
  | ⟨3, 1, 0⟩ => x7Wedge21D3K1G3
  | ⟨3, 1, 1⟩ => x7Wedge21D3K1G1
  | ⟨3, 1, 2⟩ => x7Wedge21D3K1G1
  | ⟨4, 1, 0⟩ => x7Wedge21D4K1G4
  | ⟨4, 1, 1⟩ => x7Wedge21D4K1G1
  | ⟨4, 1, 2⟩ => x7Wedge21D4K1G2
  | ⟨4, 1, 3⟩ => x7Wedge21D4K1G1
  | ⟨5, 1, 0⟩ => x7Wedge21D5K1G5
  | ⟨5, 1, 1⟩ => x7Wedge21D5K1G1
  | ⟨5, 1, 2⟩ => x7Wedge21D5K1G1
  | ⟨5, 1, 3⟩ => x7Wedge21D5K1G1
  | ⟨5, 1, 4⟩ => x7Wedge21D5K1G1
  | _ => fun _ => .floor []

theorem x7Wedge21Cases_ok : ∀ ty ∈ x7Types, ∀ q ≤ 11,
    (x7Wedge21Cases ty q).ok x7Wedge21Cell ty q = true := by
  intro ty hty q hq
  simp only [x7Types, List.mem_cons, List.not_mem_nil, or_false] at hty
  rcases hty with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> interval_cases q <;> decide +kernel

def x7Wedge21Strip : X7Strip x7Types := ⟨x7Wedge21Cell, x7Wedge21Cases, x7Wedge21Cases_ok⟩

end Erdos361.Certificates.Row24Signed
