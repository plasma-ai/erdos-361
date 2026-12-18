module

public import Erdos361.Certificates.Row24Signed.X7Checker
import Mathlib.Tactic.IntervalCases

/-! # Donor cuts for the lower packing wedge -/

@[expose] public section

namespace Erdos361.Certificates.Row24Signed

def x7Wedge17Cell : Cell := ⟨(2483 / 5625), (44711 / 101250), (18 / 77), (-24 / 77), (-3277847 / 17000000), (8991 / 13600), 0⟩

def x7Wedge17D1K1G1C0 : X7Evidence := .floor [(0, (2810385 / 1309)), (1, (2811915 / 1309)), (2, 2), (6, 1), (10, (1 / 2))]

def x7Wedge17D1K1G1C1 : X7Evidence := .floor [(0, (2435667 / 1309)), (1, (2436993 / 1309)), (2, (3 / 2)), (6, 1), (11, (1 / 2))]

def x7Wedge17D1K1G1C2 : X7Evidence := .floor [(0, (187359 / 119)), (1, (187461 / 119)), (2, 1), (6, 1), (12, (1 / 2))]

def x7Wedge17D1K1G1C3 : X7Evidence := .floor [(0, (1686231 / 1309)), (1, (1687149 / 1309)), (2, (1 / 2)), (6, 1), (13, (1 / 2))]

def x7Wedge17D1K1G1C4 : X7Evidence := .floor [(0, (187359 / 187)), (1, (187461 / 187)), (6, 1), (14, (1 / 2))]

def x7Wedge17D1K1G1C5 : X7Evidence := .floor [(0, (754638 / 1309)), (1, (755352 / 1309)), (4, (1 / 7)), (6, 1), (15, (3 / 7))]

def x7Wedge17D1K1G1C6 : X7Evidence := .floor [(1, (399935 / 1026494)), (3, (103046000 / 80700543)), (4, (4554535 / 11528649)), (15, (1 / 7)), (16, (12880750 / 80700543))]

def x7Wedge17D1K1G1C7 : X7Evidence := .floor [(1, (30900665 / 80710696)), (3, (6765500 / 5341149)), (4, (90087023 / 192281364)), (16, (1 / 8)), (17, (6765500 / 48070341))]

def x7Wedge17D1K1G1C8 : X7Evidence := .floor [(1, (5045 / 9658)), (3, (578000 / 391149)), (4, (188627 / 391149)), (17, (1 / 9)), (18, (57800 / 391149))]

def x7Wedge17D1K1G1C9 : X7Evidence := .floor [(0, (5 / 11)), (4, (9659 / 12375)), (17, (241 / 2475)), (18, (17 / 1375))]

def x7Wedge17D1K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge17D1K1G1C0
  | 1 => x7Wedge17D1K1G1C0
  | 2 => x7Wedge17D1K1G1C0
  | 3 => x7Wedge17D1K1G1C1
  | 4 => x7Wedge17D1K1G1C2
  | 5 => x7Wedge17D1K1G1C3
  | 6 => x7Wedge17D1K1G1C4
  | 7 => x7Wedge17D1K1G1C5
  | 8 => x7Wedge17D1K1G1C6
  | 9 => x7Wedge17D1K1G1C7
  | 10 => x7Wedge17D1K1G1C8
  | 11 => x7Wedge17D1K1G1C9
  | _ => .floor []

def x7Wedge17D1K2G1C0 : X7Evidence := .floor [(1, (151875 / 395773)), (2, 1), (4, (166304 / 395773)), (6, (208414 / 395773)), (10, (21055 / 791546))]

def x7Wedge17D1K2G1C1 : X7Evidence := .floor [(0, (1454626 / 3927)), (1, (485493 / 1309)), (2, (5 / 6)), (6, (2 / 3)), (11, (1 / 6))]

def x7Wedge17D1K2G1C2 : X7Evidence := .floor [(0, (63524 / 231)), (1, (21207 / 77)), (2, (2 / 3)), (6, (2 / 3)), (12, (1 / 6))]

def x7Wedge17D1K2G1C3 : X7Evidence := .floor [(0, (705190 / 3927)), (1, (235545 / 1309)), (2, (1 / 2)), (6, (2 / 3)), (13, (1 / 6))]

def x7Wedge17D1K2G1C4 : X7Evidence := .floor [(0, (330472 / 3927)), (1, (110571 / 1309)), (2, (1 / 3)), (6, (2 / 3)), (14, (1 / 6))]

def x7Wedge17D1K2G1C5 : X7Evidence := .floor [(1, (1029395 / 10253023)), (3, (3728000 / 4441149)), (4, (8665958 / 81421065)), (14, (38544043 / 488526390)), (15, (12772553 / 244263195))]

def x7Wedge17D1K2G1C6 : X7Evidence := .floor [(0, (28337360 / 168484943)), (3, (38636000 / 89197911)), (4, (8903363 / 29732637)), (14, (6209377 / 178395822)), (15, (2858267 / 89197911))]

def x7Wedge17D1K2G1C7 : X7Evidence := .floor [(0, (28337360 / 168484943)), (3, (38636000 / 89197911)), (4, (8903363 / 29732637)), (14, (6209377 / 178395822)), (15, (2858267 / 89197911))]

def x7Wedge17D1K2G1 : ℕ → X7Evidence
  | 0 => x7Wedge17D1K2G1C0
  | 1 => x7Wedge17D1K2G1C0
  | 2 => x7Wedge17D1K2G1C0
  | 3 => x7Wedge17D1K2G1C0
  | 4 => x7Wedge17D1K2G1C0
  | 5 => x7Wedge17D1K2G1C1
  | 6 => x7Wedge17D1K2G1C2
  | 7 => x7Wedge17D1K2G1C3
  | 8 => x7Wedge17D1K2G1C4
  | 9 => x7Wedge17D1K2G1C5
  | 10 => x7Wedge17D1K2G1C6
  | 11 => x7Wedge17D1K2G1C7
  | _ => .floor []

def x7Wedge17D1K3G1C0 : X7Evidence := .floor [(1, (16875 / 602407)), (2, (221620 / 602407)), (4, (159167 / 602407)), (6, (221620 / 602407)), (10, (62453 / 3614442))]

def x7Wedge17D1K3G1C1 : X7Evidence := .floor [(1, (16875 / 415048)), (2, (892549 / 2490288)), (4, (48357 / 207524)), (6, (159167 / 415048)), (11, (62453 / 2490288))]

def x7Wedge17D1K3G1C2 : X7Evidence := .floor [(1, (16875 / 227689)), (2, (1 / 3)), (4, (34261 / 227689)), (6, (96714 / 227689)), (12, (62453 / 1366134))]

def x7Wedge17D1K3G1C3 : X7Evidence := .floor [(0, (260 / 2468213)), (3, (8084000 / 11760309)), (4, (1021 / 11760309)), (12, (1469911 / 23520618)), (13, (81605 / 3920103))]

def x7Wedge17D1K3G1C4 : X7Evidence := .floor [(0, (2147245 / 24994981)), (3, (22136000 / 39697911)), (4, (4574089 / 39697911)), (12, (1919822 / 39697911)), (13, (81605 / 13232637))]

def x7Wedge17D1K3G1C5 : X7Evidence := .floor [(0, (2147245 / 24994981)), (3, (22136000 / 39697911)), (4, (4574089 / 39697911)), (12, (1919822 / 39697911)), (13, (81605 / 13232637))]

def x7Wedge17D1K3G1 : ℕ → X7Evidence
  | 0 => x7Wedge17D1K3G1C0
  | 1 => x7Wedge17D1K3G1C0
  | 2 => x7Wedge17D1K3G1C0
  | 3 => x7Wedge17D1K3G1C0
  | 4 => x7Wedge17D1K3G1C0
  | 5 => x7Wedge17D1K3G1C0
  | 6 => x7Wedge17D1K3G1C0
  | 7 => x7Wedge17D1K3G1C1
  | 8 => x7Wedge17D1K3G1C2
  | 9 => x7Wedge17D1K3G1C3
  | 10 => x7Wedge17D1K3G1C4
  | 11 => x7Wedge17D1K3G1C5
  | _ => .floor []

def x7Wedge17D1K4G1C0 : X7Evidence := .floor [(0, (5625 / 34912)), (2, (357 / 8728)), (4, (6943 / 34912)), (6, (9799 / 34912)), (10, (357 / 34912))]

def x7Wedge17D1K4G1C1 : X7Evidence := .floor [(0, (204813 / 1878932)), (3, (183600 / 469733)), (4, (163733 / 1878932)), (6, (163733 / 1878932)), (10, (15300 / 469733))]

def x7Wedge17D1K4G1C2 : X7Evidence := .floor [(0, (204813 / 1878932)), (3, (183600 / 469733)), (4, (163733 / 1878932)), (6, (163733 / 1878932)), (10, (15300 / 469733))]

def x7Wedge17D1K4G1C3 : X7Evidence := .floor [(0, (204813 / 1878932)), (3, (183600 / 469733)), (4, (163733 / 1878932)), (6, (163733 / 1878932)), (10, (15300 / 469733))]

def x7Wedge17D1K4G1 : ℕ → X7Evidence
  | 0 => x7Wedge17D1K4G1C0
  | 1 => x7Wedge17D1K4G1C0
  | 2 => x7Wedge17D1K4G1C0
  | 3 => x7Wedge17D1K4G1C0
  | 4 => x7Wedge17D1K4G1C0
  | 5 => x7Wedge17D1K4G1C0
  | 6 => x7Wedge17D1K4G1C0
  | 7 => x7Wedge17D1K4G1C0
  | 8 => x7Wedge17D1K4G1C0
  | 9 => x7Wedge17D1K4G1C1
  | 10 => x7Wedge17D1K4G1C2
  | 11 => x7Wedge17D1K4G1C3
  | _ => .floor []

def x7Wedge17D1K5G1C0 : X7Evidence := .floor [(0, (3722749 / 374000)), (1, (7353999 / 748000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge17D1K5G1C1 : X7Evidence := .floor [(0, (3722749 / 374000)), (1, (7353999 / 748000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge17D1K5G1 : ℕ → X7Evidence
  | 0 => x7Wedge17D1K5G1C0
  | 1 => x7Wedge17D1K5G1C0
  | 2 => x7Wedge17D1K5G1C0
  | 3 => x7Wedge17D1K5G1C0
  | 4 => x7Wedge17D1K5G1C0
  | 5 => x7Wedge17D1K5G1C0
  | 6 => x7Wedge17D1K5G1C0
  | 7 => x7Wedge17D1K5G1C0
  | 8 => x7Wedge17D1K5G1C0
  | 9 => x7Wedge17D1K5G1C0
  | 10 => x7Wedge17D1K5G1C0
  | 11 => x7Wedge17D1K5G1C1
  | _ => .floor []

def x7Wedge17D2K1G2C0 : X7Evidence := .floor [(0, (1458542 / 1309)), (1, (2917611 / 2618)), (2, (1 / 2)), (6, (1 / 2)), (10, (1 / 4))]

def x7Wedge17D2K1G2C1 : X7Evidence := .floor [(0, (1271183 / 1309)), (1, (2542689 / 2618)), (2, (1 / 4)), (6, (1 / 2)), (11, (1 / 4))]

def x7Wedge17D2K1G2C2 : X7Evidence := .floor [(0, (154832 / 187)), (1, (309681 / 374)), (6, (1 / 2)), (12, (1 / 4))]

def x7Wedge17D2K1G2C3 : X7Evidence := .floor [(0, (198289 / 374)), (1, (99153 / 187)), (4, (1 / 10)), (6, (1 / 2)), (13, (1 / 5))]

def x7Wedge17D2K1G2C4 : X7Evidence := .floor [(0, (124039 / 374)), (1, (62028 / 187)), (4, (1 / 6)), (6, (1 / 2)), (14, (1 / 6))]

def x7Wedge17D2K1G2C5 : X7Evidence := .floor [(0, (497023 / 2618)), (1, (248571 / 1309)), (4, (3 / 14)), (6, (1 / 2)), (15, (1 / 7))]

def x7Wedge17D2K1G2C6 : X7Evidence := .floor [(1, (1326355 / 8211952)), (3, (75202250 / 80700543)), (4, (22981289 / 92229192)), (15, (1 / 14)), (16, (69703957 / 1291208688))]

def x7Wedge17D2K1G2C7 : X7Evidence := .floor [(0, (11795 / 162915896)), (3, (823500 / 1197911)), (4, (28750885 / 86249592)), (16, (1 / 16)), (17, (449089 / 21562398))]

def x7Wedge17D2K1G2C8 : X7Evidence := .floor [(0, (37099 / 299200)), (3, (1 / 2)), (4, (37574089 / 99000000)), (16, (925911 / 22000000)), (17, (449089 / 24750000))]

def x7Wedge17D2K1G2C9 : X7Evidence := .floor [(0, (37099 / 299200)), (3, (1 / 2)), (4, (37574089 / 99000000)), (16, (925911 / 22000000)), (17, (449089 / 24750000))]

def x7Wedge17D2K1G2 : ℕ → X7Evidence
  | 0 => x7Wedge17D2K1G2C0
  | 1 => x7Wedge17D2K1G2C0
  | 2 => x7Wedge17D2K1G2C0
  | 3 => x7Wedge17D2K1G2C1
  | 4 => x7Wedge17D2K1G2C2
  | 5 => x7Wedge17D2K1G2C3
  | 6 => x7Wedge17D2K1G2C4
  | 7 => x7Wedge17D2K1G2C5
  | 8 => x7Wedge17D2K1G2C6
  | 9 => x7Wedge17D2K1G2C7
  | 10 => x7Wedge17D2K1G2C8
  | 11 => x7Wedge17D2K1G2C9
  | _ => .floor []

def x7Wedge17D2K1G1C0 : X7Evidence := .floor [(0, (1458542 / 1309)), (1, (2917611 / 2618)), (2, (1 / 2)), (6, (1 / 2)), (10, (1 / 4))]

def x7Wedge17D2K1G1C1 : X7Evidence := .floor [(0, (154832 / 187)), (1, (309681 / 374)), (6, (1 / 2)), (11, (1 / 4))]

def x7Wedge17D2K1G1C2 : X7Evidence := .floor [(0, (124039 / 374)), (1, (62028 / 187)), (4, (1 / 6)), (6, (1 / 2)), (12, (1 / 6))]

def x7Wedge17D2K1G1C3 : X7Evidence := .floor [(0, (62453 / 748)), (1, (62487 / 748)), (4, (1 / 4)), (6, (1 / 2)), (13, (1 / 8))]

def x7Wedge17D2K1G1C4 : X7Evidence := .shell [(0, (2936513 / 27200)), (1, (5881563 / 54400)), (3, (7 / 4))] [[(1, (153301 / 598400)), (3, (1 / 4))], [(0, (5727897 / 2123822)), (3, (856800 / 1061911)), (4, (18462709 / 4247644)), (5, (5719777 / 4247644)), (7, (15518443 / 2123822))], [(1, (349141 / 119680)), (3, (5 / 4)), (5, 1), (6, 1)], [(1, (50625 / 106699)), (2, (18207 / 213398)), (4, (1129443 / 213398)), (5, (916045 / 213398)), (7, (150945 / 106699))]]

def x7Wedge17D2K1G1C5 : X7Evidence := .floor [(0, (37099 / 299200)), (3, (1 / 2)), (4, (37574089 / 99000000)), (13, (2025911 / 39600000)), (14, (449089 / 49500000))]

def x7Wedge17D2K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge17D2K1G1C0
  | 1 => x7Wedge17D2K1G1C0
  | 2 => x7Wedge17D2K1G1C0
  | 3 => x7Wedge17D2K1G1C1
  | 4 => x7Wedge17D2K1G1C1
  | 5 => x7Wedge17D2K1G1C2
  | 6 => x7Wedge17D2K1G1C2
  | 7 => x7Wedge17D2K1G1C3
  | 8 => x7Wedge17D2K1G1C3
  | 9 => x7Wedge17D2K1G1C4
  | 10 => x7Wedge17D2K1G1C4
  | 11 => x7Wedge17D2K1G1C5
  | _ => .floor []

def x7Wedge17D2K2G2C0 : X7Evidence := .floor [(0, (28125 / 138248)), (4, (34103 / 138248)), (6, (34715 / 138248)), (10, (153 / 138248))]

def x7Wedge17D2K2G2C1 : X7Evidence := .floor [(0, (36818271 / 181988444)), (3, (61200 / 45497111)), (4, (44762711 / 181988444)), (6, (45741911 / 181988444)), (11, (61200 / 45497111))]

def x7Wedge17D2K2G2C2 : X7Evidence := .floor [(0, (1301661 / 6490004)), (3, (61200 / 17847511)), (4, (17480311 / 71390044)), (6, (17969911 / 71390044)), (12, (30600 / 17847511))]

def x7Wedge17D2K2G2C3 : X7Evidence := .floor [(0, (20454813 / 103571732)), (3, (183600 / 25892933)), (4, (25158533 / 103571732)), (6, (26137733 / 103571732)), (13, (61200 / 25892933))]

def x7Wedge17D2K2G2C4 : X7Evidence := .floor [(0, (3068271 / 16090844)), (3, (61200 / 4022711)), (4, (3839111 / 16090844)), (6, (4083911 / 16090844)), (14, (15300 / 4022711))]

def x7Wedge17D2K2G2C5 : X7Evidence := .floor [(0, (368271 / 2172764)), (3, (61200 / 543191)), (4, (506471 / 2172764)), (6, (457511 / 2172764)), (14, (3060 / 543191))]

def x7Wedge17D2K2G2C6 : X7Evidence := .floor [(0, (368271 / 2172764)), (3, (61200 / 543191)), (4, (506471 / 2172764)), (6, (457511 / 2172764)), (14, (3060 / 543191))]

def x7Wedge17D2K2G2C7 : X7Evidence := .floor [(0, (368271 / 2172764)), (3, (61200 / 543191)), (4, (506471 / 2172764)), (6, (457511 / 2172764)), (14, (3060 / 543191))]

def x7Wedge17D2K2G2 : ℕ → X7Evidence
  | 0 => x7Wedge17D2K2G2C0
  | 1 => x7Wedge17D2K2G2C0
  | 2 => x7Wedge17D2K2G2C0
  | 3 => x7Wedge17D2K2G2C0
  | 4 => x7Wedge17D2K2G2C0
  | 5 => x7Wedge17D2K2G2C1
  | 6 => x7Wedge17D2K2G2C2
  | 7 => x7Wedge17D2K2G2C3
  | 8 => x7Wedge17D2K2G2C4
  | 9 => x7Wedge17D2K2G2C5
  | 10 => x7Wedge17D2K2G2C6
  | 11 => x7Wedge17D2K2G2C7
  | _ => .floor []

def x7Wedge17D2K2G1C0 : X7Evidence := .floor [(0, (28125 / 138248)), (4, (34103 / 138248)), (6, (34715 / 138248)), (10, (153 / 138248))]

def x7Wedge17D2K2G1C1 : X7Evidence := .floor [(0, (1301661 / 6490004)), (3, (61200 / 17847511)), (4, (17480311 / 71390044)), (6, (17969911 / 71390044)), (11, (30600 / 17847511))]

def x7Wedge17D2K2G1C2 : X7Evidence := .floor [(0, (3068271 / 16090844)), (3, (61200 / 4022711)), (4, (3839111 / 16090844)), (6, (4083911 / 16090844)), (12, (15300 / 4022711))]

def x7Wedge17D2K2G1C3 : X7Evidence := .floor [(0, (368271 / 2172764)), (3, (61200 / 543191)), (4, (506471 / 2172764)), (6, (457511 / 2172764)), (12, (3060 / 543191))]

def x7Wedge17D2K2G1C4 : X7Evidence := .floor [(0, (368271 / 2172764)), (3, (61200 / 543191)), (4, (506471 / 2172764)), (6, (457511 / 2172764)), (12, (3060 / 543191))]

def x7Wedge17D2K2G1 : ℕ → X7Evidence
  | 0 => x7Wedge17D2K2G1C0
  | 1 => x7Wedge17D2K2G1C0
  | 2 => x7Wedge17D2K2G1C0
  | 3 => x7Wedge17D2K2G1C0
  | 4 => x7Wedge17D2K2G1C0
  | 5 => x7Wedge17D2K2G1C1
  | 6 => x7Wedge17D2K2G1C1
  | 7 => x7Wedge17D2K2G1C2
  | 8 => x7Wedge17D2K2G1C2
  | 9 => x7Wedge17D2K2G1C3
  | 10 => x7Wedge17D2K2G1C3
  | 11 => x7Wedge17D2K2G1C4
  | _ => .floor []

def x7Wedge17D3K1G3C0 : X7Evidence := .floor [(0, (431969 / 561)), (1, (143967 / 187)), (6, (1 / 3)), (10, (1 / 6))]

def x7Wedge17D3K1G3C1 : X7Evidence := .floor [(0, (246344 / 561)), (1, (82092 / 187)), (4, (1 / 9)), (6, (1 / 3)), (11, (1 / 9))]

def x7Wedge17D3K1G3C2 : X7Evidence := .floor [(0, (307063 / 1122)), (1, (102309 / 374)), (4, (1 / 6)), (6, (1 / 3)), (12, (1 / 12))]

def x7Wedge17D3K1G3C3 : X7Evidence := .floor [(0, (97844 / 561)), (1, (32592 / 187)), (4, (1 / 5)), (6, (1 / 3)), (13, (1 / 15))]

def x7Wedge17D3K1G3C4 : X7Evidence := .floor [(0, (60719 / 561)), (1, (20217 / 187)), (4, (2 / 9)), (6, (1 / 3)), (14, (1 / 18))]

def x7Wedge17D3K1G3C5 : X7Evidence := .floor [(0, (239408 / 3927)), (1, (79644 / 1309)), (4, (5 / 21)), (6, (1 / 3)), (15, (1 / 21))]

def x7Wedge17D3K1G3C6 : X7Evidence := .floor [(1, (175495 / 2052988)), (3, (65921000 / 80700543)), (4, (4624073 / 23057298)), (15, (1 / 21)), (16, (6060319 / 322802172))]

def x7Wedge17D3K1G3C7 : X7Evidence := .floor [(0, (1033 / 74800)), (3, (2 / 3)), (4, (6085363 / 24750000)), (15, (102137 / 6187500)), (16, (1347541 / 49500000))]

def x7Wedge17D3K1G3C8 : X7Evidence := .floor [(0, (1033 / 74800)), (3, (2 / 3)), (4, (6085363 / 24750000)), (15, (102137 / 6187500)), (16, (1347541 / 49500000))]

def x7Wedge17D3K1G3C9 : X7Evidence := .floor [(0, (1033 / 74800)), (3, (2 / 3)), (4, (6085363 / 24750000)), (15, (102137 / 6187500)), (16, (1347541 / 49500000))]

def x7Wedge17D3K1G3 : ℕ → X7Evidence
  | 0 => x7Wedge17D3K1G3C0
  | 1 => x7Wedge17D3K1G3C0
  | 2 => x7Wedge17D3K1G3C0
  | 3 => x7Wedge17D3K1G3C1
  | 4 => x7Wedge17D3K1G3C2
  | 5 => x7Wedge17D3K1G3C3
  | 6 => x7Wedge17D3K1G3C4
  | 7 => x7Wedge17D3K1G3C5
  | 8 => x7Wedge17D3K1G3C6
  | 9 => x7Wedge17D3K1G3C7
  | 10 => x7Wedge17D3K1G3C8
  | 11 => x7Wedge17D3K1G3C9
  | _ => .floor []

def x7Wedge17D3K1G1C0 : X7Evidence := .floor [(0, (246344 / 561)), (1, (82092 / 187)), (4, (1 / 9)), (6, (1 / 3)), (10, (1 / 9))]

def x7Wedge17D3K1G1C1 : X7Evidence := .floor [(0, (60719 / 561)), (1, (20217 / 187)), (4, (2 / 9)), (6, (1 / 3)), (11, (1 / 18))]

def x7Wedge17D3K1G1C2 : X7Evidence := .floor [(0, (363676 / 3593733)), (3, (108800 / 3593733)), (4, (8167777 / 32343597)), (6, (1 / 3)), (12, (1306711 / 32343597))]

def x7Wedge17D3K1G1C3 : X7Evidence := .floor [(0, (2091137 / 9883599)), (3, (625600 / 9883599)), (4, (27037375 / 88952391)), (6, (1987822 / 9883599)), (12, (1306711 / 88952391))]

def x7Wedge17D3K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge17D3K1G1C0
  | 1 => x7Wedge17D3K1G1C0
  | 2 => x7Wedge17D3K1G1C0
  | 3 => x7Wedge17D3K1G1C0
  | 4 => x7Wedge17D3K1G1C1
  | 5 => x7Wedge17D3K1G1C1
  | 6 => x7Wedge17D3K1G1C1
  | 7 => x7Wedge17D3K1G1C2
  | 8 => x7Wedge17D3K1G1C2
  | 9 => x7Wedge17D3K1G1C2
  | 10 => x7Wedge17D3K1G1C3
  | 11 => x7Wedge17D3K1G1C3
  | _ => .floor []

def x7Wedge17D4K1G4C0 : X7Evidence := .floor [(0, (1196973 / 5881172)), (3, (6800 / 4410879)), (4, (4383679 / 17643516)), (6, (1 / 4)), (10, (3400 / 4410879))]

def x7Wedge17D4K1G4C1 : X7Evidence := .floor [(0, (6272757 / 30930548)), (3, (1200 / 454861)), (4, (451661 / 1819444)), (6, (1 / 4)), (11, (400 / 454861))]

def x7Wedge17D4K1G4C2 : X7Evidence := .floor [(0, (1340919 / 6643516)), (3, (6800 / 1660879)), (4, (1647279 / 6643516)), (6, (1 / 4)), (12, (1700 / 1660879))]

def x7Wedge17D4K1G4C3 : X7Evidence := .floor [(0, (98991 / 493724)), (3, (6800 / 1110879)), (4, (1099999 / 4443516)), (6, (1 / 4)), (13, (1360 / 1110879))]

def x7Wedge17D4K1G4C4 : X7Evidence := .floor [(0, (1772757 / 8930548)), (3, (20400 / 2232637)), (4, (2205437 / 8930548)), (6, (1 / 4)), (14, (3400 / 2232637))]

def x7Wedge17D4K1G4C5 : X7Evidence := .floor [(0, (2636433 / 13504612)), (3, (47600 / 3376153)), (4, (3321753 / 13504612)), (6, (1 / 4)), (15, (6800 / 3376153))]

def x7Wedge17D4K1G4C6 : X7Evidence := .floor [(1, (779585 / 16423904)), (3, (61280375 / 80700543)), (4, (32507587 / 184458384)), (15, (1 / 28)), (16, (3019871 / 2582417376))]

def x7Wedge17D4K1G4C7 : X7Evidence := .floor [(1, (24703 / 598400)), (3, (3 / 4)), (4, (159538553 / 891000000)), (15, (7523947 / 222750000)), (16, (3019871 / 1782000000))]

def x7Wedge17D4K1G4C8 : X7Evidence := .floor [(1, (24703 / 598400)), (3, (3 / 4)), (4, (159538553 / 891000000)), (15, (7523947 / 222750000)), (16, (3019871 / 1782000000))]

def x7Wedge17D4K1G4C9 : X7Evidence := .floor [(1, (24703 / 598400)), (3, (3 / 4)), (4, (159538553 / 891000000)), (15, (7523947 / 222750000)), (16, (3019871 / 1782000000))]

def x7Wedge17D4K1G4 : ℕ → X7Evidence
  | 0 => x7Wedge17D4K1G4C0
  | 1 => x7Wedge17D4K1G4C0
  | 2 => x7Wedge17D4K1G4C0
  | 3 => x7Wedge17D4K1G4C1
  | 4 => x7Wedge17D4K1G4C2
  | 5 => x7Wedge17D4K1G4C3
  | 6 => x7Wedge17D4K1G4C4
  | 7 => x7Wedge17D4K1G4C5
  | 8 => x7Wedge17D4K1G4C6
  | 9 => x7Wedge17D4K1G4C7
  | 10 => x7Wedge17D4K1G4C8
  | 11 => x7Wedge17D4K1G4C9
  | _ => .floor []

def x7Wedge17D4K1G1C0 : X7Evidence := .floor [(0, (1340919 / 6643516)), (3, (6800 / 1660879)), (4, (1647279 / 6643516)), (6, (1 / 4)), (10, (1700 / 1660879))]

def x7Wedge17D4K1G1C1 : X7Evidence := .floor [(0, (6543 / 34652)), (3, (6800 / 285879)), (4, (279079 / 1143516)), (6, (1 / 4)), (11, (850 / 285879))]

def x7Wedge17D4K1G1C2 : X7Evidence := .floor [(0, (1329813 / 7678132)), (3, (183600 / 1919533)), (4, (1858333 / 7678132)), (6, (1674733 / 7678132)), (11, (7650 / 1919533))]

def x7Wedge17D4K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge17D4K1G1C0
  | 1 => x7Wedge17D4K1G1C0
  | 2 => x7Wedge17D4K1G1C0
  | 3 => x7Wedge17D4K1G1C0
  | 4 => x7Wedge17D4K1G1C0
  | 5 => x7Wedge17D4K1G1C1
  | 6 => x7Wedge17D4K1G1C1
  | 7 => x7Wedge17D4K1G1C1
  | 8 => x7Wedge17D4K1G1C1
  | 9 => x7Wedge17D4K1G1C2
  | 10 => x7Wedge17D4K1G1C2
  | 11 => x7Wedge17D4K1G1C2
  | _ => .floor []

def x7Wedge17D4K1G2C0 : X7Evidence := .floor [(0, (1196973 / 5881172)), (3, (6800 / 4410879)), (4, (4383679 / 17643516)), (6, (1 / 4)), (10, (3400 / 4410879))]

def x7Wedge17D4K1G2C1 : X7Evidence := .floor [(0, (1340919 / 6643516)), (3, (6800 / 1660879)), (4, (1647279 / 6643516)), (6, (1 / 4)), (11, (1700 / 1660879))]

def x7Wedge17D4K1G2C2 : X7Evidence := .floor [(0, (1772757 / 8930548)), (3, (20400 / 2232637)), (4, (2205437 / 8930548)), (6, (1 / 4)), (12, (3400 / 2232637))]

def x7Wedge17D4K1G2C3 : X7Evidence := .floor [(0, (6543 / 34652)), (3, (6800 / 285879)), (4, (279079 / 1143516)), (6, (1 / 4)), (13, (850 / 285879))]

def x7Wedge17D4K1G2C4 : X7Evidence := .floor [(0, (1329813 / 7678132)), (3, (183600 / 1919533)), (4, (1858333 / 7678132)), (6, (1674733 / 7678132)), (13, (7650 / 1919533))]

def x7Wedge17D4K1G2C5 : X7Evidence := .floor [(0, (1329813 / 7678132)), (3, (183600 / 1919533)), (4, (1858333 / 7678132)), (6, (1674733 / 7678132)), (13, (7650 / 1919533))]

def x7Wedge17D4K1G2 : ℕ → X7Evidence
  | 0 => x7Wedge17D4K1G2C0
  | 1 => x7Wedge17D4K1G2C0
  | 2 => x7Wedge17D4K1G2C0
  | 3 => x7Wedge17D4K1G2C1
  | 4 => x7Wedge17D4K1G2C1
  | 5 => x7Wedge17D4K1G2C2
  | 6 => x7Wedge17D4K1G2C2
  | 7 => x7Wedge17D4K1G2C3
  | 8 => x7Wedge17D4K1G2C3
  | 9 => x7Wedge17D4K1G2C4
  | 10 => x7Wedge17D4K1G2C4
  | 11 => x7Wedge17D4K1G2C5
  | _ => .floor []

def x7Wedge17D5K1G5C0 : X7Evidence := .floor [(0, (3722749 / 374000)), (1, (7353999 / 748000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge17D5K1G5C1 : X7Evidence := .floor [(0, (3722749 / 374000)), (1, (7353999 / 748000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge17D5K1G5C2 : X7Evidence := .floor [(0, (3722749 / 374000)), (1, (7353999 / 748000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge17D5K1G5C3 : X7Evidence := .floor [(0, (3722749 / 374000)), (1, (7353999 / 748000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge17D5K1G5C4 : X7Evidence := .floor [(0, (3722749 / 374000)), (1, (7353999 / 748000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge17D5K1G5C5 : X7Evidence := .floor [(0, (3722749 / 374000)), (1, (7353999 / 748000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge17D5K1G5C6 : X7Evidence := .floor [(0, (3722749 / 374000)), (1, (7353999 / 748000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge17D5K1G5C7 : X7Evidence := .floor [(0, (3722749 / 374000)), (1, (7353999 / 748000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge17D5K1G5C8 : X7Evidence := .floor [(0, (3722749 / 374000)), (1, (7353999 / 748000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge17D5K1G5C9 : X7Evidence := .floor [(0, (3722749 / 374000)), (1, (7353999 / 748000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge17D5K1G5 : ℕ → X7Evidence
  | 0 => x7Wedge17D5K1G5C0
  | 1 => x7Wedge17D5K1G5C0
  | 2 => x7Wedge17D5K1G5C0
  | 3 => x7Wedge17D5K1G5C1
  | 4 => x7Wedge17D5K1G5C2
  | 5 => x7Wedge17D5K1G5C3
  | 6 => x7Wedge17D5K1G5C4
  | 7 => x7Wedge17D5K1G5C5
  | 8 => x7Wedge17D5K1G5C6
  | 9 => x7Wedge17D5K1G5C7
  | 10 => x7Wedge17D5K1G5C8
  | 11 => x7Wedge17D5K1G5C9
  | _ => .floor []

def x7Wedge17D5K1G1C0 : X7Evidence := .floor [(0, (3722749 / 374000)), (1, (7353999 / 748000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge17D5K1G1C1 : X7Evidence := .floor [(0, (3722749 / 374000)), (1, (7353999 / 748000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge17D5K1G1C2 : X7Evidence := .floor [(0, (3722749 / 374000)), (1, (7353999 / 748000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge17D5K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge17D5K1G1C0
  | 1 => x7Wedge17D5K1G1C0
  | 2 => x7Wedge17D5K1G1C0
  | 3 => x7Wedge17D5K1G1C0
  | 4 => x7Wedge17D5K1G1C0
  | 5 => x7Wedge17D5K1G1C0
  | 6 => x7Wedge17D5K1G1C1
  | 7 => x7Wedge17D5K1G1C1
  | 8 => x7Wedge17D5K1G1C1
  | 9 => x7Wedge17D5K1G1C1
  | 10 => x7Wedge17D5K1G1C1
  | 11 => x7Wedge17D5K1G1C2
  | _ => .floor []

def x7Wedge17Cases : X7Type → ℕ → X7Evidence
  | ⟨1, 1, 0⟩ => x7Wedge17D1K1G1
  | ⟨1, 2, 0⟩ => x7Wedge17D1K2G1
  | ⟨1, 3, 0⟩ => x7Wedge17D1K3G1
  | ⟨1, 4, 0⟩ => x7Wedge17D1K4G1
  | ⟨1, 5, 0⟩ => x7Wedge17D1K5G1
  | ⟨2, 1, 0⟩ => x7Wedge17D2K1G2
  | ⟨2, 1, 1⟩ => x7Wedge17D2K1G1
  | ⟨2, 2, 0⟩ => x7Wedge17D2K2G2
  | ⟨2, 2, 1⟩ => x7Wedge17D2K2G1
  | ⟨3, 1, 0⟩ => x7Wedge17D3K1G3
  | ⟨3, 1, 1⟩ => x7Wedge17D3K1G1
  | ⟨3, 1, 2⟩ => x7Wedge17D3K1G1
  | ⟨4, 1, 0⟩ => x7Wedge17D4K1G4
  | ⟨4, 1, 1⟩ => x7Wedge17D4K1G1
  | ⟨4, 1, 2⟩ => x7Wedge17D4K1G2
  | ⟨4, 1, 3⟩ => x7Wedge17D4K1G1
  | ⟨5, 1, 0⟩ => x7Wedge17D5K1G5
  | ⟨5, 1, 1⟩ => x7Wedge17D5K1G1
  | ⟨5, 1, 2⟩ => x7Wedge17D5K1G1
  | ⟨5, 1, 3⟩ => x7Wedge17D5K1G1
  | ⟨5, 1, 4⟩ => x7Wedge17D5K1G1
  | _ => fun _ => .floor []

theorem x7Wedge17Cases_ok : ∀ ty ∈ x7Types, ∀ q ≤ 11,
    (x7Wedge17Cases ty q).ok x7Wedge17Cell ty q = true := by
  intro ty hty q hq
  simp only [x7Types, List.mem_cons, List.not_mem_nil, or_false] at hty
  rcases hty with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> interval_cases q <;> decide +kernel

def x7Wedge17Strip : X7Strip x7Types := ⟨x7Wedge17Cell, x7Wedge17Cases, x7Wedge17Cases_ok⟩

end Erdos361.Certificates.Row24Signed
