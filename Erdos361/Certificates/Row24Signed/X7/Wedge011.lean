module

public import Erdos361.Certificates.Row24Signed.X7Checker
import Mathlib.Tactic.IntervalCases

/-! # Donor cuts for the lower packing wedge -/

@[expose] public section

namespace Erdos361.Certificates.Row24Signed

def x7Wedge11Cell : Cell := ⟨(7432 / 16875), (44609 / 101250), (18 / 77), (-24 / 77), (-3277847 / 17000000), (8991 / 13600), 0⟩

def x7Wedge11D1K1G1C0 : X7Evidence := .floor [(0, (402795 / 187)), (1, (2821095 / 1309)), (2, 2), (6, 1), (10, (1 / 2))]

def x7Wedge11D1K1G1C1 : X7Evidence := .floor [(0, (349089 / 187)), (1, (2444949 / 1309)), (2, (3 / 2)), (6, 1), (11, (1 / 2))]

def x7Wedge11D1K1G1C2 : X7Evidence := .floor [(0, (26853 / 17)), (1, (188073 / 119)), (2, 1), (6, 1), (12, (1 / 2))]

def x7Wedge11D1K1G1C3 : X7Evidence := .floor [(0, (241677 / 187)), (1, (1692657 / 1309)), (2, (1 / 2)), (6, 1), (13, (1 / 2))]

def x7Wedge11D1K1G1C4 : X7Evidence := .floor [(0, (187971 / 187)), (1, (188073 / 187)), (6, 1), (14, (1 / 2))]

def x7Wedge11D1K1G1C5 : X7Evidence := .floor [(0, (758922 / 1309)), (1, (759636 / 1309)), (4, (1 / 7)), (6, 1), (15, (3 / 7))]

def x7Wedge11D1K1G1C6 : X7Evidence := .floor [(1, (399935 / 1052912)), (3, (13059250 / 10347183)), (4, (8252065 / 20694366)), (15, (1 / 7)), (16, (6529625 / 41388732))]

def x7Wedge11D1K1G1C7 : X7Evidence := .floor [(1, (30900665 / 85194208)), (3, (1742375 / 1409463)), (4, (24116501 / 50740668)), (16, (1 / 8)), (17, (1742375 / 12685167))]

def x7Wedge11D1K1G1C8 : X7Evidence := .floor [(1, (5045 / 16984)), (3, (195500 / 171963)), (4, (94649 / 171963)), (17, (1 / 9)), (18, (19550 / 171963))]

def x7Wedge11D1K1G1C9 : X7Evidence := .floor [(0, (5 / 11)), (4, (29011 / 37125)), (17, (689 / 7425)), (18, (68 / 4125))]

def x7Wedge11D1K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge11D1K1G1C0
  | 1 => x7Wedge11D1K1G1C0
  | 2 => x7Wedge11D1K1G1C0
  | 3 => x7Wedge11D1K1G1C1
  | 4 => x7Wedge11D1K1G1C2
  | 5 => x7Wedge11D1K1G1C3
  | 6 => x7Wedge11D1K1G1C4
  | 7 => x7Wedge11D1K1G1C5
  | 8 => x7Wedge11D1K1G1C6
  | 9 => x7Wedge11D1K1G1C7
  | 10 => x7Wedge11D1K1G1C8
  | 11 => x7Wedge11D1K1G1C9
  | _ => .floor []

def x7Wedge11D1K2G1C0 : X7Evidence := .floor [(1, (151875 / 396487)), (2, 1), (4, (23918 / 56641)), (6, (29788 / 56641)), (10, (2935 / 113282))]

def x7Wedge11D1K2G1C1 : X7Evidence := .floor [(0, (209392 / 561)), (1, (489199 / 1309)), (2, (5 / 6)), (6, (2 / 3)), (11, (1 / 6))]

def x7Wedge11D1K2G1C2 : X7Evidence := .floor [(0, (9158 / 33)), (1, (21401 / 77)), (2, (2 / 3)), (6, (2 / 3)), (12, (1 / 6))]

def x7Wedge11D1K2G1C3 : X7Evidence := .floor [(0, (101980 / 561)), (1, (238435 / 1309)), (2, (1 / 2)), (6, (2 / 3)), (13, (1 / 6))]

def x7Wedge11D1K2G1C4 : X7Evidence := .floor [(0, (48274 / 561)), (1, (113053 / 1309)), (2, (1 / 3)), (6, (2 / 3)), (14, (1 / 6))]

def x7Wedge11D1K2G1C5 : X7Evidence := .floor [(1, (1029395 / 10938004)), (3, (983000 / 1184463)), (4, (2401346 / 21715155)), (14, (10257241 / 130290930)), (15, (475373 / 9306495))]

def x7Wedge11D1K2G1C6 : X7Evidence := .floor [(0, (5667472 / 33721897)), (3, (23208800 / 53558307)), (4, (5356031 / 17852769)), (14, (3567349 / 107116614)), (15, (1786679 / 53558307))]

def x7Wedge11D1K2G1C7 : X7Evidence := .floor [(0, (5667472 / 33721897)), (3, (23208800 / 53558307)), (4, (5356031 / 17852769)), (14, (3567349 / 107116614)), (15, (1786679 / 53558307))]

def x7Wedge11D1K2G1 : ℕ → X7Evidence
  | 0 => x7Wedge11D1K2G1C0
  | 1 => x7Wedge11D1K2G1C0
  | 2 => x7Wedge11D1K2G1C0
  | 3 => x7Wedge11D1K2G1C0
  | 4 => x7Wedge11D1K2G1C0
  | 5 => x7Wedge11D1K2G1C1
  | 6 => x7Wedge11D1K2G1C2
  | 7 => x7Wedge11D1K2G1C3
  | 8 => x7Wedge11D1K2G1C4
  | 9 => x7Wedge11D1K2G1C5
  | 10 => x7Wedge11D1K2G1C6
  | 11 => x7Wedge11D1K2G1C7
  | _ => .floor []

def x7Wedge11D1K3G1C0 : X7Evidence := .floor [(1, (16875 / 607558)), (2, (31915 / 86794)), (4, (11482 / 43397)), (6, (31915 / 86794)), (10, (8951 / 520764))]

def x7Wedge11D1K3G1C1 : X7Evidence := .floor [(1, (16875 / 419587)), (2, (128833 / 359646)), (4, (14013 / 59941)), (6, (22964 / 59941)), (11, (8951 / 359646))]

def x7Wedge11D1K3G1C2 : X7Evidence := .floor [(1, (16875 / 231616)), (2, (1 / 3)), (4, (2531 / 16544)), (6, (14013 / 33088)), (12, (8951 / 198528))]

def x7Wedge11D1K3G1C3 : X7Evidence := .floor [(0, (52 / 546227)), (3, (5367200 / 7807833)), (4, (577 / 7807833)), (12, (975907 / 15615666)), (13, (54185 / 2602611))]

def x7Wedge11D1K3G1C4 : X7Evidence := .floor [(0, (429449 / 5007299)), (3, (13308800 / 23858307)), (4, (2759293 / 23858307)), (12, (1135814 / 23858307)), (13, (54185 / 7952769))]

def x7Wedge11D1K3G1C5 : X7Evidence := .floor [(0, (429449 / 5007299)), (3, (13308800 / 23858307)), (4, (2759293 / 23858307)), (12, (1135814 / 23858307)), (13, (54185 / 7952769))]

def x7Wedge11D1K3G1 : ℕ → X7Evidence
  | 0 => x7Wedge11D1K3G1C0
  | 1 => x7Wedge11D1K3G1C0
  | 2 => x7Wedge11D1K3G1C0
  | 3 => x7Wedge11D1K3G1C0
  | 4 => x7Wedge11D1K3G1C0
  | 5 => x7Wedge11D1K3G1C0
  | 6 => x7Wedge11D1K3G1C0
  | 7 => x7Wedge11D1K3G1C1
  | 8 => x7Wedge11D1K3G1C2
  | 9 => x7Wedge11D1K3G1C3
  | 10 => x7Wedge11D1K3G1C4
  | 11 => x7Wedge11D1K3G1C5
  | _ => .floor []

def x7Wedge11D1K4G1C0 : X7Evidence := .floor [(0, (16875 / 112148)), (2, (1428 / 28037)), (4, (20897 / 112148)), (6, (32321 / 112148)), (10, (357 / 28037))]

def x7Wedge11D1K4G1C1 : X7Evidence := .floor [(0, (614439 / 6514420)), (3, (146880 / 325721)), (4, (80921 / 1302884)), (6, (80921 / 1302884)), (10, (12240 / 325721))]

def x7Wedge11D1K4G1C2 : X7Evidence := .floor [(0, (614439 / 6514420)), (3, (146880 / 325721)), (4, (80921 / 1302884)), (6, (80921 / 1302884)), (10, (12240 / 325721))]

def x7Wedge11D1K4G1C3 : X7Evidence := .floor [(0, (614439 / 6514420)), (3, (146880 / 325721)), (4, (80921 / 1302884)), (6, (80921 / 1302884)), (10, (12240 / 325721))]

def x7Wedge11D1K4G1 : ℕ → X7Evidence
  | 0 => x7Wedge11D1K4G1C0
  | 1 => x7Wedge11D1K4G1C0
  | 2 => x7Wedge11D1K4G1C0
  | 3 => x7Wedge11D1K4G1C0
  | 4 => x7Wedge11D1K4G1C0
  | 5 => x7Wedge11D1K4G1C0
  | 6 => x7Wedge11D1K4G1C0
  | 7 => x7Wedge11D1K4G1C0
  | 8 => x7Wedge11D1K4G1C0
  | 9 => x7Wedge11D1K4G1C1
  | 10 => x7Wedge11D1K4G1C2
  | 11 => x7Wedge11D1K4G1C3
  | _ => .floor []

def x7Wedge11D1K5G1C0 : X7Evidence := .floor [(0, (862063 / 93500)), (1, (1361001 / 149600)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge11D1K5G1C1 : X7Evidence := .floor [(0, (862063 / 93500)), (1, (1361001 / 149600)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge11D1K5G1 : ℕ → X7Evidence
  | 0 => x7Wedge11D1K5G1C0
  | 1 => x7Wedge11D1K5G1C0
  | 2 => x7Wedge11D1K5G1C0
  | 3 => x7Wedge11D1K5G1C0
  | 4 => x7Wedge11D1K5G1C0
  | 5 => x7Wedge11D1K5G1C0
  | 6 => x7Wedge11D1K5G1C0
  | 7 => x7Wedge11D1K5G1C0
  | 8 => x7Wedge11D1K5G1C0
  | 9 => x7Wedge11D1K5G1C0
  | 10 => x7Wedge11D1K5G1C0
  | 11 => x7Wedge11D1K5G1C1
  | _ => .floor []

def x7Wedge11D2K1G2C0 : X7Evidence := .floor [(0, (208589 / 187)), (1, (2920773 / 2618)), (2, (1 / 2)), (6, (1 / 2)), (10, (1 / 4))]

def x7Wedge11D2K1G2C1 : X7Evidence := .floor [(0, (181736 / 187)), (1, (2544627 / 2618)), (2, (1 / 4)), (6, (1 / 2)), (11, (1 / 4))]

def x7Wedge11D2K1G2C2 : X7Evidence := .floor [(0, (154883 / 187)), (1, (309783 / 374)), (6, (1 / 2)), (12, (1 / 4))]

def x7Wedge11D2K1G2C3 : X7Evidence := .floor [(0, (198391 / 374)), (1, (99204 / 187)), (4, (1 / 10)), (6, (1 / 2)), (13, (1 / 5))]

def x7Wedge11D2K1G2C4 : X7Evidence := .floor [(0, (124141 / 374)), (1, (62079 / 187)), (4, (1 / 6)), (6, (1 / 2)), (14, (1 / 6))]

def x7Wedge11D2K1G2C5 : X7Evidence := .floor [(0, (497737 / 2618)), (1, (248928 / 1309)), (4, (3 / 14)), (6, (1 / 2)), (15, (1 / 7))]

def x7Wedge11D2K1G2C6 : X7Evidence := .floor [(1, (1326355 / 8423296)), (3, (38315125 / 41388732)), (4, (41506001 / 165554928)), (15, (1 / 14)), (16, (17620759 / 331109856))]

def x7Wedge11D2K1G2C7 : X7Evidence := .floor [(0, (2359 / 34376584)), (3, (521300 / 758307)), (4, (18199945 / 54598104)), (16, (1 / 16)), (17, (284293 / 13649526))]

def x7Wedge11D2K1G2C8 : X7Evidence := .floor [(0, (37099 / 299200)), (3, (1 / 2)), (4, (22559293 / 59400000)), (16, (540707 / 13200000)), (17, (284293 / 14850000))]

def x7Wedge11D2K1G2C9 : X7Evidence := .floor [(0, (37099 / 299200)), (3, (1 / 2)), (4, (22559293 / 59400000)), (16, (540707 / 13200000)), (17, (284293 / 14850000))]

def x7Wedge11D2K1G2 : ℕ → X7Evidence
  | 0 => x7Wedge11D2K1G2C0
  | 1 => x7Wedge11D2K1G2C0
  | 2 => x7Wedge11D2K1G2C0
  | 3 => x7Wedge11D2K1G2C1
  | 4 => x7Wedge11D2K1G2C2
  | 5 => x7Wedge11D2K1G2C3
  | 6 => x7Wedge11D2K1G2C4
  | 7 => x7Wedge11D2K1G2C5
  | 8 => x7Wedge11D2K1G2C6
  | 9 => x7Wedge11D2K1G2C7
  | 10 => x7Wedge11D2K1G2C8
  | 11 => x7Wedge11D2K1G2C9
  | _ => .floor []

def x7Wedge11D2K1G1C0 : X7Evidence := .floor [(0, (208589 / 187)), (1, (2920773 / 2618)), (2, (1 / 2)), (6, (1 / 2)), (10, (1 / 4))]

def x7Wedge11D2K1G1C1 : X7Evidence := .floor [(0, (154883 / 187)), (1, (309783 / 374)), (6, (1 / 2)), (11, (1 / 4))]

def x7Wedge11D2K1G1C2 : X7Evidence := .floor [(0, (124141 / 374)), (1, (62079 / 187)), (4, (1 / 6)), (6, (1 / 2)), (12, (1 / 6))]

def x7Wedge11D2K1G1C3 : X7Evidence := .floor [(0, (62657 / 748)), (1, (62691 / 748)), (4, (1 / 4)), (6, (1 / 2)), (13, (1 / 8))]

def x7Wedge11D2K1G1C4 : X7Evidence := .floor [(1, (2059745 / 2309824)), (3, (700375 / 343926)), (4, (465797 / 6878520)), (13, (1 / 16)), (14, (132103 / 859815))]

def x7Wedge11D2K1G1C5 : X7Evidence := .floor [(0, (37099 / 299200)), (3, (1 / 2)), (4, (22559293 / 59400000)), (13, (1200707 / 23760000)), (14, (284293 / 29700000))]

def x7Wedge11D2K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge11D2K1G1C0
  | 1 => x7Wedge11D2K1G1C0
  | 2 => x7Wedge11D2K1G1C0
  | 3 => x7Wedge11D2K1G1C1
  | 4 => x7Wedge11D2K1G1C1
  | 5 => x7Wedge11D2K1G1C2
  | 6 => x7Wedge11D2K1G1C2
  | 7 => x7Wedge11D2K1G1C3
  | 8 => x7Wedge11D2K1G1C3
  | 9 => x7Wedge11D2K1G1C4
  | 10 => x7Wedge11D2K1G1C4
  | 11 => x7Wedge11D2K1G1C5
  | _ => .floor []

def x7Wedge11D2K2G2C0 : X7Evidence := .floor [(0, (84375 / 415492)), (4, (102037 / 415492)), (6, (104485 / 415492)), (10, (153 / 103873))]

def x7Wedge11D2K2G2C1 : X7Evidence := .floor [(0, (110454813 / 547953340)), (3, (48960 / 27397667)), (4, (26810147 / 109590668)), (6, (27593507 / 109590668)), (11, (48960 / 27397667))]

def x7Wedge11D2K2G2C2 : X7Evidence := .floor [(0, (3904983 / 19596340)), (3, (48960 / 10777987)), (4, (10484227 / 43111948)), (6, (10875907 / 43111948)), (12, (24480 / 10777987))]

def x7Wedge11D2K2G2C3 : X7Evidence := .floor [(0, (61364439 / 314285620)), (3, (146880 / 15714281)), (4, (15126761 / 62857124)), (6, (15910121 / 62857124)), (13, (48960 / 15714281))]

def x7Wedge11D2K2G2C4 : X7Evidence := .floor [(0, (9204813 / 49362940)), (3, (48960 / 2468147)), (4, (2321267 / 9872588)), (6, (2517107 / 9872588)), (14, (12240 / 2468147))]

def x7Wedge11D2K2G2C5 : X7Evidence := .floor [(0, (1104813 / 6890620)), (3, (48960 / 344531)), (4, (315155 / 1378124)), (6, (275987 / 1378124)), (14, (2448 / 344531))]

def x7Wedge11D2K2G2C6 : X7Evidence := .floor [(0, (1104813 / 6890620)), (3, (48960 / 344531)), (4, (315155 / 1378124)), (6, (275987 / 1378124)), (14, (2448 / 344531))]

def x7Wedge11D2K2G2C7 : X7Evidence := .floor [(0, (1104813 / 6890620)), (3, (48960 / 344531)), (4, (315155 / 1378124)), (6, (275987 / 1378124)), (14, (2448 / 344531))]

def x7Wedge11D2K2G2 : ℕ → X7Evidence
  | 0 => x7Wedge11D2K2G2C0
  | 1 => x7Wedge11D2K2G2C0
  | 2 => x7Wedge11D2K2G2C0
  | 3 => x7Wedge11D2K2G2C0
  | 4 => x7Wedge11D2K2G2C0
  | 5 => x7Wedge11D2K2G2C1
  | 6 => x7Wedge11D2K2G2C2
  | 7 => x7Wedge11D2K2G2C3
  | 8 => x7Wedge11D2K2G2C4
  | 9 => x7Wedge11D2K2G2C5
  | 10 => x7Wedge11D2K2G2C6
  | 11 => x7Wedge11D2K2G2C7
  | _ => .floor []

def x7Wedge11D2K2G1C0 : X7Evidence := .floor [(0, (84375 / 415492)), (4, (102037 / 415492)), (6, (104485 / 415492)), (10, (153 / 103873))]

def x7Wedge11D2K2G1C1 : X7Evidence := .floor [(0, (3904983 / 19596340)), (3, (48960 / 10777987)), (4, (10484227 / 43111948)), (6, (10875907 / 43111948)), (11, (24480 / 10777987))]

def x7Wedge11D2K2G1C2 : X7Evidence := .floor [(0, (9204813 / 49362940)), (3, (48960 / 2468147)), (4, (2321267 / 9872588)), (6, (2517107 / 9872588)), (12, (12240 / 2468147))]

def x7Wedge11D2K2G1C3 : X7Evidence := .floor [(0, (1104813 / 6890620)), (3, (48960 / 344531)), (4, (315155 / 1378124)), (6, (275987 / 1378124)), (12, (2448 / 344531))]

def x7Wedge11D2K2G1C4 : X7Evidence := .floor [(0, (1104813 / 6890620)), (3, (48960 / 344531)), (4, (315155 / 1378124)), (6, (275987 / 1378124)), (12, (2448 / 344531))]

def x7Wedge11D2K2G1 : ℕ → X7Evidence
  | 0 => x7Wedge11D2K2G1C0
  | 1 => x7Wedge11D2K2G1C0
  | 2 => x7Wedge11D2K2G1C0
  | 3 => x7Wedge11D2K2G1C0
  | 4 => x7Wedge11D2K2G1C0
  | 5 => x7Wedge11D2K2G1C1
  | 6 => x7Wedge11D2K2G1C1
  | 7 => x7Wedge11D2K2G1C2
  | 8 => x7Wedge11D2K2G1C2
  | 9 => x7Wedge11D2K2G1C3
  | 10 => x7Wedge11D2K2G1C3
  | 11 => x7Wedge11D2K2G1C4
  | _ => .floor []

def x7Wedge11D3K1G3C0 : X7Evidence := .floor [(0, (431561 / 561)), (1, (143831 / 187)), (6, (1 / 3)), (10, (1 / 6))]

def x7Wedge11D3K1G3C1 : X7Evidence := .floor [(0, (245936 / 561)), (1, (81956 / 187)), (4, (1 / 9)), (6, (1 / 3)), (11, (1 / 9))]

def x7Wedge11D3K1G3C2 : X7Evidence := .floor [(0, (306247 / 1122)), (1, (102037 / 374)), (4, (1 / 6)), (6, (1 / 3)), (12, (1 / 12))]

def x7Wedge11D3K1G3C3 : X7Evidence := .floor [(0, (97436 / 561)), (1, (32456 / 187)), (4, (1 / 5)), (6, (1 / 3)), (13, (1 / 15))]

def x7Wedge11D3K1G3C4 : X7Evidence := .floor [(0, (60311 / 561)), (1, (20081 / 187)), (4, (2 / 9)), (6, (1 / 3)), (14, (1 / 18))]

def x7Wedge11D3K1G3C5 : X7Evidence := .floor [(0, (236552 / 3927)), (1, (78692 / 1309)), (4, (5 / 21)), (6, (1 / 3)), (15, (1 / 21))]

def x7Wedge11D3K1G3C6 : X7Evidence := .floor [(1, (175495 / 2105824)), (3, (8418625 / 10347183)), (4, (8333957 / 41388732)), (15, (1 / 21)), (16, (1520503 / 82777464))]

def x7Wedge11D3K1G3C7 : X7Evidence := .floor [(0, (1033 / 74800)), (3, (2 / 3)), (4, (3651631 / 14850000)), (15, (60869 / 3712500)), (16, (811417 / 29700000))]

def x7Wedge11D3K1G3C8 : X7Evidence := .floor [(0, (1033 / 74800)), (3, (2 / 3)), (4, (3651631 / 14850000)), (15, (60869 / 3712500)), (16, (811417 / 29700000))]

def x7Wedge11D3K1G3C9 : X7Evidence := .floor [(0, (1033 / 74800)), (3, (2 / 3)), (4, (3651631 / 14850000)), (15, (60869 / 3712500)), (16, (811417 / 29700000))]

def x7Wedge11D3K1G3 : ℕ → X7Evidence
  | 0 => x7Wedge11D3K1G3C0
  | 1 => x7Wedge11D3K1G3C0
  | 2 => x7Wedge11D3K1G3C0
  | 3 => x7Wedge11D3K1G3C1
  | 4 => x7Wedge11D3K1G3C2
  | 5 => x7Wedge11D3K1G3C3
  | 6 => x7Wedge11D3K1G3C4
  | 7 => x7Wedge11D3K1G3C5
  | 8 => x7Wedge11D3K1G3C6
  | 9 => x7Wedge11D3K1G3C7
  | 10 => x7Wedge11D3K1G3C8
  | 11 => x7Wedge11D3K1G3C9
  | _ => .floor []

def x7Wedge11D3K1G1C0 : X7Evidence := .floor [(0, (245936 / 561)), (1, (81956 / 187)), (4, (1 / 9)), (6, (1 / 3)), (10, (1 / 9))]

def x7Wedge11D3K1G1C1 : X7Evidence := .floor [(0, (60311 / 561)), (1, (20081 / 187)), (4, (2 / 9)), (6, (1 / 3)), (11, (1 / 18))]

def x7Wedge11D3K1G1C2 : X7Evidence := .floor [(0, (363676 / 3791535)), (3, (87040 / 2274921)), (4, (5134069 / 20474289)), (6, (1 / 3)), (12, (845347 / 20474289))]

def x7Wedge11D3K1G1C3 : X7Evidence := .floor [(0, (2091137 / 10177805)), (3, (500480 / 6106683)), (4, (16629355 / 54960147)), (6, (396738 / 2035561)), (12, (845347 / 54960147))]

def x7Wedge11D3K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge11D3K1G1C0
  | 1 => x7Wedge11D3K1G1C0
  | 2 => x7Wedge11D3K1G1C0
  | 3 => x7Wedge11D3K1G1C0
  | 4 => x7Wedge11D3K1G1C1
  | 5 => x7Wedge11D3K1G1C1
  | 6 => x7Wedge11D3K1G1C1
  | 7 => x7Wedge11D3K1G1C2
  | 8 => x7Wedge11D3K1G1C2
  | 9 => x7Wedge11D3K1G1C2
  | 10 => x7Wedge11D3K1G1C3
  | 11 => x7Wedge11D3K1G1C3
  | _ => .floor []

def x7Wedge11D4K1G4C0 : X7Evidence := .floor [(0, (1196973 / 5890940)), (3, (5440 / 2650923)), (4, (2629163 / 10603692)), (6, (1 / 4)), (10, (2720 / 2650923))]

def x7Wedge11D4K1G4C1 : X7Evidence := .floor [(0, (6272757 / 31018460)), (3, (5440 / 1550923)), (4, (4609249 / 18611076)), (6, (1 / 4)), (11, (5440 / 4652769))]

def x7Wedge11D4K1G4C2 : X7Evidence := .floor [(0, (1340919 / 6672820)), (3, (5440 / 1000923)), (4, (990043 / 4003692)), (6, (1 / 4)), (12, (1360 / 1000923))]

def x7Wedge11D4K1G4C3 : X7Evidence := .floor [(0, (10999 / 55220)), (3, (5440 / 670923)), (4, (662219 / 2683692)), (6, (1 / 4)), (13, (1088 / 670923))]

def x7Wedge11D4K1G4C4 : X7Evidence := .floor [(0, (1772757 / 9018460)), (3, (5440 / 450923)), (4, (1331009 / 5411076)), (6, (1 / 4)), (14, (2720 / 1352769))]

def x7Wedge11D4K1G4C5 : X7Evidence := .floor [(0, (2636433 / 13709740)), (3, (38080 / 2056461)), (4, (2012941 / 8225844)), (6, (1 / 4)), (15, (5440 / 2056461))]

def x7Wedge11D4K1G4C6 : X7Evidence := .floor [(1, (779585 / 16846592)), (3, (62708375 / 82777464)), (4, (58501483 / 331109856)), (15, (1 / 28)), (16, (625277 / 662219712))]

def x7Wedge11D4K1G4C7 : X7Evidence := .floor [(1, (24703 / 598400)), (3, (3 / 4)), (4, (39866111 / 222750000)), (15, (949757 / 27843750)), (16, (625277 / 445500000))]

def x7Wedge11D4K1G4C8 : X7Evidence := .floor [(1, (24703 / 598400)), (3, (3 / 4)), (4, (39866111 / 222750000)), (15, (949757 / 27843750)), (16, (625277 / 445500000))]

def x7Wedge11D4K1G4C9 : X7Evidence := .floor [(1, (24703 / 598400)), (3, (3 / 4)), (4, (39866111 / 222750000)), (15, (949757 / 27843750)), (16, (625277 / 445500000))]

def x7Wedge11D4K1G4 : ℕ → X7Evidence
  | 0 => x7Wedge11D4K1G4C0
  | 1 => x7Wedge11D4K1G4C0
  | 2 => x7Wedge11D4K1G4C0
  | 3 => x7Wedge11D4K1G4C1
  | 4 => x7Wedge11D4K1G4C2
  | 5 => x7Wedge11D4K1G4C3
  | 6 => x7Wedge11D4K1G4C4
  | 7 => x7Wedge11D4K1G4C5
  | 8 => x7Wedge11D4K1G4C6
  | 9 => x7Wedge11D4K1G4C7
  | 10 => x7Wedge11D4K1G4C8
  | 11 => x7Wedge11D4K1G4C9
  | _ => .floor []

def x7Wedge11D4K1G1C0 : X7Evidence := .floor [(0, (1340919 / 6672820)), (3, (5440 / 1000923)), (4, (990043 / 4003692)), (6, (1 / 4)), (10, (1360 / 1000923))]

def x7Wedge11D4K1G1C1 : X7Evidence := .floor [(0, (6543 / 35540)), (3, (5440 / 175923)), (4, (170483 / 703692)), (6, (1 / 4)), (11, (680 / 175923))]

def x7Wedge11D4K1G1C2 : X7Evidence := .floor [(0, (3989439 / 24211220)), (3, (146880 / 1210561)), (4, (1161601 / 4842244)), (6, (1014721 / 4842244)), (11, (6120 / 1210561))]

def x7Wedge11D4K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge11D4K1G1C0
  | 1 => x7Wedge11D4K1G1C0
  | 2 => x7Wedge11D4K1G1C0
  | 3 => x7Wedge11D4K1G1C0
  | 4 => x7Wedge11D4K1G1C0
  | 5 => x7Wedge11D4K1G1C1
  | 6 => x7Wedge11D4K1G1C1
  | 7 => x7Wedge11D4K1G1C1
  | 8 => x7Wedge11D4K1G1C1
  | 9 => x7Wedge11D4K1G1C2
  | 10 => x7Wedge11D4K1G1C2
  | 11 => x7Wedge11D4K1G1C2
  | _ => .floor []

def x7Wedge11D4K1G2C0 : X7Evidence := .floor [(0, (1196973 / 5890940)), (3, (5440 / 2650923)), (4, (2629163 / 10603692)), (6, (1 / 4)), (10, (2720 / 2650923))]

def x7Wedge11D4K1G2C1 : X7Evidence := .floor [(0, (1340919 / 6672820)), (3, (5440 / 1000923)), (4, (990043 / 4003692)), (6, (1 / 4)), (11, (1360 / 1000923))]

def x7Wedge11D4K1G2C2 : X7Evidence := .floor [(0, (1772757 / 9018460)), (3, (5440 / 450923)), (4, (1331009 / 5411076)), (6, (1 / 4)), (12, (2720 / 1352769))]

def x7Wedge11D4K1G2C3 : X7Evidence := .floor [(0, (6543 / 35540)), (3, (5440 / 175923)), (4, (170483 / 703692)), (6, (1 / 4)), (13, (680 / 175923))]

def x7Wedge11D4K1G2C4 : X7Evidence := .floor [(0, (3989439 / 24211220)), (3, (146880 / 1210561)), (4, (1161601 / 4842244)), (6, (1014721 / 4842244)), (13, (6120 / 1210561))]

def x7Wedge11D4K1G2C5 : X7Evidence := .floor [(0, (3989439 / 24211220)), (3, (146880 / 1210561)), (4, (1161601 / 4842244)), (6, (1014721 / 4842244)), (13, (6120 / 1210561))]

def x7Wedge11D4K1G2 : ℕ → X7Evidence
  | 0 => x7Wedge11D4K1G2C0
  | 1 => x7Wedge11D4K1G2C0
  | 2 => x7Wedge11D4K1G2C0
  | 3 => x7Wedge11D4K1G2C1
  | 4 => x7Wedge11D4K1G2C1
  | 5 => x7Wedge11D4K1G2C2
  | 6 => x7Wedge11D4K1G2C2
  | 7 => x7Wedge11D4K1G2C3
  | 8 => x7Wedge11D4K1G2C3
  | 9 => x7Wedge11D4K1G2C4
  | 10 => x7Wedge11D4K1G2C4
  | 11 => x7Wedge11D4K1G2C5
  | _ => .floor []

def x7Wedge11D5K1G5C0 : X7Evidence := .floor [(0, (862063 / 93500)), (1, (1361001 / 149600)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge11D5K1G5C1 : X7Evidence := .floor [(0, (862063 / 93500)), (1, (1361001 / 149600)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge11D5K1G5C2 : X7Evidence := .floor [(0, (862063 / 93500)), (1, (1361001 / 149600)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge11D5K1G5C3 : X7Evidence := .floor [(0, (862063 / 93500)), (1, (1361001 / 149600)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge11D5K1G5C4 : X7Evidence := .floor [(0, (862063 / 93500)), (1, (1361001 / 149600)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge11D5K1G5C5 : X7Evidence := .floor [(0, (862063 / 93500)), (1, (1361001 / 149600)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge11D5K1G5C6 : X7Evidence := .floor [(0, (862063 / 93500)), (1, (1361001 / 149600)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge11D5K1G5C7 : X7Evidence := .floor [(0, (862063 / 93500)), (1, (1361001 / 149600)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge11D5K1G5C8 : X7Evidence := .floor [(0, (862063 / 93500)), (1, (1361001 / 149600)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge11D5K1G5C9 : X7Evidence := .floor [(0, (862063 / 93500)), (1, (1361001 / 149600)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge11D5K1G5 : ℕ → X7Evidence
  | 0 => x7Wedge11D5K1G5C0
  | 1 => x7Wedge11D5K1G5C0
  | 2 => x7Wedge11D5K1G5C0
  | 3 => x7Wedge11D5K1G5C1
  | 4 => x7Wedge11D5K1G5C2
  | 5 => x7Wedge11D5K1G5C3
  | 6 => x7Wedge11D5K1G5C4
  | 7 => x7Wedge11D5K1G5C5
  | 8 => x7Wedge11D5K1G5C6
  | 9 => x7Wedge11D5K1G5C7
  | 10 => x7Wedge11D5K1G5C8
  | 11 => x7Wedge11D5K1G5C9
  | _ => .floor []

def x7Wedge11D5K1G1C0 : X7Evidence := .floor [(0, (862063 / 93500)), (1, (1361001 / 149600)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge11D5K1G1C1 : X7Evidence := .floor [(0, (862063 / 93500)), (1, (1361001 / 149600)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge11D5K1G1C2 : X7Evidence := .floor [(0, (862063 / 93500)), (1, (1361001 / 149600)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge11D5K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge11D5K1G1C0
  | 1 => x7Wedge11D5K1G1C0
  | 2 => x7Wedge11D5K1G1C0
  | 3 => x7Wedge11D5K1G1C0
  | 4 => x7Wedge11D5K1G1C0
  | 5 => x7Wedge11D5K1G1C0
  | 6 => x7Wedge11D5K1G1C1
  | 7 => x7Wedge11D5K1G1C1
  | 8 => x7Wedge11D5K1G1C1
  | 9 => x7Wedge11D5K1G1C1
  | 10 => x7Wedge11D5K1G1C1
  | 11 => x7Wedge11D5K1G1C2
  | _ => .floor []

def x7Wedge11Cases : X7Type → ℕ → X7Evidence
  | ⟨1, 1, 0⟩ => x7Wedge11D1K1G1
  | ⟨1, 2, 0⟩ => x7Wedge11D1K2G1
  | ⟨1, 3, 0⟩ => x7Wedge11D1K3G1
  | ⟨1, 4, 0⟩ => x7Wedge11D1K4G1
  | ⟨1, 5, 0⟩ => x7Wedge11D1K5G1
  | ⟨2, 1, 0⟩ => x7Wedge11D2K1G2
  | ⟨2, 1, 1⟩ => x7Wedge11D2K1G1
  | ⟨2, 2, 0⟩ => x7Wedge11D2K2G2
  | ⟨2, 2, 1⟩ => x7Wedge11D2K2G1
  | ⟨3, 1, 0⟩ => x7Wedge11D3K1G3
  | ⟨3, 1, 1⟩ => x7Wedge11D3K1G1
  | ⟨3, 1, 2⟩ => x7Wedge11D3K1G1
  | ⟨4, 1, 0⟩ => x7Wedge11D4K1G4
  | ⟨4, 1, 1⟩ => x7Wedge11D4K1G1
  | ⟨4, 1, 2⟩ => x7Wedge11D4K1G2
  | ⟨4, 1, 3⟩ => x7Wedge11D4K1G1
  | ⟨5, 1, 0⟩ => x7Wedge11D5K1G5
  | ⟨5, 1, 1⟩ => x7Wedge11D5K1G1
  | ⟨5, 1, 2⟩ => x7Wedge11D5K1G1
  | ⟨5, 1, 3⟩ => x7Wedge11D5K1G1
  | ⟨5, 1, 4⟩ => x7Wedge11D5K1G1
  | _ => fun _ => .floor []

theorem x7Wedge11Cases_ok : ∀ ty ∈ x7Types, ∀ q ≤ 11,
    (x7Wedge11Cases ty q).ok x7Wedge11Cell ty q = true := by
  intro ty hty q hq
  simp only [x7Types, List.mem_cons, List.not_mem_nil, or_false] at hty
  rcases hty with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> interval_cases q <;> decide +kernel

def x7Wedge11Strip : X7Strip x7Types := ⟨x7Wedge11Cell, x7Wedge11Cases, x7Wedge11Cases_ok⟩

end Erdos361.Certificates.Row24Signed
