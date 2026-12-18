module

public import Erdos361.Certificates.Row24Signed.X7Checker
import Mathlib.Tactic.IntervalCases

/-! # Donor cuts for the lower packing wedge -/

@[expose] public section

namespace Erdos361.Certificates.Row24Signed

def x7Wedge6Cell : Cell := ⟨(44507 / 101250), (22262 / 50625), (18 / 77), (-24 / 77), (-3277847 / 17000000), (8991 / 13600), 0⟩

def x7Wedge6D1K1G1C0 : X7Evidence := .floor [(0, (2827215 / 1309)), (1, (2828745 / 1309)), (2, 2), (6, 1), (10, (1 / 2))]

def x7Wedge6D1K1G1C1 : X7Evidence := .floor [(0, (2450253 / 1309)), (1, (2451579 / 1309)), (2, (3 / 2)), (6, 1), (11, (1 / 2))]

def x7Wedge6D1K1G1C2 : X7Evidence := .floor [(0, (188481 / 119)), (1, (188583 / 119)), (2, 1), (6, 1), (12, (1 / 2))]

def x7Wedge6D1K1G1C3 : X7Evidence := .floor [(0, (1696329 / 1309)), (1, (1697247 / 1309)), (2, (1 / 2)), (6, 1), (13, (1 / 2))]

def x7Wedge6D1K1G1C4 : X7Evidence := .floor [(0, (188481 / 187)), (1, (188583 / 187)), (6, 1), (14, (1 / 2))]

def x7Wedge6D1K1G1C5 : X7Evidence := .floor [(0, (762492 / 1309)), (1, (763206 / 1309)), (4, (1 / 7)), (6, 1), (15, (3 / 7))]

def x7Wedge6D1K1G1C6 : X7Evidence := .floor [(1, (399935 / 1074927)), (3, (211328000 / 169016463)), (4, (67894045 / 169016463)), (15, (1 / 7)), (16, (26416000 / 169016463))]

def x7Wedge6D1K1G1C7 : X7Evidence := .floor [(1, (30900665 / 88930468)), (3, (14279000 / 11770209)), (4, (203563643 / 423727524)), (16, (1 / 8)), (17, (14279000 / 105931881))]

def x7Wedge6D1K1G1C8 : X7Evidence := .floor [(1, (5045 / 23089)), (3, (1904000 / 1870209)), (4, (1073807 / 1870209)), (17, (1 / 9)), (18, (190400 / 1870209))]

def x7Wedge6D1K1G1C9 : X7Evidence := .floor [(0, (5 / 11)), (4, (87118 / 111375)), (17, (1982 / 22275)), (18, (493 / 24750))]

def x7Wedge6D1K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge6D1K1G1C0
  | 1 => x7Wedge6D1K1G1C0
  | 2 => x7Wedge6D1K1G1C0
  | 3 => x7Wedge6D1K1G1C1
  | 4 => x7Wedge6D1K1G1C2
  | 5 => x7Wedge6D1K1G1C3
  | 6 => x7Wedge6D1K1G1C4
  | 7 => x7Wedge6D1K1G1C5
  | 8 => x7Wedge6D1K1G1C6
  | 9 => x7Wedge6D1K1G1C7
  | 10 => x7Wedge6D1K1G1C8
  | 11 => x7Wedge6D1K1G1C9
  | _ => .floor []

def x7Wedge6D1K2G1C0 : X7Evidence := .floor [(1, (151875 / 397082)), (2, 1), (4, (168361 / 397082)), (6, (208601 / 397082)), (10, (5030 / 198541))]

def x7Wedge6D1K2G1C1 : X7Evidence := .floor [(0, (1475009 / 3927)), (1, (1476862 / 3927)), (2, (5 / 6)), (6, (2 / 3)), (11, (1 / 6))]

def x7Wedge6D1K2G1C2 : X7Evidence := .floor [(0, (64591 / 231)), (1, (64688 / 231)), (2, (2 / 3)), (6, (2 / 3)), (12, (1 / 6))]

def x7Wedge6D1K2G1C3 : X7Evidence := .floor [(0, (721085 / 3927)), (1, (722530 / 3927)), (2, (1 / 2)), (6, (2 / 3)), (13, (1 / 6))]

def x7Wedge6D1K2G1C4 : X7Evidence := .floor [(0, (344123 / 3927)), (1, (345364 / 3927)), (2, (1 / 3)), (6, (2 / 3)), (14, (1 / 6))]

def x7Wedge6D1K2G1C5 : X7Evidence := .floor [(1, (2058790 / 23017643)), (3, (8204000 / 9970209)), (4, (20776478 / 182787165)), (14, (86199463 / 1096722990)), (15, (27517373 / 548361495))]

def x7Wedge6D1K2G1C6 : X7Evidence := .floor [(0, (2833736 / 16871327)), (3, (34847200 / 80386911)), (4, (8051563 / 26795637)), (14, (5153177 / 160773822)), (15, (2769667 / 80386911))]

def x7Wedge6D1K2G1C7 : X7Evidence := .floor [(0, (2833736 / 16871327)), (3, (34847200 / 80386911)), (4, (8051563 / 26795637)), (14, (5153177 / 160773822)), (15, (2769667 / 80386911))]

def x7Wedge6D1K2G1 : ℕ → X7Evidence
  | 0 => x7Wedge6D1K2G1C0
  | 1 => x7Wedge6D1K2G1C0
  | 2 => x7Wedge6D1K2G1C0
  | 3 => x7Wedge6D1K2G1C0
  | 4 => x7Wedge6D1K2G1C0
  | 5 => x7Wedge6D1K2G1C1
  | 6 => x7Wedge6D1K2G1C2
  | 7 => x7Wedge6D1K2G1C3
  | 8 => x7Wedge6D1K2G1C4
  | 9 => x7Wedge6D1K2G1C5
  | 10 => x7Wedge6D1K2G1C6
  | 11 => x7Wedge6D1K2G1C7
  | _ => .floor []

def x7Wedge6D1K3G1C0 : X7Evidence := .floor [(1, (33750 / 1223701)), (2, (449785 / 1223701)), (4, (324131 / 1223701)), (6, (449785 / 1223701)), (10, (62827 / 3671103))]

def x7Wedge6D1K3G1C1 : X7Evidence := .floor [(1, (33750 / 846739)), (2, (909566 / 2540217)), (4, (198477 / 846739)), (6, (324131 / 846739)), (11, (62827 / 2540217))]

def x7Wedge6D1K3G1C2 : X7Evidence := .floor [(1, (33750 / 469777)), (2, (1 / 3)), (4, (72823 / 469777)), (6, (198477 / 469777)), (12, (62827 / 1409331))]

def x7Wedge6D1K3G1C3 : X7Evidence := .floor [(0, (78 / 885071)), (3, (8696800 / 12651309)), (4, (821 / 12651309)), (12, (1581311 / 25302618)), (13, (87805 / 4217103))]

def x7Wedge6D1K3G1C4 : X7Evidence := .floor [(0, (429449 / 5014218)), (3, (19997200 / 35836911)), (4, (4157489 / 35836911)), (12, (1683622 / 35836911)), (13, (87805 / 11945637))]

def x7Wedge6D1K3G1C5 : X7Evidence := .floor [(0, (429449 / 5014218)), (3, (19997200 / 35836911)), (4, (4157489 / 35836911)), (12, (1683622 / 35836911)), (13, (87805 / 11945637))]

def x7Wedge6D1K3G1 : ℕ → X7Evidence
  | 0 => x7Wedge6D1K3G1C0
  | 1 => x7Wedge6D1K3G1C0
  | 2 => x7Wedge6D1K3G1C0
  | 3 => x7Wedge6D1K3G1C0
  | 4 => x7Wedge6D1K3G1C0
  | 5 => x7Wedge6D1K3G1C0
  | 6 => x7Wedge6D1K3G1C0
  | 7 => x7Wedge6D1K3G1C1
  | 8 => x7Wedge6D1K3G1C2
  | 9 => x7Wedge6D1K3G1C3
  | 10 => x7Wedge6D1K3G1C4
  | 11 => x7Wedge6D1K3G1C5
  | _ => .floor []

def x7Wedge6D1K4G1C0 : X7Evidence := .floor [(0, (50625 / 354974)), (2, (10353 / 177487)), (4, (62861 / 354974)), (6, (104273 / 354974)), (10, (10353 / 709948))]

def x7Wedge6D1K4G1C1 : X7Evidence := .floor [(0, (1843317 / 21737320)), (3, (266220 / 543433)), (4, (99733 / 2173732)), (6, (99733 / 2173732)), (10, (22185 / 543433))]

def x7Wedge6D1K4G1C2 : X7Evidence := .floor [(0, (1843317 / 21737320)), (3, (266220 / 543433)), (4, (99733 / 2173732)), (6, (99733 / 2173732)), (10, (22185 / 543433))]

def x7Wedge6D1K4G1C3 : X7Evidence := .floor [(0, (1843317 / 21737320)), (3, (266220 / 543433)), (4, (99733 / 2173732)), (6, (99733 / 2173732)), (10, (22185 / 543433))]

def x7Wedge6D1K4G1 : ℕ → X7Evidence
  | 0 => x7Wedge6D1K4G1C0
  | 1 => x7Wedge6D1K4G1C0
  | 2 => x7Wedge6D1K4G1C0
  | 3 => x7Wedge6D1K4G1C0
  | 4 => x7Wedge6D1K4G1C0
  | 5 => x7Wedge6D1K4G1C0
  | 6 => x7Wedge6D1K4G1C0
  | 7 => x7Wedge6D1K4G1C0
  | 8 => x7Wedge6D1K4G1C0
  | 9 => x7Wedge6D1K4G1C1
  | 10 => x7Wedge6D1K4G1C2
  | 11 => x7Wedge6D1K4G1C3
  | _ => .floor []

def x7Wedge6D1K5G1C0 : X7Evidence := .floor [(0, (6439009 / 748000)), (1, (634751 / 74800)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge6D1K5G1C1 : X7Evidence := .floor [(0, (6439009 / 748000)), (1, (634751 / 74800)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge6D1K5G1 : ℕ → X7Evidence
  | 0 => x7Wedge6D1K5G1C0
  | 1 => x7Wedge6D1K5G1C0
  | 2 => x7Wedge6D1K5G1C0
  | 3 => x7Wedge6D1K5G1C0
  | 4 => x7Wedge6D1K5G1C0
  | 5 => x7Wedge6D1K5G1C0
  | 6 => x7Wedge6D1K5G1C0
  | 7 => x7Wedge6D1K5G1C0
  | 8 => x7Wedge6D1K5G1C0
  | 9 => x7Wedge6D1K5G1C0
  | 10 => x7Wedge6D1K5G1C0
  | 11 => x7Wedge6D1K5G1C1
  | _ => .floor []

def x7Wedge6D2K1G2C0 : X7Evidence := .floor [(0, (2922881 / 2618)), (1, (1461704 / 1309)), (2, (1 / 2)), (6, (1 / 2)), (10, (1 / 4))]

def x7Wedge6D2K1G2C1 : X7Evidence := .floor [(0, (2545919 / 2618)), (1, (1273121 / 1309)), (2, (1 / 4)), (6, (1 / 2)), (11, (1 / 4))]

def x7Wedge6D2K1G2C2 : X7Evidence := .floor [(0, (309851 / 374)), (1, (154934 / 187)), (6, (1 / 2)), (12, (1 / 4))]

def x7Wedge6D2K1G2C3 : X7Evidence := .floor [(0, (99238 / 187)), (1, (198493 / 374)), (4, (1 / 10)), (6, (1 / 2)), (13, (1 / 5))]

def x7Wedge6D2K1G2C4 : X7Evidence := .floor [(0, (62113 / 187)), (1, (124243 / 374)), (4, (1 / 6)), (6, (1 / 2)), (14, (1 / 6))]

def x7Wedge6D2K1G2C5 : X7Evidence := .floor [(0, (249166 / 1309)), (1, (498451 / 2618)), (4, (3 / 14)), (6, (1 / 2)), (15, (1 / 7))]

def x7Wedge6D2K1G2C6 : X7Evidence := .floor [(1, (1326355 / 8599416)), (3, (155640500 / 169016463)), (4, (340639643 / 1352131704)), (15, (1 / 14)), (16, (142264537 / 2704263408))]

def x7Wedge6D2K1G2C7 : X7Evidence := .floor [(0, (2359 / 35871088)), (3, (815950 / 1186911)), (4, (28486685 / 85457592)), (16, (1 / 16)), (17, (444989 / 21364398))]

def x7Wedge6D2K1G2C8 : X7Evidence := .floor [(0, (37099 / 299200)), (3, (1 / 2)), (4, (33857489 / 89100000)), (16, (792511 / 19800000)), (17, (444989 / 22275000))]

def x7Wedge6D2K1G2C9 : X7Evidence := .floor [(0, (37099 / 299200)), (3, (1 / 2)), (4, (33857489 / 89100000)), (16, (792511 / 19800000)), (17, (444989 / 22275000))]

def x7Wedge6D2K1G2 : ℕ → X7Evidence
  | 0 => x7Wedge6D2K1G2C0
  | 1 => x7Wedge6D2K1G2C0
  | 2 => x7Wedge6D2K1G2C0
  | 3 => x7Wedge6D2K1G2C1
  | 4 => x7Wedge6D2K1G2C2
  | 5 => x7Wedge6D2K1G2C3
  | 6 => x7Wedge6D2K1G2C4
  | 7 => x7Wedge6D2K1G2C5
  | 8 => x7Wedge6D2K1G2C6
  | 9 => x7Wedge6D2K1G2C7
  | 10 => x7Wedge6D2K1G2C8
  | 11 => x7Wedge6D2K1G2C9
  | _ => .floor []

def x7Wedge6D2K1G1C0 : X7Evidence := .floor [(0, (2922881 / 2618)), (1, (1461704 / 1309)), (2, (1 / 2)), (6, (1 / 2)), (10, (1 / 4))]

def x7Wedge6D2K1G1C1 : X7Evidence := .floor [(0, (309851 / 374)), (1, (154934 / 187)), (6, (1 / 2)), (11, (1 / 4))]

def x7Wedge6D2K1G1C2 : X7Evidence := .floor [(0, (62113 / 187)), (1, (124243 / 374)), (4, (1 / 6)), (6, (1 / 2)), (12, (1 / 6))]

def x7Wedge6D2K1G1C3 : X7Evidence := .floor [(0, (62827 / 748)), (1, (62861 / 748)), (4, (1 / 4)), (6, (1 / 2)), (13, (1 / 8))]

def x7Wedge6D2K1G1C4 : X7Evidence := .floor [(1, (2059745 / 3140104)), (3, (3141500 / 1870209)), (4, (10401971 / 74808360)), (13, (1 / 16)), (14, (4412791 / 37404180))]

def x7Wedge6D2K1G1C5 : X7Evidence := .floor [(0, (37099 / 299200)), (3, (1 / 2)), (4, (33857489 / 89100000)), (13, (1782511 / 35640000)), (14, (444989 / 44550000))]

def x7Wedge6D2K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge6D2K1G1C0
  | 1 => x7Wedge6D2K1G1C0
  | 2 => x7Wedge6D2K1G1C0
  | 3 => x7Wedge6D2K1G1C1
  | 4 => x7Wedge6D2K1G1C1
  | 5 => x7Wedge6D2K1G1C2
  | 6 => x7Wedge6D2K1G1C2
  | 7 => x7Wedge6D2K1G1C3
  | 8 => x7Wedge6D2K1G1C3
  | 9 => x7Wedge6D2K1G1C4
  | 10 => x7Wedge6D2K1G1C4
  | 11 => x7Wedge6D2K1G1C5
  | _ => .floor []

def x7Wedge6D2K2G2C0 : X7Evidence := .floor [(0, (253125 / 1248346)), (4, (305431 / 1248346)), (6, (314305 / 1248346)), (10, (4437 / 2496692))]

def x7Wedge6D2K2G2C1 : X7Evidence := .floor [(0, (331364439 / 1648830040)), (3, (88740 / 41220751)), (4, (40155871 / 164883004)), (6, (41575711 / 164883004)), (11, (88740 / 41220751))]

def x7Wedge6D2K2G2C2 : X7Evidence := .floor [(0, (11714949 / 59104840)), (3, (88740 / 16253831)), (4, (15721391 / 65015324)), (6, (16431311 / 65015324)), (12, (44370 / 16253831))]

def x7Wedge6D2K2G2C3 : X7Evidence := .floor [(0, (184093317 / 951782920)), (3, (266220 / 23794573)), (4, (22729693 / 95178292)), (6, (24149533 / 95178292)), (13, (88740 / 23794573))]

def x7Wedge6D2K2G2C4 : X7Evidence := .floor [(0, (27614439 / 150814840)), (3, (88740 / 3770371)), (4, (3504151 / 15081484)), (6, (3859111 / 15081484)), (14, (22185 / 3770371))]

def x7Wedge6D2K2G2C5 : X7Evidence := .floor [(0, (114291 / 744920)), (3, (3060 / 18623)), (4, (16787 / 74492)), (6, (14339 / 74492)), (14, (153 / 18623))]

def x7Wedge6D2K2G2C6 : X7Evidence := .floor [(0, (114291 / 744920)), (3, (3060 / 18623)), (4, (16787 / 74492)), (6, (14339 / 74492)), (14, (153 / 18623))]

def x7Wedge6D2K2G2C7 : X7Evidence := .floor [(0, (114291 / 744920)), (3, (3060 / 18623)), (4, (16787 / 74492)), (6, (14339 / 74492)), (14, (153 / 18623))]

def x7Wedge6D2K2G2 : ℕ → X7Evidence
  | 0 => x7Wedge6D2K2G2C0
  | 1 => x7Wedge6D2K2G2C0
  | 2 => x7Wedge6D2K2G2C0
  | 3 => x7Wedge6D2K2G2C0
  | 4 => x7Wedge6D2K2G2C0
  | 5 => x7Wedge6D2K2G2C1
  | 6 => x7Wedge6D2K2G2C2
  | 7 => x7Wedge6D2K2G2C3
  | 8 => x7Wedge6D2K2G2C4
  | 9 => x7Wedge6D2K2G2C5
  | 10 => x7Wedge6D2K2G2C6
  | 11 => x7Wedge6D2K2G2C7
  | _ => .floor []

def x7Wedge6D2K2G1C0 : X7Evidence := .floor [(0, (253125 / 1248346)), (4, (305431 / 1248346)), (6, (314305 / 1248346)), (10, (4437 / 2496692))]

def x7Wedge6D2K2G1C1 : X7Evidence := .floor [(0, (11714949 / 59104840)), (3, (88740 / 16253831)), (4, (15721391 / 65015324)), (6, (16431311 / 65015324)), (11, (44370 / 16253831))]

def x7Wedge6D2K2G1C2 : X7Evidence := .floor [(0, (27614439 / 150814840)), (3, (88740 / 3770371)), (4, (3504151 / 15081484)), (6, (3859111 / 15081484)), (12, (22185 / 3770371))]

def x7Wedge6D2K2G1C3 : X7Evidence := .floor [(0, (114291 / 744920)), (3, (3060 / 18623)), (4, (16787 / 74492)), (6, (14339 / 74492)), (12, (153 / 18623))]

def x7Wedge6D2K2G1C4 : X7Evidence := .floor [(0, (114291 / 744920)), (3, (3060 / 18623)), (4, (16787 / 74492)), (6, (14339 / 74492)), (12, (153 / 18623))]

def x7Wedge6D2K2G1 : ℕ → X7Evidence
  | 0 => x7Wedge6D2K2G1C0
  | 1 => x7Wedge6D2K2G1C0
  | 2 => x7Wedge6D2K2G1C0
  | 3 => x7Wedge6D2K2G1C0
  | 4 => x7Wedge6D2K2G1C0
  | 5 => x7Wedge6D2K2G1C1
  | 6 => x7Wedge6D2K2G1C1
  | 7 => x7Wedge6D2K2G1C2
  | 8 => x7Wedge6D2K2G1C2
  | 9 => x7Wedge6D2K2G1C3
  | 10 => x7Wedge6D2K2G1C3
  | 11 => x7Wedge6D2K2G1C4
  | _ => .floor []

def x7Wedge6D3K1G3C0 : X7Evidence := .floor [(0, (431221 / 561)), (1, (431153 / 561)), (6, (1 / 3)), (10, (1 / 6))]

def x7Wedge6D3K1G3C1 : X7Evidence := .floor [(0, (245596 / 561)), (1, (245528 / 561)), (4, (1 / 9)), (6, (1 / 3)), (11, (1 / 9))]

def x7Wedge6D3K1G3C2 : X7Evidence := .floor [(0, (305567 / 1122)), (1, (305431 / 1122)), (4, (1 / 6)), (6, (1 / 3)), (12, (1 / 12))]

def x7Wedge6D3K1G3C3 : X7Evidence := .floor [(0, (97096 / 561)), (1, (97028 / 561)), (4, (1 / 5)), (6, (1 / 3)), (13, (1 / 15))]

def x7Wedge6D3K1G3C4 : X7Evidence := .floor [(0, (59971 / 561)), (1, (59903 / 561)), (4, (2 / 9)), (6, (1 / 3)), (14, (1 / 18))]

def x7Wedge6D3K1G3C5 : X7Evidence := .floor [(0, (234172 / 3927)), (1, (233696 / 3927)), (4, (5 / 21)), (6, (1 / 3)), (15, (1 / 21))]

def x7Wedge6D3K1G3C6 : X7Evidence := .floor [(1, (175495 / 2149854)), (3, (137078000 / 169016463)), (4, (68283851 / 338032926)), (15, (1 / 21)), (16, (12200179 / 676065852))]

def x7Wedge6D3K1G3C7 : X7Evidence := .floor [(0, (1033 / 74800)), (3, (2 / 3)), (4, (5477963 / 22275000)), (15, (90787 / 5568750)), (16, (1220741 / 44550000))]

def x7Wedge6D3K1G3C8 : X7Evidence := .floor [(0, (1033 / 74800)), (3, (2 / 3)), (4, (5477963 / 22275000)), (15, (90787 / 5568750)), (16, (1220741 / 44550000))]

def x7Wedge6D3K1G3C9 : X7Evidence := .floor [(0, (1033 / 74800)), (3, (2 / 3)), (4, (5477963 / 22275000)), (15, (90787 / 5568750)), (16, (1220741 / 44550000))]

def x7Wedge6D3K1G3 : ℕ → X7Evidence
  | 0 => x7Wedge6D3K1G3C0
  | 1 => x7Wedge6D3K1G3C0
  | 2 => x7Wedge6D3K1G3C0
  | 3 => x7Wedge6D3K1G3C1
  | 4 => x7Wedge6D3K1G3C2
  | 5 => x7Wedge6D3K1G3C3
  | 6 => x7Wedge6D3K1G3C4
  | 7 => x7Wedge6D3K1G3C5
  | 8 => x7Wedge6D3K1G3C6
  | 9 => x7Wedge6D3K1G3C7
  | 10 => x7Wedge6D3K1G3C8
  | 11 => x7Wedge6D3K1G3C9
  | _ => .floor []

def x7Wedge6D3K1G1C0 : X7Evidence := .floor [(0, (245596 / 561)), (1, (245528 / 561)), (4, (1 / 9)), (6, (1 / 3)), (10, (1 / 9))]

def x7Wedge6D3K1G1C1 : X7Evidence := .floor [(0, (59971 / 561)), (1, (59903 / 561)), (4, (2 / 9)), (6, (1 / 3)), (11, (1 / 18))]

def x7Wedge6D3K1G1C2 : X7Evidence := .floor [(0, (181838 / 1978185)), (3, (157760 / 3560733)), (4, (7992857 / 32046597)), (6, (1 / 3)), (12, (1344671 / 32046597))]

def x7Wedge6D3K1G1C3 : X7Evidence := .floor [(0, (6273411 / 31268930)), (3, (907120 / 9380679)), (4, (25452695 / 84426111)), (6, (594074 / 3126893)), (12, (1344671 / 84426111))]

def x7Wedge6D3K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge6D3K1G1C0
  | 1 => x7Wedge6D3K1G1C0
  | 2 => x7Wedge6D3K1G1C0
  | 3 => x7Wedge6D3K1G1C0
  | 4 => x7Wedge6D3K1G1C1
  | 5 => x7Wedge6D3K1G1C1
  | 6 => x7Wedge6D3K1G1C1
  | 7 => x7Wedge6D3K1G1C2
  | 8 => x7Wedge6D3K1G1C2
  | 9 => x7Wedge6D3K1G1C2
  | 10 => x7Wedge6D3K1G1C3
  | 11 => x7Wedge6D3K1G1C3
  | _ => .floor []

def x7Wedge6D4K1G4C0 : X7Evidence := .floor [(0, (398991 / 1966360)), (3, (9860 / 3981879)), (4, (3942439 / 15927516)), (6, (1 / 4)), (10, (4930 / 3981879))]

def x7Wedge6D4K1G4C1 : X7Evidence := .floor [(0, (6272757 / 31091720)), (3, (9860 / 2331879)), (4, (6916757 / 27982548)), (6, (1 / 4)), (11, (9860 / 6995637))]

def x7Wedge6D4K1G4C2 : X7Evidence := .floor [(0, (1340919 / 6697240)), (3, (9860 / 1506879)), (4, (1487159 / 6027516)), (6, (1 / 4)), (12, (2465 / 1506879))]

def x7Wedge6D4K1G4C3 : X7Evidence := .floor [(0, (296973 / 1499080)), (3, (9860 / 1011879)), (4, (996103 / 4047516)), (6, (1 / 4)), (13, (1972 / 1011879))]

def x7Wedge6D4K1G4C4 : X7Evidence := .floor [(0, (1772757 / 9091720)), (3, (9860 / 681879)), (4, (2006197 / 8182548)), (6, (1 / 4)), (14, (4930 / 2045637))]

def x7Wedge6D4K1G4C5 : X7Evidence := .floor [(0, (2636433 / 13880680)), (3, (69020 / 3123153)), (4, (3044273 / 12492612)), (6, (1 / 4)), (15, (9860 / 3123153))]

def x7Wedge6D4K1G4C6 : X7Evidence := .floor [(1, (779585 / 17198832)), (3, (127796750 / 169016463)), (4, (478766569 / 2704263408)), (15, (1 / 28)), (16, (4137611 / 5408526816))]

def x7Wedge6D4K1G4C7 : X7Evidence := .floor [(1, (24703 / 598400)), (3, (3 / 4)), (4, (318805373 / 1782000000)), (15, (15319627 / 445500000)), (16, (4137611 / 3564000000))]

def x7Wedge6D4K1G4C8 : X7Evidence := .floor [(1, (24703 / 598400)), (3, (3 / 4)), (4, (318805373 / 1782000000)), (15, (15319627 / 445500000)), (16, (4137611 / 3564000000))]

def x7Wedge6D4K1G4C9 : X7Evidence := .floor [(1, (24703 / 598400)), (3, (3 / 4)), (4, (318805373 / 1782000000)), (15, (15319627 / 445500000)), (16, (4137611 / 3564000000))]

def x7Wedge6D4K1G4 : ℕ → X7Evidence
  | 0 => x7Wedge6D4K1G4C0
  | 1 => x7Wedge6D4K1G4C0
  | 2 => x7Wedge6D4K1G4C0
  | 3 => x7Wedge6D4K1G4C1
  | 4 => x7Wedge6D4K1G4C2
  | 5 => x7Wedge6D4K1G4C3
  | 6 => x7Wedge6D4K1G4C4
  | 7 => x7Wedge6D4K1G4C5
  | 8 => x7Wedge6D4K1G4C6
  | 9 => x7Wedge6D4K1G4C7
  | 10 => x7Wedge6D4K1G4C8
  | 11 => x7Wedge6D4K1G4C9
  | _ => .floor []

def x7Wedge6D4K1G1C0 : X7Evidence := .floor [(0, (1340919 / 6697240)), (3, (9860 / 1506879)), (4, (1487159 / 6027516)), (6, (1 / 4)), (10, (2465 / 1506879))]

def x7Wedge6D4K1G1C1 : X7Evidence := .floor [(0, (6543 / 36280)), (3, (9860 / 269379)), (4, (259519 / 1077516)), (6, (1 / 4)), (11, (2465 / 538758))]

def x7Wedge6D4K1G1C2 : X7Evidence := .floor [(0, (11968317 / 75575720)), (3, (266220 / 1889393)), (4, (1800653 / 7557572)), (6, (1534433 / 7557572)), (11, (22185 / 3778786))]

def x7Wedge6D4K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge6D4K1G1C0
  | 1 => x7Wedge6D4K1G1C0
  | 2 => x7Wedge6D4K1G1C0
  | 3 => x7Wedge6D4K1G1C0
  | 4 => x7Wedge6D4K1G1C0
  | 5 => x7Wedge6D4K1G1C1
  | 6 => x7Wedge6D4K1G1C1
  | 7 => x7Wedge6D4K1G1C1
  | 8 => x7Wedge6D4K1G1C1
  | 9 => x7Wedge6D4K1G1C2
  | 10 => x7Wedge6D4K1G1C2
  | 11 => x7Wedge6D4K1G1C2
  | _ => .floor []

def x7Wedge6D4K1G2C0 : X7Evidence := .floor [(0, (398991 / 1966360)), (3, (9860 / 3981879)), (4, (3942439 / 15927516)), (6, (1 / 4)), (10, (4930 / 3981879))]

def x7Wedge6D4K1G2C1 : X7Evidence := .floor [(0, (1340919 / 6697240)), (3, (9860 / 1506879)), (4, (1487159 / 6027516)), (6, (1 / 4)), (11, (2465 / 1506879))]

def x7Wedge6D4K1G2C2 : X7Evidence := .floor [(0, (1772757 / 9091720)), (3, (9860 / 681879)), (4, (2006197 / 8182548)), (6, (1 / 4)), (12, (4930 / 2045637))]

def x7Wedge6D4K1G2C3 : X7Evidence := .floor [(0, (6543 / 36280)), (3, (9860 / 269379)), (4, (259519 / 1077516)), (6, (1 / 4)), (13, (2465 / 538758))]

def x7Wedge6D4K1G2C4 : X7Evidence := .floor [(0, (11968317 / 75575720)), (3, (266220 / 1889393)), (4, (1800653 / 7557572)), (6, (1534433 / 7557572)), (13, (22185 / 3778786))]

def x7Wedge6D4K1G2C5 : X7Evidence := .floor [(0, (11968317 / 75575720)), (3, (266220 / 1889393)), (4, (1800653 / 7557572)), (6, (1534433 / 7557572)), (13, (22185 / 3778786))]

def x7Wedge6D4K1G2 : ℕ → X7Evidence
  | 0 => x7Wedge6D4K1G2C0
  | 1 => x7Wedge6D4K1G2C0
  | 2 => x7Wedge6D4K1G2C0
  | 3 => x7Wedge6D4K1G2C1
  | 4 => x7Wedge6D4K1G2C1
  | 5 => x7Wedge6D4K1G2C2
  | 6 => x7Wedge6D4K1G2C2
  | 7 => x7Wedge6D4K1G2C3
  | 8 => x7Wedge6D4K1G2C3
  | 9 => x7Wedge6D4K1G2C4
  | 10 => x7Wedge6D4K1G2C4
  | 11 => x7Wedge6D4K1G2C5
  | _ => .floor []

def x7Wedge6D5K1G5C0 : X7Evidence := .floor [(0, (6439009 / 748000)), (1, (634751 / 74800)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge6D5K1G5C1 : X7Evidence := .floor [(0, (6439009 / 748000)), (1, (634751 / 74800)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge6D5K1G5C2 : X7Evidence := .floor [(0, (6439009 / 748000)), (1, (634751 / 74800)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge6D5K1G5C3 : X7Evidence := .floor [(0, (6439009 / 748000)), (1, (634751 / 74800)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge6D5K1G5C4 : X7Evidence := .floor [(0, (6439009 / 748000)), (1, (634751 / 74800)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge6D5K1G5C5 : X7Evidence := .floor [(0, (6439009 / 748000)), (1, (634751 / 74800)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge6D5K1G5C6 : X7Evidence := .floor [(0, (6439009 / 748000)), (1, (634751 / 74800)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge6D5K1G5C7 : X7Evidence := .floor [(0, (6439009 / 748000)), (1, (634751 / 74800)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge6D5K1G5C8 : X7Evidence := .floor [(0, (6439009 / 748000)), (1, (634751 / 74800)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge6D5K1G5C9 : X7Evidence := .floor [(0, (6439009 / 748000)), (1, (634751 / 74800)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge6D5K1G5 : ℕ → X7Evidence
  | 0 => x7Wedge6D5K1G5C0
  | 1 => x7Wedge6D5K1G5C0
  | 2 => x7Wedge6D5K1G5C0
  | 3 => x7Wedge6D5K1G5C1
  | 4 => x7Wedge6D5K1G5C2
  | 5 => x7Wedge6D5K1G5C3
  | 6 => x7Wedge6D5K1G5C4
  | 7 => x7Wedge6D5K1G5C5
  | 8 => x7Wedge6D5K1G5C6
  | 9 => x7Wedge6D5K1G5C7
  | 10 => x7Wedge6D5K1G5C8
  | 11 => x7Wedge6D5K1G5C9
  | _ => .floor []

def x7Wedge6D5K1G1C0 : X7Evidence := .floor [(0, (6439009 / 748000)), (1, (634751 / 74800)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge6D5K1G1C1 : X7Evidence := .floor [(0, (6439009 / 748000)), (1, (634751 / 74800)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge6D5K1G1C2 : X7Evidence := .floor [(0, (6439009 / 748000)), (1, (634751 / 74800)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge6D5K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge6D5K1G1C0
  | 1 => x7Wedge6D5K1G1C0
  | 2 => x7Wedge6D5K1G1C0
  | 3 => x7Wedge6D5K1G1C0
  | 4 => x7Wedge6D5K1G1C0
  | 5 => x7Wedge6D5K1G1C0
  | 6 => x7Wedge6D5K1G1C1
  | 7 => x7Wedge6D5K1G1C1
  | 8 => x7Wedge6D5K1G1C1
  | 9 => x7Wedge6D5K1G1C1
  | 10 => x7Wedge6D5K1G1C1
  | 11 => x7Wedge6D5K1G1C2
  | _ => .floor []

def x7Wedge6Cases : X7Type → ℕ → X7Evidence
  | ⟨1, 1, 0⟩ => x7Wedge6D1K1G1
  | ⟨1, 2, 0⟩ => x7Wedge6D1K2G1
  | ⟨1, 3, 0⟩ => x7Wedge6D1K3G1
  | ⟨1, 4, 0⟩ => x7Wedge6D1K4G1
  | ⟨1, 5, 0⟩ => x7Wedge6D1K5G1
  | ⟨2, 1, 0⟩ => x7Wedge6D2K1G2
  | ⟨2, 1, 1⟩ => x7Wedge6D2K1G1
  | ⟨2, 2, 0⟩ => x7Wedge6D2K2G2
  | ⟨2, 2, 1⟩ => x7Wedge6D2K2G1
  | ⟨3, 1, 0⟩ => x7Wedge6D3K1G3
  | ⟨3, 1, 1⟩ => x7Wedge6D3K1G1
  | ⟨3, 1, 2⟩ => x7Wedge6D3K1G1
  | ⟨4, 1, 0⟩ => x7Wedge6D4K1G4
  | ⟨4, 1, 1⟩ => x7Wedge6D4K1G1
  | ⟨4, 1, 2⟩ => x7Wedge6D4K1G2
  | ⟨4, 1, 3⟩ => x7Wedge6D4K1G1
  | ⟨5, 1, 0⟩ => x7Wedge6D5K1G5
  | ⟨5, 1, 1⟩ => x7Wedge6D5K1G1
  | ⟨5, 1, 2⟩ => x7Wedge6D5K1G1
  | ⟨5, 1, 3⟩ => x7Wedge6D5K1G1
  | ⟨5, 1, 4⟩ => x7Wedge6D5K1G1
  | _ => fun _ => .floor []

theorem x7Wedge6Cases_ok : ∀ ty ∈ x7Types, ∀ q ≤ 11,
    (x7Wedge6Cases ty q).ok x7Wedge6Cell ty q = true := by
  intro ty hty q hq
  simp only [x7Types, List.mem_cons, List.not_mem_nil, or_false] at hty
  rcases hty with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> interval_cases q <;> decide +kernel

def x7Wedge6Strip : X7Strip x7Types := ⟨x7Wedge6Cell, x7Wedge6Cases, x7Wedge6Cases_ok⟩

end Erdos361.Certificates.Row24Signed
