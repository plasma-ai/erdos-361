module

public import Erdos361.Certificates.Row24Signed.X7Checker
import Mathlib.Tactic.IntervalCases

/-! # Donor cuts for the lower packing wedge -/

@[expose] public section

namespace Erdos361.Certificates.Row24Signed

def x7Wedge16Cell : Cell := ⟨(44677 / 101250), (2483 / 5625), (18 / 77), (-24 / 77), (-3277847 / 17000000), (8991 / 13600), 0⟩

def x7Wedge16D1K1G1C0 : X7Evidence := .floor [(0, (2811915 / 1309)), (1, (2813445 / 1309)), (2, 2), (6, 1), (10, (1 / 2))]

def x7Wedge16D1K1G1C1 : X7Evidence := .floor [(0, (2436993 / 1309)), (1, (2438319 / 1309)), (2, (3 / 2)), (6, 1), (11, (1 / 2))]

def x7Wedge16D1K1G1C2 : X7Evidence := .floor [(0, (187461 / 119)), (1, (187563 / 119)), (2, 1), (6, 1), (12, (1 / 2))]

def x7Wedge16D1K1G1C3 : X7Evidence := .floor [(0, (1687149 / 1309)), (1, (1688067 / 1309)), (2, (1 / 2)), (6, 1), (13, (1 / 2))]

def x7Wedge16D1K1G1C4 : X7Evidence := .floor [(0, (187461 / 187)), (1, (187563 / 187)), (6, 1), (14, (1 / 2))]

def x7Wedge16D1K1G1C5 : X7Evidence := .floor [(0, (755352 / 1309)), (1, (756066 / 1309)), (4, (1 / 7)), (6, 1), (15, (3 / 7))]

def x7Wedge16D1K1G1C6 : X7Evidence := .floor [(1, (399935 / 1030897)), (3, (22952000 / 18010377)), (4, (7126555 / 18010377)), (15, (1 / 7)), (16, (2869000 / 18010377))]

def x7Wedge16D1K1G1C7 : X7Evidence := .floor [(1, (30900665 / 81457948)), (3, (1511000 / 1197911)), (4, (20255597 / 43124796)), (16, (1 / 8)), (17, (1511000 / 10781199))]

def x7Wedge16D1K1G1C8 : X7Evidence := .floor [(1, (5045 / 10879)), (3, (136000 / 97911)), (4, (48953 / 97911)), (17, (1 / 9)), (18, (13600 / 97911))]

def x7Wedge16D1K1G1C9 : X7Evidence := .floor [(0, (5 / 11)), (4, (86948 / 111375)), (17, (2152 / 22275)), (18, (323 / 24750))]

def x7Wedge16D1K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge16D1K1G1C0
  | 1 => x7Wedge16D1K1G1C0
  | 2 => x7Wedge16D1K1G1C0
  | 3 => x7Wedge16D1K1G1C1
  | 4 => x7Wedge16D1K1G1C2
  | 5 => x7Wedge16D1K1G1C3
  | 6 => x7Wedge16D1K1G1C4
  | 7 => x7Wedge16D1K1G1C5
  | 8 => x7Wedge16D1K1G1C6
  | 9 => x7Wedge16D1K1G1C7
  | 10 => x7Wedge16D1K1G1C8
  | 11 => x7Wedge16D1K1G1C9
  | _ => .floor []

def x7Wedge16D1K2G1C0 : X7Evidence := .floor [(1, (16875 / 43988)), (2, 1), (4, (18499 / 43988)), (6, (23159 / 43988)), (10, (1165 / 43988))]

def x7Wedge16D1K2G1C1 : X7Evidence := .floor [(0, (485493 / 1309)), (1, (1458332 / 3927)), (2, (5 / 6)), (6, (2 / 3)), (11, (1 / 6))]

def x7Wedge16D1K2G1C2 : X7Evidence := .floor [(0, (21207 / 77)), (1, (63718 / 231)), (2, (2 / 3)), (6, (2 / 3)), (12, (1 / 6))]

def x7Wedge16D1K2G1C3 : X7Evidence := .floor [(0, (235545 / 1309)), (1, (708080 / 3927)), (2, (1 / 2)), (6, (2 / 3)), (13, (1 / 6))]

def x7Wedge16D1K2G1C4 : X7Evidence := .floor [(0, (110571 / 1309)), (1, (332954 / 3927)), (2, (1 / 3)), (6, (2 / 3)), (14, (1 / 6))]

def x7Wedge16D1K2G1C5 : X7Evidence := .floor [(1, (2058790 / 20734373)), (3, (836000 / 997911)), (4, (1960562 / 18295035)), (14, (8657377 / 109770210)), (15, (2858267 / 54885105))]

def x7Wedge16D1K2G1C6 : X7Evidence := .floor [(0, (1416868 / 8425285)), (3, (3477920 / 8028801)), (4, (801653 / 2676267)), (14, (554887 / 16057602)), (15, (259037 / 8028801))]

def x7Wedge16D1K2G1C7 : X7Evidence := .floor [(0, (1416868 / 8425285)), (3, (3477920 / 8028801)), (4, (801653 / 2676267)), (14, (554887 / 16057602)), (15, (259037 / 8028801))]

def x7Wedge16D1K2G1 : ℕ → X7Evidence
  | 0 => x7Wedge16D1K2G1C0
  | 1 => x7Wedge16D1K2G1C0
  | 2 => x7Wedge16D1K2G1C0
  | 3 => x7Wedge16D1K2G1C0
  | 4 => x7Wedge16D1K2G1C0
  | 5 => x7Wedge16D1K2G1C1
  | 6 => x7Wedge16D1K2G1C2
  | 7 => x7Wedge16D1K2G1C3
  | 8 => x7Wedge16D1K2G1C4
  | 9 => x7Wedge16D1K2G1C5
  | 10 => x7Wedge16D1K2G1C6
  | 11 => x7Wedge16D1K2G1C7
  | _ => .floor []

def x7Wedge16D1K3G1C0 : X7Evidence := .floor [(1, (3750 / 134059)), (2, (49315 / 134059)), (4, (35429 / 134059)), (6, (49315 / 134059)), (10, (6943 / 402177))]

def x7Wedge16D1K3G1C1 : X7Evidence := .floor [(1, (3750 / 92401)), (2, (99344 / 277203)), (4, (21543 / 92401)), (6, (35429 / 92401)), (11, (6943 / 277203))]

def x7Wedge16D1K3G1C2 : X7Evidence := .floor [(1, (3750 / 50743)), (2, (1 / 3)), (4, (7657 / 50743)), (6, (21543 / 50743)), (12, (6943 / 152229))]

def x7Wedge16D1K3G1C3 : X7Evidence := .floor [(0, (3 / 28985)), (3, (56960 / 82863)), (4, (7 / 82863)), (12, (10357 / 165726)), (13, (575 / 27621))]

def x7Wedge16D1K3G1C4 : X7Evidence := .floor [(0, (429449 / 5000380)), (3, (1992920 / 3573801)), (4, (412039 / 3573801)), (12, (24626 / 510543)), (13, (7475 / 1191267))]

def x7Wedge16D1K3G1C5 : X7Evidence := .floor [(0, (429449 / 5000380)), (3, (1992920 / 3573801)), (4, (412039 / 3573801)), (12, (24626 / 510543)), (13, (7475 / 1191267))]

def x7Wedge16D1K3G1 : ℕ → X7Evidence
  | 0 => x7Wedge16D1K3G1C0
  | 1 => x7Wedge16D1K3G1C0
  | 2 => x7Wedge16D1K3G1C0
  | 3 => x7Wedge16D1K3G1C0
  | 4 => x7Wedge16D1K3G1C0
  | 5 => x7Wedge16D1K3G1C0
  | 6 => x7Wedge16D1K3G1C0
  | 7 => x7Wedge16D1K3G1C1
  | 8 => x7Wedge16D1K3G1C2
  | 9 => x7Wedge16D1K3G1C3
  | 10 => x7Wedge16D1K3G1C4
  | 11 => x7Wedge16D1K3G1C5
  | _ => .floor []

def x7Wedge16D1K4G1C0 : X7Evidence := .floor [(0, (50625 / 317914)), (2, (6783 / 158957)), (4, (62521 / 317914)), (6, (89653 / 317914)), (10, (6783 / 635828))]

def x7Wedge16D1K4G1C1 : X7Evidence := .floor [(0, (1843317 / 17349200)), (3, (17442 / 43373)), (4, (14303 / 173492)), (6, (14303 / 173492)), (10, (2907 / 86746))]

def x7Wedge16D1K4G1C2 : X7Evidence := .floor [(0, (1843317 / 17349200)), (3, (17442 / 43373)), (4, (14303 / 173492)), (6, (14303 / 173492)), (10, (2907 / 86746))]

def x7Wedge16D1K4G1C3 : X7Evidence := .floor [(0, (1843317 / 17349200)), (3, (17442 / 43373)), (4, (14303 / 173492)), (6, (14303 / 173492)), (10, (2907 / 86746))]

def x7Wedge16D1K4G1 : ℕ → X7Evidence
  | 0 => x7Wedge16D1K4G1C0
  | 1 => x7Wedge16D1K4G1C0
  | 2 => x7Wedge16D1K4G1C0
  | 3 => x7Wedge16D1K4G1C0
  | 4 => x7Wedge16D1K4G1C0
  | 5 => x7Wedge16D1K4G1C0
  | 6 => x7Wedge16D1K4G1C0
  | 7 => x7Wedge16D1K4G1C0
  | 8 => x7Wedge16D1K4G1C0
  | 9 => x7Wedge16D1K4G1C1
  | 10 => x7Wedge16D1K4G1C2
  | 11 => x7Wedge16D1K4G1C3
  | _ => .floor []

def x7Wedge16D1K5G1C0 : X7Evidence := .floor [(0, (7353999 / 748000)), (1, (14525 / 1496)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge16D1K5G1C1 : X7Evidence := .floor [(0, (7353999 / 748000)), (1, (14525 / 1496)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge16D1K5G1 : ℕ → X7Evidence
  | 0 => x7Wedge16D1K5G1C0
  | 1 => x7Wedge16D1K5G1C0
  | 2 => x7Wedge16D1K5G1C0
  | 3 => x7Wedge16D1K5G1C0
  | 4 => x7Wedge16D1K5G1C0
  | 5 => x7Wedge16D1K5G1C0
  | 6 => x7Wedge16D1K5G1C0
  | 7 => x7Wedge16D1K5G1C0
  | 8 => x7Wedge16D1K5G1C0
  | 9 => x7Wedge16D1K5G1C0
  | 10 => x7Wedge16D1K5G1C0
  | 11 => x7Wedge16D1K5G1C1
  | _ => .floor []

def x7Wedge16D2K1G2C0 : X7Evidence := .floor [(0, (2917611 / 2618)), (1, (1459069 / 1309)), (2, (1 / 2)), (6, (1 / 2)), (10, (1 / 4))]

def x7Wedge16D2K1G2C1 : X7Evidence := .floor [(0, (2542689 / 2618)), (1, (1271506 / 1309)), (2, (1 / 4)), (6, (1 / 2)), (11, (1 / 4))]

def x7Wedge16D2K1G2C2 : X7Evidence := .floor [(0, (309681 / 374)), (1, (154849 / 187)), (6, (1 / 2)), (12, (1 / 4))]

def x7Wedge16D2K1G2C3 : X7Evidence := .floor [(0, (99153 / 187)), (1, (198323 / 374)), (4, (1 / 10)), (6, (1 / 2)), (13, (1 / 5))]

def x7Wedge16D2K1G2C4 : X7Evidence := .floor [(0, (62028 / 187)), (1, (124073 / 374)), (4, (1 / 6)), (6, (1 / 2)), (14, (1 / 6))]

def x7Wedge16D2K1G2C5 : X7Evidence := .floor [(0, (248571 / 1309)), (1, (497261 / 2618)), (4, (3 / 14)), (6, (1 / 2)), (15, (1 / 7))]

def x7Wedge16D2K1G2C6 : X7Evidence := .floor [(1, (1326355 / 8247176)), (3, (16764500 / 18010377)), (4, (35939597 / 144083016)), (15, (1 / 14)), (16, (15518623 / 288166032))]

def x7Wedge16D2K1G2C7 : X7Evidence := .floor [(0, (337 / 4697440)), (3, (10685 / 15543)), (4, (373045 / 1119096)), (16, (1 / 16)), (17, (5827 / 279774))]

def x7Wedge16D2K1G2C8 : X7Evidence := .floor [(0, (37099 / 299200)), (3, (1 / 2)), (4, (3382039 / 8910000)), (16, (82961 / 1980000)), (17, (40789 / 2227500))]

def x7Wedge16D2K1G2C9 : X7Evidence := .floor [(0, (37099 / 299200)), (3, (1 / 2)), (4, (3382039 / 8910000)), (16, (82961 / 1980000)), (17, (40789 / 2227500))]

def x7Wedge16D2K1G2 : ℕ → X7Evidence
  | 0 => x7Wedge16D2K1G2C0
  | 1 => x7Wedge16D2K1G2C0
  | 2 => x7Wedge16D2K1G2C0
  | 3 => x7Wedge16D2K1G2C1
  | 4 => x7Wedge16D2K1G2C2
  | 5 => x7Wedge16D2K1G2C3
  | 6 => x7Wedge16D2K1G2C4
  | 7 => x7Wedge16D2K1G2C5
  | 8 => x7Wedge16D2K1G2C6
  | 9 => x7Wedge16D2K1G2C7
  | 10 => x7Wedge16D2K1G2C8
  | 11 => x7Wedge16D2K1G2C9
  | _ => .floor []

def x7Wedge16D2K1G1C0 : X7Evidence := .floor [(0, (2917611 / 2618)), (1, (1459069 / 1309)), (2, (1 / 2)), (6, (1 / 2)), (10, (1 / 4))]

def x7Wedge16D2K1G1C1 : X7Evidence := .floor [(0, (309681 / 374)), (1, (154849 / 187)), (6, (1 / 2)), (11, (1 / 4))]

def x7Wedge16D2K1G1C2 : X7Evidence := .floor [(0, (62028 / 187)), (1, (124073 / 374)), (4, (1 / 6)), (6, (1 / 2)), (12, (1 / 6))]

def x7Wedge16D2K1G1C3 : X7Evidence := .floor [(0, (62487 / 748)), (1, (62521 / 748)), (4, (1 / 4)), (6, (1 / 2)), (13, (1 / 8))]

def x7Wedge16D2K1G1C4 : X7Evidence := .shell [(0, (5881563 / 54400)), (1, (58901 / 544)), (3, (7 / 4))] [[(1, (153301 / 598400)), (3, (1 / 4))], [(0, (51551073 / 19176200)), (3, (81396 / 95881)), (4, (1658947 / 383524)), (5, (508375 / 383524)), (7, (1409245 / 191762))], [(1, (349141 / 119680)), (3, (5 / 4)), (5, 1), (6, 1)], [(1, (5625 / 11744)), (2, (1071 / 11744)), (4, (124383 / 23488)), (5, (100895 / 23488)), (7, (16545 / 11744))]]

def x7Wedge16D2K1G1C5 : X7Evidence := .floor [(0, (37099 / 299200)), (3, (1 / 2)), (4, (3382039 / 8910000)), (13, (181961 / 3564000)), (14, (40789 / 4455000))]

def x7Wedge16D2K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge16D2K1G1C0
  | 1 => x7Wedge16D2K1G1C0
  | 2 => x7Wedge16D2K1G1C0
  | 3 => x7Wedge16D2K1G1C1
  | 4 => x7Wedge16D2K1G1C1
  | 5 => x7Wedge16D2K1G1C2
  | 6 => x7Wedge16D2K1G1C2
  | 7 => x7Wedge16D2K1G1C3
  | 8 => x7Wedge16D2K1G1C3
  | 9 => x7Wedge16D2K1G1C4
  | 10 => x7Wedge16D2K1G1C4
  | 11 => x7Wedge16D2K1G1C5
  | _ => .floor []

def x7Wedge16D2K2G2C0 : X7Evidence := .floor [(0, (253125 / 1244606)), (4, (306791 / 1244606)), (6, (312605 / 1244606)), (10, (2907 / 2489212))]

def x7Wedge16D2K2G2C1 : X7Evidence := .floor [(0, (331364439 / 1638890000)), (3, (5814 / 4097225)), (4, (4027457 / 16388900)), (6, (4120481 / 16388900)), (11, (5814 / 4097225))]

def x7Wedge16D2K2G2C2 : X7Evidence := .floor [(0, (11714949 / 58473200)), (3, (342 / 94589)), (4, (92537 / 378356)), (6, (95273 / 378356)), (12, (171 / 94589))]

def x7Wedge16D2K2G2C3 : X7Evidence := .floor [(0, (184093317 / 933930800)), (3, (17442 / 2334827)), (4, (2265059 / 9339308)), (6, (2358083 / 9339308)), (13, (5814 / 2334827))]

def x7Wedge16D2K2G2C4 : X7Evidence := .floor [(0, (27614439 / 145362800)), (3, (5814 / 363407)), (4, (345965 / 1453628)), (6, (369221 / 1453628)), (14, (2907 / 726814))]

def x7Wedge16D2K2G2C5 : X7Evidence := .floor [(0, (3314439 / 19741040)), (3, (29070 / 246763)), (4, (229321 / 987052)), (6, (206065 / 987052)), (14, (2907 / 493526))]

def x7Wedge16D2K2G2C6 : X7Evidence := .floor [(0, (3314439 / 19741040)), (3, (29070 / 246763)), (4, (229321 / 987052)), (6, (206065 / 987052)), (14, (2907 / 493526))]

def x7Wedge16D2K2G2C7 : X7Evidence := .floor [(0, (3314439 / 19741040)), (3, (29070 / 246763)), (4, (229321 / 987052)), (6, (206065 / 987052)), (14, (2907 / 493526))]

def x7Wedge16D2K2G2 : ℕ → X7Evidence
  | 0 => x7Wedge16D2K2G2C0
  | 1 => x7Wedge16D2K2G2C0
  | 2 => x7Wedge16D2K2G2C0
  | 3 => x7Wedge16D2K2G2C0
  | 4 => x7Wedge16D2K2G2C0
  | 5 => x7Wedge16D2K2G2C1
  | 6 => x7Wedge16D2K2G2C2
  | 7 => x7Wedge16D2K2G2C3
  | 8 => x7Wedge16D2K2G2C4
  | 9 => x7Wedge16D2K2G2C5
  | 10 => x7Wedge16D2K2G2C6
  | 11 => x7Wedge16D2K2G2C7
  | _ => .floor []

def x7Wedge16D2K2G1C0 : X7Evidence := .floor [(0, (253125 / 1244606)), (4, (306791 / 1244606)), (6, (312605 / 1244606)), (10, (2907 / 2489212))]

def x7Wedge16D2K2G1C1 : X7Evidence := .floor [(0, (11714949 / 58473200)), (3, (342 / 94589)), (4, (92537 / 378356)), (6, (95273 / 378356)), (11, (171 / 94589))]

def x7Wedge16D2K2G1C2 : X7Evidence := .floor [(0, (27614439 / 145362800)), (3, (5814 / 363407)), (4, (345965 / 1453628)), (6, (369221 / 1453628)), (12, (2907 / 726814))]

def x7Wedge16D2K2G1C3 : X7Evidence := .floor [(0, (3314439 / 19741040)), (3, (29070 / 246763)), (4, (229321 / 987052)), (6, (206065 / 987052)), (12, (2907 / 493526))]

def x7Wedge16D2K2G1C4 : X7Evidence := .floor [(0, (3314439 / 19741040)), (3, (29070 / 246763)), (4, (229321 / 987052)), (6, (206065 / 987052)), (12, (2907 / 493526))]

def x7Wedge16D2K2G1 : ℕ → X7Evidence
  | 0 => x7Wedge16D2K2G1C0
  | 1 => x7Wedge16D2K2G1C0
  | 2 => x7Wedge16D2K2G1C0
  | 3 => x7Wedge16D2K2G1C0
  | 4 => x7Wedge16D2K2G1C0
  | 5 => x7Wedge16D2K2G1C1
  | 6 => x7Wedge16D2K2G1C1
  | 7 => x7Wedge16D2K2G1C2
  | 8 => x7Wedge16D2K2G1C2
  | 9 => x7Wedge16D2K2G1C3
  | 10 => x7Wedge16D2K2G1C3
  | 11 => x7Wedge16D2K2G1C4
  | _ => .floor []

def x7Wedge16D3K1G3C0 : X7Evidence := .floor [(0, (143967 / 187)), (1, (431833 / 561)), (6, (1 / 3)), (10, (1 / 6))]

def x7Wedge16D3K1G3C1 : X7Evidence := .floor [(0, (82092 / 187)), (1, (246208 / 561)), (4, (1 / 9)), (6, (1 / 3)), (11, (1 / 9))]

def x7Wedge16D3K1G3C2 : X7Evidence := .floor [(0, (102309 / 374)), (1, (306791 / 1122)), (4, (1 / 6)), (6, (1 / 3)), (12, (1 / 12))]

def x7Wedge16D3K1G3C3 : X7Evidence := .floor [(0, (32592 / 187)), (1, (97708 / 561)), (4, (1 / 5)), (6, (1 / 3)), (13, (1 / 15))]

def x7Wedge16D3K1G3C4 : X7Evidence := .floor [(0, (20217 / 187)), (1, (60583 / 561)), (4, (2 / 9)), (6, (1 / 3)), (14, (1 / 18))]

def x7Wedge16D3K1G3C5 : X7Evidence := .floor [(0, (79644 / 1309)), (1, (238456 / 3927)), (4, (5 / 21)), (6, (1 / 3)), (15, (1 / 21))]

def x7Wedge16D3K1G3C6 : X7Evidence := .floor [(1, (175495 / 2061794)), (3, (14702000 / 18010377)), (4, (7228829 / 36020754)), (15, (1 / 21)), (16, (1347541 / 72041508))]

def x7Wedge16D3K1G3C7 : X7Evidence := .floor [(0, (1033 / 74800)), (3, (2 / 3)), (4, (547693 / 2227500)), (15, (9182 / 556875)), (16, (121351 / 4455000))]

def x7Wedge16D3K1G3C8 : X7Evidence := .floor [(0, (1033 / 74800)), (3, (2 / 3)), (4, (547693 / 2227500)), (15, (9182 / 556875)), (16, (121351 / 4455000))]

def x7Wedge16D3K1G3C9 : X7Evidence := .floor [(0, (1033 / 74800)), (3, (2 / 3)), (4, (547693 / 2227500)), (15, (9182 / 556875)), (16, (121351 / 4455000))]

def x7Wedge16D3K1G3 : ℕ → X7Evidence
  | 0 => x7Wedge16D3K1G3C0
  | 1 => x7Wedge16D3K1G3C0
  | 2 => x7Wedge16D3K1G3C0
  | 3 => x7Wedge16D3K1G3C1
  | 4 => x7Wedge16D3K1G3C2
  | 5 => x7Wedge16D3K1G3C3
  | 6 => x7Wedge16D3K1G3C4
  | 7 => x7Wedge16D3K1G3C5
  | 8 => x7Wedge16D3K1G3C6
  | 9 => x7Wedge16D3K1G3C7
  | 10 => x7Wedge16D3K1G3C8
  | 11 => x7Wedge16D3K1G3C9
  | _ => .floor []

def x7Wedge16D3K1G1C0 : X7Evidence := .floor [(0, (82092 / 187)), (1, (246208 / 561)), (4, (1 / 9)), (6, (1 / 3)), (10, (1 / 9))]

def x7Wedge16D3K1G1C1 : X7Evidence := .floor [(0, (20217 / 187)), (1, (60583 / 561)), (4, (2 / 9)), (6, (1 / 3)), (11, (1 / 18))]

def x7Wedge16D3K1G1C2 : X7Evidence := .floor [(0, (90919 / 906675)), (3, (10336 / 326403)), (4, (740935 / 2937627)), (6, (1 / 3)), (12, (119137 / 2937627))]

def x7Wedge16D3K1G1C3 : X7Evidence := .floor [(0, (6273411 / 29797900)), (3, (59432 / 893937)), (4, (2443537 / 8045433)), (6, (59614 / 297979)), (12, (119137 / 8045433))]

def x7Wedge16D3K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge16D3K1G1C0
  | 1 => x7Wedge16D3K1G1C0
  | 2 => x7Wedge16D3K1G1C0
  | 3 => x7Wedge16D3K1G1C0
  | 4 => x7Wedge16D3K1G1C1
  | 5 => x7Wedge16D3K1G1C1
  | 6 => x7Wedge16D3K1G1C1
  | 7 => x7Wedge16D3K1G1C2
  | 8 => x7Wedge16D3K1G1C2
  | 9 => x7Wedge16D3K1G1C2
  | 10 => x7Wedge16D3K1G1C3
  | 11 => x7Wedge16D3K1G1C3
  | _ => .floor []

def x7Wedge16D4K1G4C0 : X7Evidence := .floor [(0, (1196973 / 5882800)), (3, (646 / 397089)), (4, (394505 / 1588356)), (6, (1 / 4)), (10, (323 / 397089))]

def x7Wedge16D4K1G4C1 : X7Evidence := .floor [(0, (6272757 / 30945200)), (3, (646 / 232089)), (4, (691099 / 2785068)), (6, (1 / 4)), (11, (646 / 696267))]

def x7Wedge16D4K1G4C2 : X7Evidence := .floor [(0, (1340919 / 6648400)), (3, (646 / 149589)), (4, (148297 / 598356)), (6, (1 / 4)), (12, (323 / 299178))]

def x7Wedge16D4K1G4C3 : X7Evidence := .floor [(0, (296973 / 1482800)), (3, (646 / 100089)), (4, (495277 / 2001780)), (6, (1 / 4)), (13, (646 / 500445))]

def x7Wedge16D4K1G4C4 : X7Evidence := .floor [(0, (93303 / 470800)), (3, (34 / 3531)), (4, (10457 / 42372)), (6, (1 / 4)), (14, (17 / 10593))]

def x7Wedge16D4K1G4C5 : X7Evidence := .floor [(0, (2636433 / 13538800)), (3, (266 / 17919)), (4, (17615 / 71676)), (6, (1 / 4)), (15, (38 / 17919))]

def x7Wedge16D4K1G4C6 : X7Evidence := .floor [(1, (779585 / 16494352)), (3, (13670750 / 18010377)), (4, (50806351 / 288166032)), (15, (1 / 28)), (16, (651869 / 576332064))]

def x7Wedge16D4K1G4C7 : X7Evidence := .floor [(1, (24703 / 598400)), (3, (3 / 4)), (4, (35450267 / 198000000)), (15, (1674733 / 49500000)), (16, (651869 / 396000000))]

def x7Wedge16D4K1G4C8 : X7Evidence := .floor [(1, (24703 / 598400)), (3, (3 / 4)), (4, (35450267 / 198000000)), (15, (1674733 / 49500000)), (16, (651869 / 396000000))]

def x7Wedge16D4K1G4C9 : X7Evidence := .floor [(1, (24703 / 598400)), (3, (3 / 4)), (4, (35450267 / 198000000)), (15, (1674733 / 49500000)), (16, (651869 / 396000000))]

def x7Wedge16D4K1G4 : ℕ → X7Evidence
  | 0 => x7Wedge16D4K1G4C0
  | 1 => x7Wedge16D4K1G4C0
  | 2 => x7Wedge16D4K1G4C0
  | 3 => x7Wedge16D4K1G4C1
  | 4 => x7Wedge16D4K1G4C2
  | 5 => x7Wedge16D4K1G4C3
  | 6 => x7Wedge16D4K1G4C4
  | 7 => x7Wedge16D4K1G4C5
  | 8 => x7Wedge16D4K1G4C6
  | 9 => x7Wedge16D4K1G4C7
  | 10 => x7Wedge16D4K1G4C8
  | 11 => x7Wedge16D4K1G4C9
  | _ => .floor []

def x7Wedge16D4K1G1C0 : X7Evidence := .floor [(0, (1340919 / 6648400)), (3, (646 / 149589)), (4, (148297 / 598356)), (6, (1 / 4)), (10, (323 / 299178))]

def x7Wedge16D4K1G1C1 : X7Evidence := .floor [(0, (2181 / 11600)), (3, (646 / 25839)), (4, (25193 / 103356)), (6, (1 / 4)), (11, (323 / 103356))]

def x7Wedge16D4K1G1C2 : X7Evidence := .floor [(0, (11968317 / 69691600)), (3, (17442 / 174229)), (4, (168415 / 696916)), (6, (150973 / 696916)), (11, (2907 / 696916))]

def x7Wedge16D4K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge16D4K1G1C0
  | 1 => x7Wedge16D4K1G1C0
  | 2 => x7Wedge16D4K1G1C0
  | 3 => x7Wedge16D4K1G1C0
  | 4 => x7Wedge16D4K1G1C0
  | 5 => x7Wedge16D4K1G1C1
  | 6 => x7Wedge16D4K1G1C1
  | 7 => x7Wedge16D4K1G1C1
  | 8 => x7Wedge16D4K1G1C1
  | 9 => x7Wedge16D4K1G1C2
  | 10 => x7Wedge16D4K1G1C2
  | 11 => x7Wedge16D4K1G1C2
  | _ => .floor []

def x7Wedge16D4K1G2C0 : X7Evidence := .floor [(0, (1196973 / 5882800)), (3, (646 / 397089)), (4, (394505 / 1588356)), (6, (1 / 4)), (10, (323 / 397089))]

def x7Wedge16D4K1G2C1 : X7Evidence := .floor [(0, (1340919 / 6648400)), (3, (646 / 149589)), (4, (148297 / 598356)), (6, (1 / 4)), (11, (323 / 299178))]

def x7Wedge16D4K1G2C2 : X7Evidence := .floor [(0, (93303 / 470800)), (3, (34 / 3531)), (4, (10457 / 42372)), (6, (1 / 4)), (12, (17 / 10593))]

def x7Wedge16D4K1G2C3 : X7Evidence := .floor [(0, (2181 / 11600)), (3, (646 / 25839)), (4, (25193 / 103356)), (6, (1 / 4)), (13, (323 / 103356))]

def x7Wedge16D4K1G2C4 : X7Evidence := .floor [(0, (11968317 / 69691600)), (3, (17442 / 174229)), (4, (168415 / 696916)), (6, (150973 / 696916)), (13, (2907 / 696916))]

def x7Wedge16D4K1G2C5 : X7Evidence := .floor [(0, (11968317 / 69691600)), (3, (17442 / 174229)), (4, (168415 / 696916)), (6, (150973 / 696916)), (13, (2907 / 696916))]

def x7Wedge16D4K1G2 : ℕ → X7Evidence
  | 0 => x7Wedge16D4K1G2C0
  | 1 => x7Wedge16D4K1G2C0
  | 2 => x7Wedge16D4K1G2C0
  | 3 => x7Wedge16D4K1G2C1
  | 4 => x7Wedge16D4K1G2C1
  | 5 => x7Wedge16D4K1G2C2
  | 6 => x7Wedge16D4K1G2C2
  | 7 => x7Wedge16D4K1G2C3
  | 8 => x7Wedge16D4K1G2C3
  | 9 => x7Wedge16D4K1G2C4
  | 10 => x7Wedge16D4K1G2C4
  | 11 => x7Wedge16D4K1G2C5
  | _ => .floor []

def x7Wedge16D5K1G5C0 : X7Evidence := .floor [(0, (7353999 / 748000)), (1, (14525 / 1496)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge16D5K1G5C1 : X7Evidence := .floor [(0, (7353999 / 748000)), (1, (14525 / 1496)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge16D5K1G5C2 : X7Evidence := .floor [(0, (7353999 / 748000)), (1, (14525 / 1496)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge16D5K1G5C3 : X7Evidence := .floor [(0, (7353999 / 748000)), (1, (14525 / 1496)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge16D5K1G5C4 : X7Evidence := .floor [(0, (7353999 / 748000)), (1, (14525 / 1496)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge16D5K1G5C5 : X7Evidence := .floor [(0, (7353999 / 748000)), (1, (14525 / 1496)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge16D5K1G5C6 : X7Evidence := .floor [(0, (7353999 / 748000)), (1, (14525 / 1496)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge16D5K1G5C7 : X7Evidence := .floor [(0, (7353999 / 748000)), (1, (14525 / 1496)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge16D5K1G5C8 : X7Evidence := .floor [(0, (7353999 / 748000)), (1, (14525 / 1496)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge16D5K1G5C9 : X7Evidence := .floor [(0, (7353999 / 748000)), (1, (14525 / 1496)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge16D5K1G5 : ℕ → X7Evidence
  | 0 => x7Wedge16D5K1G5C0
  | 1 => x7Wedge16D5K1G5C0
  | 2 => x7Wedge16D5K1G5C0
  | 3 => x7Wedge16D5K1G5C1
  | 4 => x7Wedge16D5K1G5C2
  | 5 => x7Wedge16D5K1G5C3
  | 6 => x7Wedge16D5K1G5C4
  | 7 => x7Wedge16D5K1G5C5
  | 8 => x7Wedge16D5K1G5C6
  | 9 => x7Wedge16D5K1G5C7
  | 10 => x7Wedge16D5K1G5C8
  | 11 => x7Wedge16D5K1G5C9
  | _ => .floor []

def x7Wedge16D5K1G1C0 : X7Evidence := .floor [(0, (7353999 / 748000)), (1, (14525 / 1496)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge16D5K1G1C1 : X7Evidence := .floor [(0, (7353999 / 748000)), (1, (14525 / 1496)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge16D5K1G1C2 : X7Evidence := .floor [(0, (7353999 / 748000)), (1, (14525 / 1496)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge16D5K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge16D5K1G1C0
  | 1 => x7Wedge16D5K1G1C0
  | 2 => x7Wedge16D5K1G1C0
  | 3 => x7Wedge16D5K1G1C0
  | 4 => x7Wedge16D5K1G1C0
  | 5 => x7Wedge16D5K1G1C0
  | 6 => x7Wedge16D5K1G1C1
  | 7 => x7Wedge16D5K1G1C1
  | 8 => x7Wedge16D5K1G1C1
  | 9 => x7Wedge16D5K1G1C1
  | 10 => x7Wedge16D5K1G1C1
  | 11 => x7Wedge16D5K1G1C2
  | _ => .floor []

def x7Wedge16Cases : X7Type → ℕ → X7Evidence
  | ⟨1, 1, 0⟩ => x7Wedge16D1K1G1
  | ⟨1, 2, 0⟩ => x7Wedge16D1K2G1
  | ⟨1, 3, 0⟩ => x7Wedge16D1K3G1
  | ⟨1, 4, 0⟩ => x7Wedge16D1K4G1
  | ⟨1, 5, 0⟩ => x7Wedge16D1K5G1
  | ⟨2, 1, 0⟩ => x7Wedge16D2K1G2
  | ⟨2, 1, 1⟩ => x7Wedge16D2K1G1
  | ⟨2, 2, 0⟩ => x7Wedge16D2K2G2
  | ⟨2, 2, 1⟩ => x7Wedge16D2K2G1
  | ⟨3, 1, 0⟩ => x7Wedge16D3K1G3
  | ⟨3, 1, 1⟩ => x7Wedge16D3K1G1
  | ⟨3, 1, 2⟩ => x7Wedge16D3K1G1
  | ⟨4, 1, 0⟩ => x7Wedge16D4K1G4
  | ⟨4, 1, 1⟩ => x7Wedge16D4K1G1
  | ⟨4, 1, 2⟩ => x7Wedge16D4K1G2
  | ⟨4, 1, 3⟩ => x7Wedge16D4K1G1
  | ⟨5, 1, 0⟩ => x7Wedge16D5K1G5
  | ⟨5, 1, 1⟩ => x7Wedge16D5K1G1
  | ⟨5, 1, 2⟩ => x7Wedge16D5K1G1
  | ⟨5, 1, 3⟩ => x7Wedge16D5K1G1
  | ⟨5, 1, 4⟩ => x7Wedge16D5K1G1
  | _ => fun _ => .floor []

theorem x7Wedge16Cases_ok : ∀ ty ∈ x7Types, ∀ q ≤ 11,
    (x7Wedge16Cases ty q).ok x7Wedge16Cell ty q = true := by
  intro ty hty q hq
  simp only [x7Types, List.mem_cons, List.not_mem_nil, or_false] at hty
  rcases hty with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> interval_cases q <;> decide +kernel

def x7Wedge16Strip : X7Strip x7Types := ⟨x7Wedge16Cell, x7Wedge16Cases, x7Wedge16Cases_ok⟩

end Erdos361.Certificates.Row24Signed
