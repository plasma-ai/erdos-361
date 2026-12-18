module

public import Erdos361.Certificates.Row24Signed.X7Checker
import Mathlib.Tactic.IntervalCases

/-! # Donor cuts for the lower packing wedge -/

@[expose] public section

namespace Erdos361.Certificates.Row24Signed

def x7Wedge10Cell : Cell := ⟨(1783 / 4050), (7432 / 16875), (18 / 77), (-24 / 77), (-3277847 / 17000000), (8991 / 13600), 0⟩

def x7Wedge10D1K1G1C0 : X7Evidence := .floor [(0, (2821095 / 1309)), (1, (2822625 / 1309)), (2, 2), (6, 1), (10, (1 / 2))]

def x7Wedge10D1K1G1C1 : X7Evidence := .floor [(0, (2444949 / 1309)), (1, (2446275 / 1309)), (2, (3 / 2)), (6, 1), (11, (1 / 2))]

def x7Wedge10D1K1G1C2 : X7Evidence := .floor [(0, (188073 / 119)), (1, (188175 / 119)), (2, 1), (6, 1), (12, (1 / 2))]

def x7Wedge10D1K1G1C3 : X7Evidence := .floor [(0, (1692657 / 1309)), (1, (1693575 / 1309)), (2, (1 / 2)), (6, 1), (13, (1 / 2))]

def x7Wedge10D1K1G1C4 : X7Evidence := .floor [(0, (188073 / 187)), (1, (188175 / 187)), (6, 1), (14, (1 / 2))]

def x7Wedge10D1K1G1C5 : X7Evidence := .floor [(0, (759636 / 1309)), (1, (760350 / 1309)), (4, (1 / 7)), (6, 1), (15, (3 / 7))]

def x7Wedge10D1K1G1C6 : X7Evidence := .floor [(1, (79987 / 211463)), (3, (13961600 / 11083149)), (4, (632305 / 1583307)), (15, (1 / 7)), (16, (1745200 / 11083149))]

def x7Wedge10D1K1G1C7 : X7Evidence := .floor [(1, (6180133 / 17188292)), (3, (933800 / 758307)), (4, (13003889 / 27299052)), (16, (1 / 8)), (17, (933800 / 6824763))]

def x7Wedge10D1K1G1C8 : X7Evidence := .floor [(1, (1009 / 3641)), (3, (108800 / 98307)), (4, (54701 / 98307)), (17, (1 / 9)), (18, (10880 / 98307))]

def x7Wedge10D1K1G1C9 : X7Evidence := .floor [(0, (5 / 11)), (4, (3482 / 4455)), (17, (82 / 891)), (18, (17 / 990))]

def x7Wedge10D1K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge10D1K1G1C0
  | 1 => x7Wedge10D1K1G1C0
  | 2 => x7Wedge10D1K1G1C0
  | 3 => x7Wedge10D1K1G1C1
  | 4 => x7Wedge10D1K1G1C2
  | 5 => x7Wedge10D1K1G1C3
  | 6 => x7Wedge10D1K1G1C4
  | 7 => x7Wedge10D1K1G1C5
  | 8 => x7Wedge10D1K1G1C6
  | 9 => x7Wedge10D1K1G1C7
  | 10 => x7Wedge10D1K1G1C8
  | 11 => x7Wedge10D1K1G1C9
  | _ => .floor []

def x7Wedge10D1K2G1C0 : X7Evidence := .floor [(1, (50625 / 132202)), (2, 1), (4, (55871 / 132202)), (6, (69511 / 132202)), (10, (1705 / 66101))]

def x7Wedge10D1K2G1C1 : X7Evidence := .floor [(0, (489199 / 1309)), (1, (1469450 / 3927)), (2, (5 / 6)), (6, (2 / 3)), (11, (1 / 6))]

def x7Wedge10D1K2G1C2 : X7Evidence := .floor [(0, (21401 / 77)), (1, (64300 / 231)), (2, (2 / 3)), (6, (2 / 3)), (12, (1 / 6))]

def x7Wedge10D1K2G1C3 : X7Evidence := .floor [(0, (238435 / 1309)), (1, (716750 / 3927)), (2, (1 / 2)), (6, (2 / 3)), (13, (1 / 6))]

def x7Wedge10D1K2G1C4 : X7Evidence := .floor [(0, (113053 / 1309)), (1, (340400 / 3927)), (2, (1 / 3)), (6, (2 / 3)), (14, (1 / 6))]

def x7Wedge10D1K2G1C5 : X7Evidence := .floor [(1, (411758 / 4420867)), (3, (528800 / 638307)), (4, (1301594 / 11702295)), (14, (5525749 / 70213770)), (15, (1786679 / 35106885))]

def x7Wedge10D1K2G1C6 : X7Evidence := .floor [(0, (14168680 / 84315121)), (3, (174100000 / 401736753)), (4, (40187749 / 133912251)), (14, (26557271 / 803473506)), (15, (13489741 / 401736753))]

def x7Wedge10D1K2G1C7 : X7Evidence := .floor [(0, (14168680 / 84315121)), (3, (174100000 / 401736753)), (4, (40187749 / 133912251)), (14, (26557271 / 803473506)), (15, (13489741 / 401736753))]

def x7Wedge10D1K2G1 : ℕ → X7Evidence
  | 0 => x7Wedge10D1K2G1C0
  | 1 => x7Wedge10D1K2G1C0
  | 2 => x7Wedge10D1K2G1C0
  | 3 => x7Wedge10D1K2G1C0
  | 4 => x7Wedge10D1K2G1C0
  | 5 => x7Wedge10D1K2G1C1
  | 6 => x7Wedge10D1K2G1C2
  | 7 => x7Wedge10D1K2G1C3
  | 8 => x7Wedge10D1K2G1C4
  | 9 => x7Wedge10D1K2G1C5
  | 10 => x7Wedge10D1K2G1C6
  | 11 => x7Wedge10D1K2G1C7
  | _ => .floor []

def x7Wedge10D1K3G1C0 : X7Evidence := .floor [(1, (11250 / 405611)), (2, (149135 / 405611)), (4, (107341 / 405611)), (6, (149135 / 405611)), (10, (20897 / 1216833))]

def x7Wedge10D1K3G1C1 : X7Evidence := .floor [(1, (11250 / 280229)), (2, (301126 / 840687)), (4, (65547 / 280229)), (6, (107341 / 280229)), (11, (20897 / 840687))]

def x7Wedge10D1K3G1C2 : X7Evidence := .floor [(1, (11250 / 154847)), (2, (1 / 3)), (4, (23753 / 154847)), (6, (65547 / 154847)), (12, (20897 / 464541))]

def x7Wedge10D1K3G1C3 : X7Evidence := .floor [(0, (390 / 4162433)), (3, (40900000 / 59498307)), (4, (4283 / 59498307)), (12, (7436753 / 118996614)), (13, (412915 / 19832769))]

def x7Wedge10D1K3G1C4 : X7Evidence := .floor [(0, (2147245 / 25043414)), (3, (99850000 / 178986753)), (4, (20713247 / 178986753)), (12, (8498506 / 178986753)), (13, (412915 / 59662251))]

def x7Wedge10D1K3G1C5 : X7Evidence := .floor [(0, (2147245 / 25043414)), (3, (99850000 / 178986753)), (4, (20713247 / 178986753)), (12, (8498506 / 178986753)), (13, (412915 / 59662251))]

def x7Wedge10D1K3G1 : ℕ → X7Evidence
  | 0 => x7Wedge10D1K3G1C0
  | 1 => x7Wedge10D1K3G1C0
  | 2 => x7Wedge10D1K3G1C0
  | 3 => x7Wedge10D1K3G1C0
  | 4 => x7Wedge10D1K3G1C0
  | 5 => x7Wedge10D1K3G1C0
  | 6 => x7Wedge10D1K3G1C0
  | 7 => x7Wedge10D1K3G1C1
  | 8 => x7Wedge10D1K3G1C2
  | 9 => x7Wedge10D1K3G1C3
  | 10 => x7Wedge10D1K3G1C4
  | 11 => x7Wedge10D1K3G1C5
  | _ => .floor []

def x7Wedge10D1K4G1C0 : X7Evidence := .floor [(0, (2025 / 13606)), (2, (357 / 6803)), (4, (2509 / 13606)), (6, (3937 / 13606)), (10, (357 / 27212))]

def x7Wedge10D1K4G1C1 : X7Evidence := .floor [(0, (1843317 / 19982072)), (3, (67500 / 146927)), (4, (34427 / 587708)), (6, (34427 / 587708)), (10, (5625 / 146927))]

def x7Wedge10D1K4G1C2 : X7Evidence := .floor [(0, (1843317 / 19982072)), (3, (67500 / 146927)), (4, (34427 / 587708)), (6, (34427 / 587708)), (10, (5625 / 146927))]

def x7Wedge10D1K4G1C3 : X7Evidence := .floor [(0, (1843317 / 19982072)), (3, (67500 / 146927)), (4, (34427 / 587708)), (6, (34427 / 587708)), (10, (5625 / 146927))]

def x7Wedge10D1K4G1 : ℕ → X7Evidence
  | 0 => x7Wedge10D1K4G1C0
  | 1 => x7Wedge10D1K4G1C0
  | 2 => x7Wedge10D1K4G1C0
  | 3 => x7Wedge10D1K4G1C0
  | 4 => x7Wedge10D1K4G1C0
  | 5 => x7Wedge10D1K4G1C0
  | 6 => x7Wedge10D1K4G1C0
  | 7 => x7Wedge10D1K4G1C0
  | 8 => x7Wedge10D1K4G1C0
  | 9 => x7Wedge10D1K4G1C1
  | 10 => x7Wedge10D1K4G1C2
  | 11 => x7Wedge10D1K4G1C3
  | _ => .floor []

def x7Wedge10D1K5G1C0 : X7Evidence := .floor [(0, (1361001 / 149600)), (1, (3356753 / 374000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge10D1K5G1C1 : X7Evidence := .floor [(0, (1361001 / 149600)), (1, (3356753 / 374000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge10D1K5G1 : ℕ → X7Evidence
  | 0 => x7Wedge10D1K5G1C0
  | 1 => x7Wedge10D1K5G1C0
  | 2 => x7Wedge10D1K5G1C0
  | 3 => x7Wedge10D1K5G1C0
  | 4 => x7Wedge10D1K5G1C0
  | 5 => x7Wedge10D1K5G1C0
  | 6 => x7Wedge10D1K5G1C0
  | 7 => x7Wedge10D1K5G1C0
  | 8 => x7Wedge10D1K5G1C0
  | 9 => x7Wedge10D1K5G1C0
  | 10 => x7Wedge10D1K5G1C0
  | 11 => x7Wedge10D1K5G1C1
  | _ => .floor []

def x7Wedge10D2K1G2C0 : X7Evidence := .floor [(0, (2920773 / 2618)), (1, (1460650 / 1309)), (2, (1 / 2)), (6, (1 / 2)), (10, (1 / 4))]

def x7Wedge10D2K1G2C1 : X7Evidence := .floor [(0, (2544627 / 2618)), (1, (1272475 / 1309)), (2, (1 / 4)), (6, (1 / 2)), (11, (1 / 4))]

def x7Wedge10D2K1G2C2 : X7Evidence := .floor [(0, (309783 / 374)), (1, (154900 / 187)), (6, (1 / 2)), (12, (1 / 4))]

def x7Wedge10D2K1G2C3 : X7Evidence := .floor [(0, (99204 / 187)), (1, (198425 / 374)), (4, (1 / 10)), (6, (1 / 2)), (13, (1 / 5))]

def x7Wedge10D2K1G2C4 : X7Evidence := .floor [(0, (62079 / 187)), (1, (124175 / 374)), (4, (1 / 6)), (6, (1 / 2)), (14, (1 / 6))]

def x7Wedge10D2K1G2C5 : X7Evidence := .floor [(0, (248928 / 1309)), (1, (497975 / 2618)), (4, (3 / 14)), (6, (1 / 2)), (15, (1 / 7))]

def x7Wedge10D2K1G2C6 : X7Evidence := .floor [(1, (265271 / 1691704)), (3, (10249100 / 11083149)), (4, (3178727 / 12666456)), (15, (1 / 14)), (16, (9415051 / 177330384))]

def x7Wedge10D2K1G2C7 : X7Evidence := .floor [(0, (11795 / 173377424)), (3, (3943750 / 5736753)), (4, (137686355 / 413046216)), (16, (1 / 16)), (17, (2150747 / 103261554))]

def x7Wedge10D2K1G2C8 : X7Evidence := .floor [(0, (37099 / 299200)), (3, (1 / 2)), (4, (169213247 / 445500000)), (16, (4036753 / 99000000)), (17, (2150747 / 111375000))]

def x7Wedge10D2K1G2C9 : X7Evidence := .floor [(0, (37099 / 299200)), (3, (1 / 2)), (4, (169213247 / 445500000)), (16, (4036753 / 99000000)), (17, (2150747 / 111375000))]

def x7Wedge10D2K1G2 : ℕ → X7Evidence
  | 0 => x7Wedge10D2K1G2C0
  | 1 => x7Wedge10D2K1G2C0
  | 2 => x7Wedge10D2K1G2C0
  | 3 => x7Wedge10D2K1G2C1
  | 4 => x7Wedge10D2K1G2C2
  | 5 => x7Wedge10D2K1G2C3
  | 6 => x7Wedge10D2K1G2C4
  | 7 => x7Wedge10D2K1G2C5
  | 8 => x7Wedge10D2K1G2C6
  | 9 => x7Wedge10D2K1G2C7
  | 10 => x7Wedge10D2K1G2C8
  | 11 => x7Wedge10D2K1G2C9
  | _ => .floor []

def x7Wedge10D2K1G1C0 : X7Evidence := .floor [(0, (2920773 / 2618)), (1, (1460650 / 1309)), (2, (1 / 2)), (6, (1 / 2)), (10, (1 / 4))]

def x7Wedge10D2K1G1C1 : X7Evidence := .floor [(0, (309783 / 374)), (1, (154900 / 187)), (6, (1 / 2)), (11, (1 / 4))]

def x7Wedge10D2K1G1C2 : X7Evidence := .floor [(0, (62079 / 187)), (1, (124175 / 374)), (4, (1 / 6)), (6, (1 / 2)), (12, (1 / 6))]

def x7Wedge10D2K1G1C3 : X7Evidence := .floor [(0, (62691 / 748)), (1, (62725 / 748)), (4, (1 / 4)), (6, (1 / 2)), (13, (1 / 8))]

def x7Wedge10D2K1G1C4 : X7Evidence := .floor [(1, (411949 / 495176)), (3, (191300 / 98307)), (4, (337433 / 3932280)), (13, (1 / 16)), (14, (284293 / 1966140))]

def x7Wedge10D2K1G1C5 : X7Evidence := .floor [(0, (37099 / 299200)), (3, (1 / 2)), (4, (169213247 / 445500000)), (13, (8986753 / 178200000)), (14, (2150747 / 222750000))]

def x7Wedge10D2K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge10D2K1G1C0
  | 1 => x7Wedge10D2K1G1C0
  | 2 => x7Wedge10D2K1G1C0
  | 3 => x7Wedge10D2K1G1C1
  | 4 => x7Wedge10D2K1G1C1
  | 5 => x7Wedge10D2K1G1C2
  | 6 => x7Wedge10D2K1G1C2
  | 7 => x7Wedge10D2K1G1C3
  | 8 => x7Wedge10D2K1G1C3
  | 9 => x7Wedge10D2K1G1C4
  | 10 => x7Wedge10D2K1G1C4
  | 11 => x7Wedge10D2K1G1C5
  | _ => .floor []

def x7Wedge10D2K2G2C0 : X7Evidence := .floor [(0, (10125 / 49874)), (4, (12239 / 49874)), (6, (12545 / 49874)), (10, (153 / 99748))]

def x7Wedge10D2K2G2C1 : X7Evidence := .floor [(0, (331364439 / 1644854024)), (3, (382500 / 205606753)), (4, (201016753 / 822427012)), (6, (207136753 / 822427012)), (11, (382500 / 205606753))]

def x7Wedge10D2K2G2C2 : X7Evidence := .floor [(0, (11714949 / 58852184)), (3, (382500 / 80921753)), (4, (78626753 / 323687012)), (6, (81686753 / 323687012)), (12, (191250 / 80921753))]

def x7Wedge10D2K2G2C3 : X7Evidence := .floor [(0, (184093317 / 944642072)), (3, (1147500 / 118080259)), (4, (113490259 / 472321036)), (6, (119610259 / 472321036)), (13, (382500 / 118080259))]

def x7Wedge10D2K2G2C4 : X7Evidence := .floor [(0, (27614439 / 148634024)), (3, (382500 / 18579253)), (4, (17431753 / 74317012)), (6, (18961753 / 74317012)), (14, (95625 / 18579253))]

def x7Wedge10D2K2G2C5 : X7Evidence := .floor [(0, (3314439 / 20858024)), (3, (382500 / 2607253)), (4, (2377753 / 10429012)), (6, (2071753 / 10429012)), (14, (19125 / 2607253))]

def x7Wedge10D2K2G2C6 : X7Evidence := .floor [(0, (3314439 / 20858024)), (3, (382500 / 2607253)), (4, (2377753 / 10429012)), (6, (2071753 / 10429012)), (14, (19125 / 2607253))]

def x7Wedge10D2K2G2C7 : X7Evidence := .floor [(0, (3314439 / 20858024)), (3, (382500 / 2607253)), (4, (2377753 / 10429012)), (6, (2071753 / 10429012)), (14, (19125 / 2607253))]

def x7Wedge10D2K2G2 : ℕ → X7Evidence
  | 0 => x7Wedge10D2K2G2C0
  | 1 => x7Wedge10D2K2G2C0
  | 2 => x7Wedge10D2K2G2C0
  | 3 => x7Wedge10D2K2G2C0
  | 4 => x7Wedge10D2K2G2C0
  | 5 => x7Wedge10D2K2G2C1
  | 6 => x7Wedge10D2K2G2C2
  | 7 => x7Wedge10D2K2G2C3
  | 8 => x7Wedge10D2K2G2C4
  | 9 => x7Wedge10D2K2G2C5
  | 10 => x7Wedge10D2K2G2C6
  | 11 => x7Wedge10D2K2G2C7
  | _ => .floor []

def x7Wedge10D2K2G1C0 : X7Evidence := .floor [(0, (10125 / 49874)), (4, (12239 / 49874)), (6, (12545 / 49874)), (10, (153 / 99748))]

def x7Wedge10D2K2G1C1 : X7Evidence := .floor [(0, (11714949 / 58852184)), (3, (382500 / 80921753)), (4, (78626753 / 323687012)), (6, (81686753 / 323687012)), (11, (191250 / 80921753))]

def x7Wedge10D2K2G1C2 : X7Evidence := .floor [(0, (27614439 / 148634024)), (3, (382500 / 18579253)), (4, (17431753 / 74317012)), (6, (18961753 / 74317012)), (12, (95625 / 18579253))]

def x7Wedge10D2K2G1C3 : X7Evidence := .floor [(0, (3314439 / 20858024)), (3, (382500 / 2607253)), (4, (2377753 / 10429012)), (6, (2071753 / 10429012)), (12, (19125 / 2607253))]

def x7Wedge10D2K2G1C4 : X7Evidence := .floor [(0, (3314439 / 20858024)), (3, (382500 / 2607253)), (4, (2377753 / 10429012)), (6, (2071753 / 10429012)), (12, (19125 / 2607253))]

def x7Wedge10D2K2G1 : ℕ → X7Evidence
  | 0 => x7Wedge10D2K2G1C0
  | 1 => x7Wedge10D2K2G1C0
  | 2 => x7Wedge10D2K2G1C0
  | 3 => x7Wedge10D2K2G1C0
  | 4 => x7Wedge10D2K2G1C0
  | 5 => x7Wedge10D2K2G1C1
  | 6 => x7Wedge10D2K2G1C1
  | 7 => x7Wedge10D2K2G1C2
  | 8 => x7Wedge10D2K2G1C2
  | 9 => x7Wedge10D2K2G1C3
  | 10 => x7Wedge10D2K2G1C3
  | 11 => x7Wedge10D2K2G1C4
  | _ => .floor []

def x7Wedge10D3K1G3C0 : X7Evidence := .floor [(0, (143831 / 187)), (1, (431425 / 561)), (6, (1 / 3)), (10, (1 / 6))]

def x7Wedge10D3K1G3C1 : X7Evidence := .floor [(0, (81956 / 187)), (1, (245800 / 561)), (4, (1 / 9)), (6, (1 / 3)), (11, (1 / 9))]

def x7Wedge10D3K1G3C2 : X7Evidence := .floor [(0, (102037 / 374)), (1, (305975 / 1122)), (4, (1 / 6)), (6, (1 / 3)), (12, (1 / 12))]

def x7Wedge10D3K1G3C3 : X7Evidence := .floor [(0, (32456 / 187)), (1, (97300 / 561)), (4, (1 / 5)), (6, (1 / 3)), (13, (1 / 15))]

def x7Wedge10D3K1G3C4 : X7Evidence := .floor [(0, (20081 / 187)), (1, (60175 / 561)), (4, (2 / 9)), (6, (1 / 3)), (14, (1 / 18))]

def x7Wedge10D3K1G3C5 : X7Evidence := .floor [(0, (78692 / 1309)), (1, (235600 / 3927)), (4, (5 / 21)), (6, (1 / 3)), (15, (1 / 21))]

def x7Wedge10D3K1G3C6 : X7Evidence := .floor [(1, (35099 / 422926)), (3, (9011600 / 11083149)), (4, (638039 / 3166614)), (15, (1 / 21)), (16, (811417 / 44332596))]

def x7Wedge10D3K1G3C7 : X7Evidence := .floor [(0, (1033 / 74800)), (3, (2 / 3)), (4, (27387749 / 111375000)), (15, (456001 / 27843750)), (16, (6089243 / 222750000))]

def x7Wedge10D3K1G3C8 : X7Evidence := .floor [(0, (1033 / 74800)), (3, (2 / 3)), (4, (27387749 / 111375000)), (15, (456001 / 27843750)), (16, (6089243 / 222750000))]

def x7Wedge10D3K1G3C9 : X7Evidence := .floor [(0, (1033 / 74800)), (3, (2 / 3)), (4, (27387749 / 111375000)), (15, (456001 / 27843750)), (16, (6089243 / 222750000))]

def x7Wedge10D3K1G3 : ℕ → X7Evidence
  | 0 => x7Wedge10D3K1G3C0
  | 1 => x7Wedge10D3K1G3C0
  | 2 => x7Wedge10D3K1G3C0
  | 3 => x7Wedge10D3K1G3C1
  | 4 => x7Wedge10D3K1G3C2
  | 5 => x7Wedge10D3K1G3C3
  | 6 => x7Wedge10D3K1G3C4
  | 7 => x7Wedge10D3K1G3C5
  | 8 => x7Wedge10D3K1G3C6
  | 9 => x7Wedge10D3K1G3C7
  | 10 => x7Wedge10D3K1G3C8
  | 11 => x7Wedge10D3K1G3C9
  | _ => .floor []

def x7Wedge10D3K1G1C0 : X7Evidence := .floor [(0, (81956 / 187)), (1, (245800 / 561)), (4, (1 / 9)), (6, (1 / 3)), (10, (1 / 9))]

def x7Wedge10D3K1G1C1 : X7Evidence := .floor [(0, (20081 / 187)), (1, (60175 / 561)), (4, (2 / 9)), (6, (1 / 3)), (11, (1 / 18))]

def x7Wedge10D3K1G1C2 : X7Evidence := .floor [(0, (181838 / 1912251)), (3, (680000 / 17210259)), (4, (38797271 / 154892331)), (6, (1 / 3)), (12, (6416753 / 154892331))]

def x7Wedge10D3K1G1C3 : X7Evidence := .floor [(0, (6273411 / 30680518)), (3, (3910000 / 46020777)), (4, (125228825 / 414186993)), (6, (2974502 / 15340259)), (12, (6416753 / 414186993))]

def x7Wedge10D3K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge10D3K1G1C0
  | 1 => x7Wedge10D3K1G1C0
  | 2 => x7Wedge10D3K1G1C0
  | 3 => x7Wedge10D3K1G1C0
  | 4 => x7Wedge10D3K1G1C1
  | 5 => x7Wedge10D3K1G1C1
  | 6 => x7Wedge10D3K1G1C1
  | 7 => x7Wedge10D3K1G1C2
  | 8 => x7Wedge10D3K1G1C2
  | 9 => x7Wedge10D3K1G1C2
  | 10 => x7Wedge10D3K1G1C3
  | 11 => x7Wedge10D3K1G1C3
  | _ => .floor []

def x7Wedge10D4K1G4C0 : X7Evidence := .floor [(0, (1196973 / 5892568)), (3, (42500 / 19887417)), (4, (19717417 / 79549668)), (6, (1 / 4)), (10, (21250 / 19887417))]

def x7Wedge10D4K1G4C1 : X7Evidence := .floor [(0, (6272757 / 31033112)), (3, (42500 / 11637417)), (4, (34572251 / 139649004)), (6, (1 / 4)), (11, (42500 / 34912251))]

def x7Wedge10D4K1G4C2 : X7Evidence := .floor [(0, (1340919 / 6677704)), (3, (42500 / 7512417)), (4, (7427417 / 30049668)), (6, (1 / 4)), (12, (10625 / 7512417))]

def x7Wedge10D4K1G4C3 : X7Evidence := .floor [(0, (296973 / 1492568)), (3, (42500 / 5037417)), (4, (4969417 / 20149668)), (6, (1 / 4)), (13, (8500 / 5037417))]

def x7Wedge10D4K1G4C4 : X7Evidence := .floor [(0, (1772757 / 9033112)), (3, (42500 / 3387417)), (4, (9992251 / 40649004)), (6, (1 / 4)), (14, (21250 / 10162251))]

def x7Wedge10D4K1G4C5 : X7Evidence := .floor [(0, (2636433 / 13743928)), (3, (297500 / 15461919)), (4, (15121919 / 61847676)), (6, (1 / 4)), (15, (42500 / 15461919))]

def x7Wedge10D4K1G4C6 : X7Evidence := .floor [(1, (155917 / 3383408)), (3, (8392850 / 11083149)), (4, (4477741 / 25332912)), (15, (1 / 28)), (16, (321953 / 354660768))]

def x7Wedge10D4K1G4C7 : X7Evidence := .floor [(1, (24703 / 598400)), (3, (3 / 4)), (4, (21260279 / 118800000)), (15, (1014721 / 29700000)), (16, (321953 / 237600000))]

def x7Wedge10D4K1G4C8 : X7Evidence := .floor [(1, (24703 / 598400)), (3, (3 / 4)), (4, (21260279 / 118800000)), (15, (1014721 / 29700000)), (16, (321953 / 237600000))]

def x7Wedge10D4K1G4C9 : X7Evidence := .floor [(1, (24703 / 598400)), (3, (3 / 4)), (4, (21260279 / 118800000)), (15, (1014721 / 29700000)), (16, (321953 / 237600000))]

def x7Wedge10D4K1G4 : ℕ → X7Evidence
  | 0 => x7Wedge10D4K1G4C0
  | 1 => x7Wedge10D4K1G4C0
  | 2 => x7Wedge10D4K1G4C0
  | 3 => x7Wedge10D4K1G4C1
  | 4 => x7Wedge10D4K1G4C2
  | 5 => x7Wedge10D4K1G4C3
  | 6 => x7Wedge10D4K1G4C4
  | 7 => x7Wedge10D4K1G4C5
  | 8 => x7Wedge10D4K1G4C6
  | 9 => x7Wedge10D4K1G4C7
  | 10 => x7Wedge10D4K1G4C8
  | 11 => x7Wedge10D4K1G4C9
  | _ => .floor []

def x7Wedge10D4K1G1C0 : X7Evidence := .floor [(0, (1340919 / 6677704)), (3, (42500 / 7512417)), (4, (7427417 / 30049668)), (6, (1 / 4)), (10, (10625 / 7512417))]

def x7Wedge10D4K1G1C1 : X7Evidence := .floor [(0, (2181 / 11896)), (3, (42500 / 1324917)), (4, (1282417 / 5299668)), (6, (1 / 4)), (11, (10625 / 2649834))]

def x7Wedge10D4K1G1C2 : X7Evidence := .floor [(0, (11968317 / 73222072)), (3, (1147500 / 9152759)), (4, (8770259 / 36611036)), (6, (7622759 / 36611036)), (11, (95625 / 18305518))]

def x7Wedge10D4K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge10D4K1G1C0
  | 1 => x7Wedge10D4K1G1C0
  | 2 => x7Wedge10D4K1G1C0
  | 3 => x7Wedge10D4K1G1C0
  | 4 => x7Wedge10D4K1G1C0
  | 5 => x7Wedge10D4K1G1C1
  | 6 => x7Wedge10D4K1G1C1
  | 7 => x7Wedge10D4K1G1C1
  | 8 => x7Wedge10D4K1G1C1
  | 9 => x7Wedge10D4K1G1C2
  | 10 => x7Wedge10D4K1G1C2
  | 11 => x7Wedge10D4K1G1C2
  | _ => .floor []

def x7Wedge10D4K1G2C0 : X7Evidence := .floor [(0, (1196973 / 5892568)), (3, (42500 / 19887417)), (4, (19717417 / 79549668)), (6, (1 / 4)), (10, (21250 / 19887417))]

def x7Wedge10D4K1G2C1 : X7Evidence := .floor [(0, (1340919 / 6677704)), (3, (42500 / 7512417)), (4, (7427417 / 30049668)), (6, (1 / 4)), (11, (10625 / 7512417))]

def x7Wedge10D4K1G2C2 : X7Evidence := .floor [(0, (1772757 / 9033112)), (3, (42500 / 3387417)), (4, (9992251 / 40649004)), (6, (1 / 4)), (12, (21250 / 10162251))]

def x7Wedge10D4K1G2C3 : X7Evidence := .floor [(0, (2181 / 11896)), (3, (42500 / 1324917)), (4, (1282417 / 5299668)), (6, (1 / 4)), (13, (10625 / 2649834))]

def x7Wedge10D4K1G2C4 : X7Evidence := .floor [(0, (11968317 / 73222072)), (3, (1147500 / 9152759)), (4, (8770259 / 36611036)), (6, (7622759 / 36611036)), (13, (95625 / 18305518))]

def x7Wedge10D4K1G2C5 : X7Evidence := .floor [(0, (11968317 / 73222072)), (3, (1147500 / 9152759)), (4, (8770259 / 36611036)), (6, (7622759 / 36611036)), (13, (95625 / 18305518))]

def x7Wedge10D4K1G2 : ℕ → X7Evidence
  | 0 => x7Wedge10D4K1G2C0
  | 1 => x7Wedge10D4K1G2C0
  | 2 => x7Wedge10D4K1G2C0
  | 3 => x7Wedge10D4K1G2C1
  | 4 => x7Wedge10D4K1G2C1
  | 5 => x7Wedge10D4K1G2C2
  | 6 => x7Wedge10D4K1G2C2
  | 7 => x7Wedge10D4K1G2C3
  | 8 => x7Wedge10D4K1G2C3
  | 9 => x7Wedge10D4K1G2C4
  | 10 => x7Wedge10D4K1G2C4
  | 11 => x7Wedge10D4K1G2C5
  | _ => .floor []

def x7Wedge10D5K1G5C0 : X7Evidence := .floor [(0, (1361001 / 149600)), (1, (3356753 / 374000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge10D5K1G5C1 : X7Evidence := .floor [(0, (1361001 / 149600)), (1, (3356753 / 374000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge10D5K1G5C2 : X7Evidence := .floor [(0, (1361001 / 149600)), (1, (3356753 / 374000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge10D5K1G5C3 : X7Evidence := .floor [(0, (1361001 / 149600)), (1, (3356753 / 374000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge10D5K1G5C4 : X7Evidence := .floor [(0, (1361001 / 149600)), (1, (3356753 / 374000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge10D5K1G5C5 : X7Evidence := .floor [(0, (1361001 / 149600)), (1, (3356753 / 374000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge10D5K1G5C6 : X7Evidence := .floor [(0, (1361001 / 149600)), (1, (3356753 / 374000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge10D5K1G5C7 : X7Evidence := .floor [(0, (1361001 / 149600)), (1, (3356753 / 374000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge10D5K1G5C8 : X7Evidence := .floor [(0, (1361001 / 149600)), (1, (3356753 / 374000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge10D5K1G5C9 : X7Evidence := .floor [(0, (1361001 / 149600)), (1, (3356753 / 374000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge10D5K1G5 : ℕ → X7Evidence
  | 0 => x7Wedge10D5K1G5C0
  | 1 => x7Wedge10D5K1G5C0
  | 2 => x7Wedge10D5K1G5C0
  | 3 => x7Wedge10D5K1G5C1
  | 4 => x7Wedge10D5K1G5C2
  | 5 => x7Wedge10D5K1G5C3
  | 6 => x7Wedge10D5K1G5C4
  | 7 => x7Wedge10D5K1G5C5
  | 8 => x7Wedge10D5K1G5C6
  | 9 => x7Wedge10D5K1G5C7
  | 10 => x7Wedge10D5K1G5C8
  | 11 => x7Wedge10D5K1G5C9
  | _ => .floor []

def x7Wedge10D5K1G1C0 : X7Evidence := .floor [(0, (1361001 / 149600)), (1, (3356753 / 374000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge10D5K1G1C1 : X7Evidence := .floor [(0, (1361001 / 149600)), (1, (3356753 / 374000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge10D5K1G1C2 : X7Evidence := .floor [(0, (1361001 / 149600)), (1, (3356753 / 374000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge10D5K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge10D5K1G1C0
  | 1 => x7Wedge10D5K1G1C0
  | 2 => x7Wedge10D5K1G1C0
  | 3 => x7Wedge10D5K1G1C0
  | 4 => x7Wedge10D5K1G1C0
  | 5 => x7Wedge10D5K1G1C0
  | 6 => x7Wedge10D5K1G1C1
  | 7 => x7Wedge10D5K1G1C1
  | 8 => x7Wedge10D5K1G1C1
  | 9 => x7Wedge10D5K1G1C1
  | 10 => x7Wedge10D5K1G1C1
  | 11 => x7Wedge10D5K1G1C2
  | _ => .floor []

def x7Wedge10Cases : X7Type → ℕ → X7Evidence
  | ⟨1, 1, 0⟩ => x7Wedge10D1K1G1
  | ⟨1, 2, 0⟩ => x7Wedge10D1K2G1
  | ⟨1, 3, 0⟩ => x7Wedge10D1K3G1
  | ⟨1, 4, 0⟩ => x7Wedge10D1K4G1
  | ⟨1, 5, 0⟩ => x7Wedge10D1K5G1
  | ⟨2, 1, 0⟩ => x7Wedge10D2K1G2
  | ⟨2, 1, 1⟩ => x7Wedge10D2K1G1
  | ⟨2, 2, 0⟩ => x7Wedge10D2K2G2
  | ⟨2, 2, 1⟩ => x7Wedge10D2K2G1
  | ⟨3, 1, 0⟩ => x7Wedge10D3K1G3
  | ⟨3, 1, 1⟩ => x7Wedge10D3K1G1
  | ⟨3, 1, 2⟩ => x7Wedge10D3K1G1
  | ⟨4, 1, 0⟩ => x7Wedge10D4K1G4
  | ⟨4, 1, 1⟩ => x7Wedge10D4K1G1
  | ⟨4, 1, 2⟩ => x7Wedge10D4K1G2
  | ⟨4, 1, 3⟩ => x7Wedge10D4K1G1
  | ⟨5, 1, 0⟩ => x7Wedge10D5K1G5
  | ⟨5, 1, 1⟩ => x7Wedge10D5K1G1
  | ⟨5, 1, 2⟩ => x7Wedge10D5K1G1
  | ⟨5, 1, 3⟩ => x7Wedge10D5K1G1
  | ⟨5, 1, 4⟩ => x7Wedge10D5K1G1
  | _ => fun _ => .floor []

theorem x7Wedge10Cases_ok : ∀ ty ∈ x7Types, ∀ q ≤ 11,
    (x7Wedge10Cases ty q).ok x7Wedge10Cell ty q = true := by
  intro ty hty q hq
  simp only [x7Types, List.mem_cons, List.not_mem_nil, or_false] at hty
  rcases hty with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> interval_cases q <;> decide +kernel

def x7Wedge10Strip : X7Strip x7Types := ⟨x7Wedge10Cell, x7Wedge10Cases, x7Wedge10Cases_ok⟩

end Erdos361.Certificates.Row24Signed
