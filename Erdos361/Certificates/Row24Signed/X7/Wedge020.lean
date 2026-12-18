module

public import Erdos361.Certificates.Row24Signed.X7Checker
import Mathlib.Tactic.IntervalCases

/-! # Donor cuts for the lower packing wedge -/

@[expose] public section

namespace Erdos361.Certificates.Row24Signed

def x7Wedge20Cell : Cell := ⟨(2983 / 6750), (221 / 500), (18 / 77), (-24 / 77), (-19299 / 100000), (1323 / 2000), 0⟩

def x7Wedge20D1K1G1C0 : X7Evidence := .floor [(0, 4860), (1, (374310 / 77)), (2, 2), (6, 1), (10, (1 / 2))]

def x7Wedge20D1K1G1C1 : X7Evidence := .floor [(0, 4212), (1, (324402 / 77)), (2, (3 / 2)), (6, 1), (11, (1 / 2))]

def x7Wedge20D1K1G1C2 : X7Evidence := .floor [(0, 3564), (1, (24954 / 7)), (2, 1), (6, 1), (12, (1 / 2))]

def x7Wedge20D1K1G1C3 : X7Evidence := .floor [(0, 2916), (1, (224586 / 77)), (2, (1 / 2)), (6, 1), (13, (1 / 2))]

def x7Wedge20D1K1G1C4 : X7Evidence := .floor [(0, 2268), (1, (24954 / 11)), (6, 1), (14, (1 / 2))]

def x7Wedge20D1K1G1C5 : X7Evidence := .floor [(0, (9126 / 7)), (1, (100428 / 77)), (4, (1 / 7)), (6, 1), (15, (3 / 7))]

def x7Wedge20D1K1G1C6 : X7Evidence := .floor [(1, (111050 / 281677)), (3, (230000 / 179249)), (4, (70535 / 179249)), (15, (1 / 7)), (16, (28750 / 179249))]

def x7Wedge20D1K1G1C7 : X7Evidence := .floor [(1, (910025 / 2320186)), (3, (135000 / 105463)), (4, (196389 / 421852)), (16, (1 / 8)), (17, (15000 / 105463))]

def x7Wedge20D1K1G1C8 : X7Evidence := .floor [(1, (5050 / 6677)), (3, (10000 / 5463)), (4, (2249 / 5463)), (17, (1 / 9)), (18, (1000 / 5463))]

def x7Wedge20D1K1G1C9 : X7Evidence := .floor [(0, (5 / 11)), (4, (5792 / 7425)), (17, (148 / 1485)), (18, (17 / 1650))]

def x7Wedge20D1K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge20D1K1G1C0
  | 1 => x7Wedge20D1K1G1C0
  | 2 => x7Wedge20D1K1G1C0
  | 3 => x7Wedge20D1K1G1C1
  | 4 => x7Wedge20D1K1G1C2
  | 5 => x7Wedge20D1K1G1C3
  | 6 => x7Wedge20D1K1G1C4
  | 7 => x7Wedge20D1K1G1C5
  | 8 => x7Wedge20D1K1G1C6
  | 9 => x7Wedge20D1K1G1C7
  | 10 => x7Wedge20D1K1G1C8
  | 11 => x7Wedge20D1K1G1C9
  | _ => .floor []

def x7Wedge20D1K2G1C0 : X7Evidence := .floor [(1, (250 / 651)), (2, 1), (4, (13 / 31)), (6, (49 / 93)), (10, (5 / 186))]

def x7Wedge20D1K2G1C1 : X7Evidence := .floor [(0, 837), (1, (193456 / 231)), (2, (5 / 6)), (6, (2 / 3)), (11, (1 / 6))]

def x7Wedge20D1K2G1C2 : X7Evidence := .floor [(0, 621), (1, (143548 / 231)), (2, (2 / 3)), (6, (2 / 3)), (12, (1 / 6))]

def x7Wedge20D1K2G1C3 : X7Evidence := .floor [(0, 405), (1, (93640 / 231)), (2, (1 / 2)), (6, (2 / 3)), (13, (1 / 6))]

def x7Wedge20D1K2G1C4 : X7Evidence := .floor [(0, 189), (1, (43732 / 231)), (2, (1 / 3)), (6, (2 / 3)), (14, (1 / 6))]

def x7Wedge20D1K2G1C5 : X7Evidence := .floor [(1, (500 / 4829)), (3, (10000 / 11853)), (4, (2066 / 19755)), (14, (9361 / 118530)), (15, (3131 / 59265))]

def x7Wedge20D1K2G1C6 : X7Evidence := .floor [(0, (575 / 3421)), (3, (40000 / 92367)), (4, (9211 / 30789)), (14, (6569 / 184734)), (15, (2899 / 92367))]

def x7Wedge20D1K2G1C7 : X7Evidence := .floor [(0, (575 / 3421)), (3, (40000 / 92367)), (4, (9211 / 30789)), (14, (6569 / 184734)), (15, (2899 / 92367))]

def x7Wedge20D1K2G1 : ℕ → X7Evidence
  | 0 => x7Wedge20D1K2G1C0
  | 1 => x7Wedge20D1K2G1C0
  | 2 => x7Wedge20D1K2G1C0
  | 3 => x7Wedge20D1K2G1C0
  | 4 => x7Wedge20D1K2G1C0
  | 5 => x7Wedge20D1K2G1C1
  | 6 => x7Wedge20D1K2G1C2
  | 7 => x7Wedge20D1K2G1C3
  | 8 => x7Wedge20D1K2G1C4
  | 9 => x7Wedge20D1K2G1C5
  | 10 => x7Wedge20D1K2G1C6
  | 11 => x7Wedge20D1K2G1C7
  | _ => .floor []

def x7Wedge20D1K3G1C0 : X7Evidence := .floor [(1, (500 / 17787)), (2, (85 / 231)), (4, (61 / 231)), (6, (85 / 231)), (10, (4 / 231))]

def x7Wedge20D1K3G1C1 : X7Evidence := .floor [(1, (500 / 12243)), (2, (19 / 53)), (4, (37 / 159)), (6, (61 / 159)), (11, (4 / 159))]

def x7Wedge20D1K3G1C2 : X7Evidence := .floor [(1, (500 / 6699)), (2, (1 / 3)), (4, (13 / 87)), (6, (37 / 87)), (12, (4 / 87))]

def x7Wedge20D1K3G1C3 : X7Evidence := .floor [(1, (200 / 1226863)), (3, (230000 / 334599)), (4, (31 / 334599)), (12, (41821 / 669198)), (13, (6965 / 334599))]

def x7Wedge20D1K3G1C4 : X7Evidence := .floor [(0, (188975 / 2203608)), (3, (4146250 / 7437177)), (4, (855323 / 7437177)), (12, (362479 / 7437177)), (13, (14485 / 2479059))]

def x7Wedge20D1K3G1C5 : X7Evidence := .floor [(0, (188975 / 2203608)), (3, (4146250 / 7437177)), (4, (855323 / 7437177)), (12, (362479 / 7437177)), (13, (14485 / 2479059))]

def x7Wedge20D1K3G1 : ℕ → X7Evidence
  | 0 => x7Wedge20D1K3G1C0
  | 1 => x7Wedge20D1K3G1C0
  | 2 => x7Wedge20D1K3G1C0
  | 3 => x7Wedge20D1K3G1C0
  | 4 => x7Wedge20D1K3G1C0
  | 5 => x7Wedge20D1K3G1C0
  | 6 => x7Wedge20D1K3G1C0
  | 7 => x7Wedge20D1K3G1C1
  | 8 => x7Wedge20D1K3G1C2
  | 9 => x7Wedge20D1K3G1C3
  | 10 => x7Wedge20D1K3G1C4
  | 11 => x7Wedge20D1K3G1C5
  | _ => .floor []

def x7Wedge20D1K4G1C0 : X7Evidence := .floor [(0, (3375 / 20206)), (2, (357 / 10103)), (4, (4159 / 20206)), (6, (5587 / 20206)), (10, (357 / 40412))]

def x7Wedge20D1K4G1C1 : X7Evidence := .floor [(0, (306855 / 2598992)), (3, (57375 / 162437)), (4, (16703 / 162437)), (6, (16703 / 162437)), (10, (19125 / 649748))]

def x7Wedge20D1K4G1C2 : X7Evidence := .floor [(0, (306855 / 2598992)), (3, (57375 / 162437)), (4, (16703 / 162437)), (6, (16703 / 162437)), (10, (19125 / 649748))]

def x7Wedge20D1K4G1C3 : X7Evidence := .floor [(0, (306855 / 2598992)), (3, (57375 / 162437)), (4, (16703 / 162437)), (6, (16703 / 162437)), (10, (19125 / 649748))]

def x7Wedge20D1K4G1 : ℕ → X7Evidence
  | 0 => x7Wedge20D1K4G1C0
  | 1 => x7Wedge20D1K4G1C0
  | 2 => x7Wedge20D1K4G1C0
  | 3 => x7Wedge20D1K4G1C0
  | 4 => x7Wedge20D1K4G1C0
  | 5 => x7Wedge20D1K4G1C0
  | 6 => x7Wedge20D1K4G1C0
  | 7 => x7Wedge20D1K4G1C0
  | 8 => x7Wedge20D1K4G1C0
  | 9 => x7Wedge20D1K4G1C1
  | 10 => x7Wedge20D1K4G1C2
  | 11 => x7Wedge20D1K4G1C3
  | _ => .floor []

def x7Wedge20D1K5G1C0 : X7Evidence := .floor [(0, (232389 / 10000)), (1, (158927 / 6875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge20D1K5G1C1 : X7Evidence := .floor [(0, (232389 / 10000)), (1, (158927 / 6875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge20D1K5G1 : ℕ → X7Evidence
  | 0 => x7Wedge20D1K5G1C0
  | 1 => x7Wedge20D1K5G1C0
  | 2 => x7Wedge20D1K5G1C0
  | 3 => x7Wedge20D1K5G1C0
  | 4 => x7Wedge20D1K5G1C0
  | 5 => x7Wedge20D1K5G1C0
  | 6 => x7Wedge20D1K5G1C0
  | 7 => x7Wedge20D1K5G1C0
  | 8 => x7Wedge20D1K5G1C0
  | 9 => x7Wedge20D1K5G1C0
  | 10 => x7Wedge20D1K5G1C0
  | 11 => x7Wedge20D1K5G1C1
  | _ => .floor []

def x7Wedge20D2K1G2C0 : X7Evidence := .floor [(0, (5049 / 2)), (1, (194402 / 77)), (2, (1 / 2)), (6, (1 / 2)), (10, (1 / 4))]

def x7Wedge20D2K1G2C1 : X7Evidence := .floor [(0, (4401 / 2)), (1, (169448 / 77)), (2, (1 / 4)), (6, (1 / 2)), (11, (1 / 4))]

def x7Wedge20D2K1G2C2 : X7Evidence := .floor [(0, (3753 / 2)), (1, (20642 / 11)), (6, (1 / 2)), (12, (1 / 4))]

def x7Wedge20D2K1G2C3 : X7Evidence := .floor [(0, (2403 / 2)), (1, (13217 / 11)), (4, (1 / 10)), (6, (1 / 2)), (13, (1 / 5))]

def x7Wedge20D2K1G2C4 : X7Evidence := .floor [(0, (1503 / 2)), (1, (8267 / 11)), (4, (1 / 6)), (6, (1 / 2)), (14, (1 / 6))]

def x7Wedge20D2K1G2C5 : X7Evidence := .floor [(0, (6021 / 14)), (1, (33119 / 77)), (4, (3 / 14)), (6, (1 / 2)), (15, (1 / 7))]

def x7Wedge20D2K1G2C6 : X7Evidence := .floor [(1, (184325 / 1126708)), (3, (167500 / 179249)), (4, (356389 / 1433992)), (15, (1 / 14)), (16, (155751 / 2867984))]

def x7Wedge20D2K1G2C7 : X7Evidence := .floor [(1, (925 / 4640372)), (3, (72500 / 105463)), (4, (281245 / 843704)), (16, (1 / 16)), (17, (4393 / 210926))]

def x7Wedge20D2K1G2C8 : X7Evidence := .floor [(0, (5447 / 44000)), (3, (1 / 2)), (4, (7042823 / 18562500)), (16, (175927 / 4125000)), (17, (163771 / 9281250))]

def x7Wedge20D2K1G2C9 : X7Evidence := .floor [(0, (5447 / 44000)), (3, (1 / 2)), (4, (7042823 / 18562500)), (16, (175927 / 4125000)), (17, (163771 / 9281250))]

def x7Wedge20D2K1G2 : ℕ → X7Evidence
  | 0 => x7Wedge20D2K1G2C0
  | 1 => x7Wedge20D2K1G2C0
  | 2 => x7Wedge20D2K1G2C0
  | 3 => x7Wedge20D2K1G2C1
  | 4 => x7Wedge20D2K1G2C2
  | 5 => x7Wedge20D2K1G2C3
  | 6 => x7Wedge20D2K1G2C4
  | 7 => x7Wedge20D2K1G2C5
  | 8 => x7Wedge20D2K1G2C6
  | 9 => x7Wedge20D2K1G2C7
  | 10 => x7Wedge20D2K1G2C8
  | 11 => x7Wedge20D2K1G2C9
  | _ => .floor []

def x7Wedge20D2K1G1C0 : X7Evidence := .floor [(0, (5049 / 2)), (1, (194402 / 77)), (2, (1 / 2)), (6, (1 / 2)), (10, (1 / 4))]

def x7Wedge20D2K1G1C1 : X7Evidence := .floor [(0, (3753 / 2)), (1, (20642 / 11)), (6, (1 / 2)), (11, (1 / 4))]

def x7Wedge20D2K1G1C2 : X7Evidence := .floor [(0, (1503 / 2)), (1, (8267 / 11)), (4, (1 / 6)), (6, (1 / 2)), (12, (1 / 6))]

def x7Wedge20D2K1G1C3 : X7Evidence := .floor [(0, 189), (1, (4159 / 22)), (4, (1 / 4)), (6, (1 / 2)), (13, (1 / 8))]

def x7Wedge20D2K1G1C4 : X7Evidence := .shell [(0, (1950723 / 8000)), (1, (121999 / 500)), (3, (7 / 4))] [[(1, (22553 / 88000)), (3, (1 / 4))], [(0, (8590995 / 3154832)), (3, (133875 / 197177)), (4, (3478613 / 788708)), (5, (1112489 / 788708)), (7, (2831051 / 394354))], [(1, (51353 / 17600)), (3, (5 / 4)), (5, 1), (6, 1)], [(1, (250 / 539)), (2, (1 / 14)), (4, (37 / 7)), (5, (30 / 7)), (7, (10 / 7))]]

def x7Wedge20D2K1G1C5 : X7Evidence := .floor [(0, (5447 / 44000)), (3, (1 / 2)), (4, (7042823 / 18562500)), (13, (382177 / 7425000)), (14, (163771 / 18562500))]

def x7Wedge20D2K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge20D2K1G1C0
  | 1 => x7Wedge20D2K1G1C0
  | 2 => x7Wedge20D2K1G1C0
  | 3 => x7Wedge20D2K1G1C1
  | 4 => x7Wedge20D2K1G1C1
  | 5 => x7Wedge20D2K1G1C2
  | 6 => x7Wedge20D2K1G1C2
  | 7 => x7Wedge20D2K1G1C3
  | 8 => x7Wedge20D2K1G1C3
  | 9 => x7Wedge20D2K1G1C4
  | 10 => x7Wedge20D2K1G1C4
  | 11 => x7Wedge20D2K1G1C5
  | _ => .floor []

def x7Wedge20D2K2G2C0 : X7Evidence := .floor [(0, (16875 / 82874)), (4, (20489 / 82874)), (6, (20795 / 82874)), (10, (153 / 165748))]

def x7Wedge20D2K2G2C1 : X7Evidence := .floor [(0, (55227285 / 272485664)), (3, (19125 / 17030354)), (4, (8400427 / 34060708)), (6, (8553427 / 34060708)), (11, (19125 / 17030354))]

def x7Wedge20D2K2G2C2 : X7Evidence := .floor [(0, (933795 / 4640768)), (3, (19125 / 6671104)), (4, (3278177 / 13342208)), (6, (3354677 / 13342208)), (12, (19125 / 13342208))]

def x7Wedge20D2K2G2C3 : X7Evidence := .floor [(0, (1804815 / 9086176)), (3, (3375 / 567886)), (4, (277193 / 1135772)), (6, (286193 / 1135772)), (13, (1125 / 567886))]

def x7Wedge20D2K2G2C4 : X7Evidence := .floor [(0, (4602285 / 23863664)), (3, (19125 / 1491479)), (4, (358526 / 1491479)), (6, (377651 / 1491479)), (14, (19125 / 5965916))]

def x7Wedge20D2K2G2C5 : X7Evidence := .floor [(0, (552285 / 3166064)), (3, (19125 / 197879)), (4, (46601 / 197879)), (6, (42776 / 197879)), (14, (3825 / 791516))]

def x7Wedge20D2K2G2C6 : X7Evidence := .floor [(0, (552285 / 3166064)), (3, (19125 / 197879)), (4, (46601 / 197879)), (6, (42776 / 197879)), (14, (3825 / 791516))]

def x7Wedge20D2K2G2C7 : X7Evidence := .floor [(0, (552285 / 3166064)), (3, (19125 / 197879)), (4, (46601 / 197879)), (6, (42776 / 197879)), (14, (3825 / 791516))]

def x7Wedge20D2K2G2 : ℕ → X7Evidence
  | 0 => x7Wedge20D2K2G2C0
  | 1 => x7Wedge20D2K2G2C0
  | 2 => x7Wedge20D2K2G2C0
  | 3 => x7Wedge20D2K2G2C0
  | 4 => x7Wedge20D2K2G2C0
  | 5 => x7Wedge20D2K2G2C1
  | 6 => x7Wedge20D2K2G2C2
  | 7 => x7Wedge20D2K2G2C3
  | 8 => x7Wedge20D2K2G2C4
  | 9 => x7Wedge20D2K2G2C5
  | 10 => x7Wedge20D2K2G2C6
  | 11 => x7Wedge20D2K2G2C7
  | _ => .floor []

def x7Wedge20D2K2G1C0 : X7Evidence := .floor [(0, (16875 / 82874)), (4, (20489 / 82874)), (6, (20795 / 82874)), (10, (153 / 165748))]

def x7Wedge20D2K2G1C1 : X7Evidence := .floor [(0, (933795 / 4640768)), (3, (19125 / 6671104)), (4, (3278177 / 13342208)), (6, (3354677 / 13342208)), (11, (19125 / 13342208))]

def x7Wedge20D2K2G1C2 : X7Evidence := .floor [(0, (4602285 / 23863664)), (3, (19125 / 1491479)), (4, (358526 / 1491479)), (6, (377651 / 1491479)), (12, (19125 / 5965916))]

def x7Wedge20D2K2G1C3 : X7Evidence := .floor [(0, (552285 / 3166064)), (3, (19125 / 197879)), (4, (46601 / 197879)), (6, (42776 / 197879)), (12, (3825 / 791516))]

def x7Wedge20D2K2G1C4 : X7Evidence := .floor [(0, (552285 / 3166064)), (3, (19125 / 197879)), (4, (46601 / 197879)), (6, (42776 / 197879)), (12, (3825 / 791516))]

def x7Wedge20D2K2G1 : ℕ → X7Evidence
  | 0 => x7Wedge20D2K2G1C0
  | 1 => x7Wedge20D2K2G1C0
  | 2 => x7Wedge20D2K2G1C0
  | 3 => x7Wedge20D2K2G1C0
  | 4 => x7Wedge20D2K2G1C0
  | 5 => x7Wedge20D2K2G1C1
  | 6 => x7Wedge20D2K2G1C1
  | 7 => x7Wedge20D2K2G1C2
  | 8 => x7Wedge20D2K2G1C2
  | 9 => x7Wedge20D2K2G1C3
  | 10 => x7Wedge20D2K2G1C3
  | 11 => x7Wedge20D2K2G1C4
  | _ => .floor []

def x7Wedge20D3K1G3C0 : X7Evidence := .floor [(0, 1746), (1, (57614 / 33)), (6, (1 / 3)), (10, (1 / 6))]

def x7Wedge20D3K1G3C1 : X7Evidence := .floor [(0, 996), (1, (32864 / 33)), (4, (1 / 9)), (6, (1 / 3)), (11, (1 / 9))]

def x7Wedge20D3K1G3C2 : X7Evidence := .floor [(0, 621), (1, (20489 / 33)), (4, (1 / 6)), (6, (1 / 3)), (12, (1 / 12))]

def x7Wedge20D3K1G3C3 : X7Evidence := .floor [(0, 396), (1, (13064 / 33)), (4, (1 / 5)), (6, (1 / 3)), (13, (1 / 15))]

def x7Wedge20D3K1G3C4 : X7Evidence := .floor [(0, 246), (1, (8114 / 33)), (4, (2 / 9)), (6, (1 / 3)), (14, (1 / 18))]

def x7Wedge20D3K1G3C5 : X7Evidence := .floor [(0, (972 / 7)), (1, (32048 / 231)), (4, (5 / 21)), (6, (1 / 3)), (15, (1 / 21))]

def x7Wedge20D3K1G3C6 : X7Evidence := .floor [(1, (24425 / 281677)), (3, (440000 / 537747)), (4, (71773 / 358498)), (15, (1 / 21)), (16, (40751 / 2150988))]

def x7Wedge20D3K1G3C7 : X7Evidence := .floor [(0, (149 / 11000)), (3, (2 / 3)), (4, (1140941 / 4640625)), (15, (76861 / 4640625)), (16, (126106 / 4640625))]

def x7Wedge20D3K1G3C8 : X7Evidence := .floor [(0, (149 / 11000)), (3, (2 / 3)), (4, (1140941 / 4640625)), (15, (76861 / 4640625)), (16, (126106 / 4640625))]

def x7Wedge20D3K1G3C9 : X7Evidence := .floor [(0, (149 / 11000)), (3, (2 / 3)), (4, (1140941 / 4640625)), (15, (76861 / 4640625)), (16, (126106 / 4640625))]

def x7Wedge20D3K1G3 : ℕ → X7Evidence
  | 0 => x7Wedge20D3K1G3C0
  | 1 => x7Wedge20D3K1G3C0
  | 2 => x7Wedge20D3K1G3C0
  | 3 => x7Wedge20D3K1G3C1
  | 4 => x7Wedge20D3K1G3C2
  | 5 => x7Wedge20D3K1G3C3
  | 6 => x7Wedge20D3K1G3C4
  | 7 => x7Wedge20D3K1G3C5
  | 8 => x7Wedge20D3K1G3C6
  | 9 => x7Wedge20D3K1G3C7
  | 10 => x7Wedge20D3K1G3C8
  | 11 => x7Wedge20D3K1G3C9
  | _ => .floor []

def x7Wedge20D3K1G1C0 : X7Evidence := .floor [(0, 996), (1, (32864 / 33)), (4, (1 / 9)), (6, (1 / 3)), (10, (1 / 9))]

def x7Wedge20D3K1G1C1 : X7Evidence := .floor [(0, 246), (1, (8114 / 33)), (4, (2 / 9)), (6, (1 / 3)), (11, (1 / 18))]

def x7Wedge20D3K1G1C2 : X7Evidence := .floor [(0, (45455 / 436854)), (3, (17000 / 655281)), (4, (1494989 / 5897529)), (6, (1 / 3)), (12, (235427 / 5897529))]

def x7Wedge20D3K1G1C3 : X7Evidence := .floor [(0, (1045465 / 4868248)), (3, (97750 / 1825593)), (4, (5005925 / 16430337)), (6, (124368 / 608531)), (12, (235427 / 16430337))]

def x7Wedge20D3K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge20D3K1G1C0
  | 1 => x7Wedge20D3K1G1C0
  | 2 => x7Wedge20D3K1G1C0
  | 3 => x7Wedge20D3K1G1C0
  | 4 => x7Wedge20D3K1G1C1
  | 5 => x7Wedge20D3K1G1C1
  | 6 => x7Wedge20D3K1G1C1
  | 7 => x7Wedge20D3K1G1C2
  | 8 => x7Wedge20D3K1G1C2
  | 9 => x7Wedge20D3K1G1C2
  | 10 => x7Wedge20D3K1G1C3
  | 11 => x7Wedge20D3K1G1C3
  | _ => .floor []

def x7Wedge20D4K1G4C0 : X7Evidence := .floor [(0, (35205 / 172832)), (3, (125 / 97218)), (4, (48359 / 194436)), (6, (1 / 4)), (10, (125 / 194436))]

def x7Wedge20D4K1G4C1 : X7Evidence := .floor [(0, (3136365 / 15443296)), (3, (2125 / 965206)), (4, (1439309 / 5791236)), (6, (1 / 4)), (11, (2125 / 2895618))]

def x7Wedge20D4K1G4C2 : X7Evidence := .floor [(0, (670455 / 3314432)), (3, (2125 / 621456)), (4, (308603 / 1242912)), (6, (1 / 4)), (12, (2125 / 2485824))]

def x7Wedge20D4K1G4C3 : X7Evidence := .floor [(0, (49495 / 246048)), (3, (2125 / 415206)), (4, (205903 / 830412)), (6, (1 / 4)), (13, (425 / 415206))]

def x7Wedge20D4K1G4C4 : X7Evidence := .floor [(0, (886365 / 4443296)), (3, (2125 / 277706)), (4, (412309 / 1666236)), (6, (1 / 4)), (14, (2125 / 1666236))]

def x7Wedge20D4K1G4C5 : X7Evidence := .floor [(0, (119835 / 609184)), (3, (14875 / 1256442)), (4, (619721 / 2512884)), (6, (1 / 4)), (15, (2125 / 1256442))]

def x7Wedge20D4K1G4C6 : X7Evidence := .floor [(1, (108775 / 2253416)), (3, (136250 / 179249)), (4, (504887 / 2867984)), (15, (1 / 28)), (16, (7253 / 5735968))]

def x7Wedge20D4K1G4C7 : X7Evidence := .floor [(1, (3659 / 88000)), (3, (3 / 4)), (4, (358179 / 2000000)), (15, (16821 / 500000)), (16, (7253 / 4000000))]

def x7Wedge20D4K1G4C8 : X7Evidence := .floor [(1, (3659 / 88000)), (3, (3 / 4)), (4, (358179 / 2000000)), (15, (16821 / 500000)), (16, (7253 / 4000000))]

def x7Wedge20D4K1G4C9 : X7Evidence := .floor [(1, (3659 / 88000)), (3, (3 / 4)), (4, (358179 / 2000000)), (15, (16821 / 500000)), (16, (7253 / 4000000))]

def x7Wedge20D4K1G4 : ℕ → X7Evidence
  | 0 => x7Wedge20D4K1G4C0
  | 1 => x7Wedge20D4K1G4C0
  | 2 => x7Wedge20D4K1G4C0
  | 3 => x7Wedge20D4K1G4C1
  | 4 => x7Wedge20D4K1G4C2
  | 5 => x7Wedge20D4K1G4C3
  | 6 => x7Wedge20D4K1G4C4
  | 7 => x7Wedge20D4K1G4C5
  | 8 => x7Wedge20D4K1G4C6
  | 9 => x7Wedge20D4K1G4C7
  | 10 => x7Wedge20D4K1G4C8
  | 11 => x7Wedge20D4K1G4C9
  | _ => .floor []

def x7Wedge20D4K1G1C0 : X7Evidence := .floor [(0, (670455 / 3314432)), (3, (2125 / 621456)), (4, (308603 / 1242912)), (6, (1 / 4)), (10, (2125 / 2485824))]

def x7Wedge20D4K1G1C1 : X7Evidence := .floor [(0, (35985 / 188144)), (3, (2125 / 105831)), (4, (51853 / 211662)), (6, (1 / 4)), (11, (2125 / 846648))]

def x7Wedge20D4K1G1C2 : X7Evidence := .floor [(0, (10665 / 60016)), (3, (3375 / 41261)), (4, (10034 / 41261)), (6, (36761 / 165044)), (11, (1125 / 330088))]

def x7Wedge20D4K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge20D4K1G1C0
  | 1 => x7Wedge20D4K1G1C0
  | 2 => x7Wedge20D4K1G1C0
  | 3 => x7Wedge20D4K1G1C0
  | 4 => x7Wedge20D4K1G1C0
  | 5 => x7Wedge20D4K1G1C1
  | 6 => x7Wedge20D4K1G1C1
  | 7 => x7Wedge20D4K1G1C1
  | 8 => x7Wedge20D4K1G1C1
  | 9 => x7Wedge20D4K1G1C2
  | 10 => x7Wedge20D4K1G1C2
  | 11 => x7Wedge20D4K1G1C2
  | _ => .floor []

def x7Wedge20D4K1G2C0 : X7Evidence := .floor [(0, (35205 / 172832)), (3, (125 / 97218)), (4, (48359 / 194436)), (6, (1 / 4)), (10, (125 / 194436))]

def x7Wedge20D4K1G2C1 : X7Evidence := .floor [(0, (670455 / 3314432)), (3, (2125 / 621456)), (4, (308603 / 1242912)), (6, (1 / 4)), (11, (2125 / 2485824))]

def x7Wedge20D4K1G2C2 : X7Evidence := .floor [(0, (886365 / 4443296)), (3, (2125 / 277706)), (4, (412309 / 1666236)), (6, (1 / 4)), (12, (2125 / 1666236))]

def x7Wedge20D4K1G2C3 : X7Evidence := .floor [(0, (35985 / 188144)), (3, (2125 / 105831)), (4, (51853 / 211662)), (6, (1 / 4)), (13, (2125 / 846648))]

def x7Wedge20D4K1G2C4 : X7Evidence := .floor [(0, (10665 / 60016)), (3, (3375 / 41261)), (4, (10034 / 41261)), (6, (36761 / 165044)), (13, (1125 / 330088))]

def x7Wedge20D4K1G2C5 : X7Evidence := .floor [(0, (10665 / 60016)), (3, (3375 / 41261)), (4, (10034 / 41261)), (6, (36761 / 165044)), (13, (1125 / 330088))]

def x7Wedge20D4K1G2 : ℕ → X7Evidence
  | 0 => x7Wedge20D4K1G2C0
  | 1 => x7Wedge20D4K1G2C0
  | 2 => x7Wedge20D4K1G2C0
  | 3 => x7Wedge20D4K1G2C1
  | 4 => x7Wedge20D4K1G2C1
  | 5 => x7Wedge20D4K1G2C2
  | 6 => x7Wedge20D4K1G2C2
  | 7 => x7Wedge20D4K1G2C3
  | 8 => x7Wedge20D4K1G2C3
  | 9 => x7Wedge20D4K1G2C4
  | 10 => x7Wedge20D4K1G2C4
  | 11 => x7Wedge20D4K1G2C5
  | _ => .floor []

def x7Wedge20D5K1G5C0 : X7Evidence := .floor [(0, (232389 / 10000)), (1, (158927 / 6875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge20D5K1G5C1 : X7Evidence := .floor [(0, (232389 / 10000)), (1, (158927 / 6875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge20D5K1G5C2 : X7Evidence := .floor [(0, (232389 / 10000)), (1, (158927 / 6875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge20D5K1G5C3 : X7Evidence := .floor [(0, (232389 / 10000)), (1, (158927 / 6875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge20D5K1G5C4 : X7Evidence := .floor [(0, (232389 / 10000)), (1, (158927 / 6875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge20D5K1G5C5 : X7Evidence := .floor [(0, (232389 / 10000)), (1, (158927 / 6875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge20D5K1G5C6 : X7Evidence := .floor [(0, (232389 / 10000)), (1, (158927 / 6875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge20D5K1G5C7 : X7Evidence := .floor [(0, (232389 / 10000)), (1, (158927 / 6875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge20D5K1G5C8 : X7Evidence := .floor [(0, (232389 / 10000)), (1, (158927 / 6875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge20D5K1G5C9 : X7Evidence := .floor [(0, (232389 / 10000)), (1, (158927 / 6875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge20D5K1G5 : ℕ → X7Evidence
  | 0 => x7Wedge20D5K1G5C0
  | 1 => x7Wedge20D5K1G5C0
  | 2 => x7Wedge20D5K1G5C0
  | 3 => x7Wedge20D5K1G5C1
  | 4 => x7Wedge20D5K1G5C2
  | 5 => x7Wedge20D5K1G5C3
  | 6 => x7Wedge20D5K1G5C4
  | 7 => x7Wedge20D5K1G5C5
  | 8 => x7Wedge20D5K1G5C6
  | 9 => x7Wedge20D5K1G5C7
  | 10 => x7Wedge20D5K1G5C8
  | 11 => x7Wedge20D5K1G5C9
  | _ => .floor []

def x7Wedge20D5K1G1C0 : X7Evidence := .floor [(0, (232389 / 10000)), (1, (158927 / 6875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge20D5K1G1C1 : X7Evidence := .floor [(0, (232389 / 10000)), (1, (158927 / 6875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge20D5K1G1C2 : X7Evidence := .floor [(0, (232389 / 10000)), (1, (158927 / 6875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge20D5K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge20D5K1G1C0
  | 1 => x7Wedge20D5K1G1C0
  | 2 => x7Wedge20D5K1G1C0
  | 3 => x7Wedge20D5K1G1C0
  | 4 => x7Wedge20D5K1G1C0
  | 5 => x7Wedge20D5K1G1C0
  | 6 => x7Wedge20D5K1G1C1
  | 7 => x7Wedge20D5K1G1C1
  | 8 => x7Wedge20D5K1G1C1
  | 9 => x7Wedge20D5K1G1C1
  | 10 => x7Wedge20D5K1G1C1
  | 11 => x7Wedge20D5K1G1C2
  | _ => .floor []

def x7Wedge20Cases : X7Type → ℕ → X7Evidence
  | ⟨1, 1, 0⟩ => x7Wedge20D1K1G1
  | ⟨1, 2, 0⟩ => x7Wedge20D1K2G1
  | ⟨1, 3, 0⟩ => x7Wedge20D1K3G1
  | ⟨1, 4, 0⟩ => x7Wedge20D1K4G1
  | ⟨1, 5, 0⟩ => x7Wedge20D1K5G1
  | ⟨2, 1, 0⟩ => x7Wedge20D2K1G2
  | ⟨2, 1, 1⟩ => x7Wedge20D2K1G1
  | ⟨2, 2, 0⟩ => x7Wedge20D2K2G2
  | ⟨2, 2, 1⟩ => x7Wedge20D2K2G1
  | ⟨3, 1, 0⟩ => x7Wedge20D3K1G3
  | ⟨3, 1, 1⟩ => x7Wedge20D3K1G1
  | ⟨3, 1, 2⟩ => x7Wedge20D3K1G1
  | ⟨4, 1, 0⟩ => x7Wedge20D4K1G4
  | ⟨4, 1, 1⟩ => x7Wedge20D4K1G1
  | ⟨4, 1, 2⟩ => x7Wedge20D4K1G2
  | ⟨4, 1, 3⟩ => x7Wedge20D4K1G1
  | ⟨5, 1, 0⟩ => x7Wedge20D5K1G5
  | ⟨5, 1, 1⟩ => x7Wedge20D5K1G1
  | ⟨5, 1, 2⟩ => x7Wedge20D5K1G1
  | ⟨5, 1, 3⟩ => x7Wedge20D5K1G1
  | ⟨5, 1, 4⟩ => x7Wedge20D5K1G1
  | _ => fun _ => .floor []

theorem x7Wedge20Cases_ok : ∀ ty ∈ x7Types, ∀ q ≤ 11,
    (x7Wedge20Cases ty q).ok x7Wedge20Cell ty q = true := by
  intro ty hty q hq
  simp only [x7Types, List.mem_cons, List.not_mem_nil, or_false] at hty
  rcases hty with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> interval_cases q <;> decide +kernel

def x7Wedge20Strip : X7Strip x7Types := ⟨x7Wedge20Cell, x7Wedge20Cases, x7Wedge20Cases_ok⟩

end Erdos361.Certificates.Row24Signed
