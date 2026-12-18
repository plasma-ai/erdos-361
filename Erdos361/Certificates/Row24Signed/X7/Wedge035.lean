module

public import Erdos361.Certificates.Row24Signed.X7Checker
import Mathlib.Tactic.IntervalCases

/-! # Donor cuts for the lower packing wedge -/

@[expose] public section

namespace Erdos361.Certificates.Row24Signed

def x7Wedge35Cell : Cell := ⟨(44983 / 101250), (4 / 9), (-1 / 8), (1 / 2), (4 / 85), (81 / 680), 0⟩

def x7Wedge35D1K1G1C0 : X7Evidence := .floor [(0, (73125 / 34)), (1, (804205 / 374)), (2, 2), (6, 1), (10, (1 / 2))]

def x7Wedge35D1K1G1C1 : X7Evidence := .floor [(0, (253125 / 136)), (1, (2784069 / 1496)), (2, (3 / 2)), (6, 1), (11, (1 / 2))]

def x7Wedge35D1K1G1C2 : X7Evidence := .floor [(0, (106875 / 68)), (1, (1175659 / 748)), (2, 1), (6, 1), (12, (1 / 2))]

def x7Wedge35D1K1G1C3 : X7Evidence := .floor [(0, (174375 / 136)), (1, (1918567 / 1496)), (2, (1 / 2)), (6, 1), (13, (1 / 2))]

def x7Wedge35D1K1G1C4 : X7Evidence := .floor [(0, (16875 / 17)), (1, (185727 / 187)), (6, 1), (14, (1 / 2))]

def x7Wedge35D1K1G1C5 : X7Evidence := .floor [(0, (67500 / 119)), (1, (743214 / 1309)), (4, (1 / 7)), (6, 1), (15, (3 / 7))]

def x7Wedge35D1K1G1C6 : X7Evidence := .floor [(0, (496250 / 1637559)), (3, (9923800 / 7802487)), (4, (3092255 / 7802487)), (15, (1 / 7)), (16, (1240475 / 7802487))]

def x7Wedge35D1K1G1C7 : X7Evidence := .floor [(0, (1143125 / 3746732)), (3, (622150 / 495891)), (4, (8411857 / 17852076)), (16, (1 / 8)), (17, (622150 / 4463019))]

def x7Wedge35D1K1G1C8 : X7Evidence := .floor [(3, (3400 / 891)), (4, (13 / 891)), (17, (1 / 9)), (18, (340 / 891))]

def x7Wedge35D1K1G1C9 : X7Evidence := .floor [(0, (5 / 11)), (4, (86642 / 111375)), (17, (2458 / 22275)), (18, (17 / 24750))]

def x7Wedge35D1K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge35D1K1G1C0
  | 1 => x7Wedge35D1K1G1C0
  | 2 => x7Wedge35D1K1G1C0
  | 3 => x7Wedge35D1K1G1C1
  | 4 => x7Wedge35D1K1G1C2
  | 5 => x7Wedge35D1K1G1C3
  | 6 => x7Wedge35D1K1G1C4
  | 7 => x7Wedge35D1K1G1C5
  | 8 => x7Wedge35D1K1G1C6
  | 9 => x7Wedge35D1K1G1C7
  | 10 => x7Wedge35D1K1G1C8
  | 11 => x7Wedge35D1K1G1C9
  | _ => .floor []

def x7Wedge35D1K2G1C0 : X7Evidence := .floor [(0, (1063125 / 2475748)), (2, 1), (4, (1051229 / 2475748)), (6, (1300089 / 2475748)), (10, (62215 / 2475748))]

def x7Wedge35D1K2G1C1 : X7Evidence := .floor [(0, (50625 / 136)), (1, (556569 / 1496)), (2, (5 / 6)), (6, (2 / 3)), (11, (1 / 6))]

def x7Wedge35D1K2G1C2 : X7Evidence := .floor [(0, (9375 / 34)), (1, (309239 / 1122)), (2, (2 / 3)), (6, (2 / 3)), (12, (1 / 6))]

def x7Wedge35D1K2G1C3 : X7Evidence := .floor [(0, (24375 / 136)), (1, (804205 / 4488)), (2, (1 / 2)), (6, (2 / 3)), (13, (1 / 6))]

def x7Wedge35D1K2G1C4 : X7Evidence := .floor [(0, (5625 / 68)), (1, (61909 / 748)), (2, (1 / 3)), (6, (2 / 3)), (14, (1 / 6))]

def x7Wedge35D1K2G1C5 : X7Evidence := .floor [(0, (338375 / 937057)), (3, (318400 / 405891)), (4, (970522 / 7441335)), (14, (3478037 / 44648010)), (15, (1011127 / 22324005))]

def x7Wedge35D1K2G1C6 : X7Evidence := .floor [(0, (3391875 / 8415187)), (3, (17328400 / 40095891)), (4, (3963103 / 13365297)), (14, (3416837 / 80191782)), (15, (1011127 / 40095891))]

def x7Wedge35D1K2G1C7 : X7Evidence := .floor [(0, (3391875 / 8415187)), (3, (17328400 / 40095891)), (4, (3963103 / 13365297)), (14, (3416837 / 80191782)), (15, (1011127 / 40095891))]

def x7Wedge35D1K2G1 : ℕ → X7Evidence
  | 0 => x7Wedge35D1K2G1C0
  | 1 => x7Wedge35D1K2G1C0
  | 2 => x7Wedge35D1K2G1C0
  | 3 => x7Wedge35D1K2G1C0
  | 4 => x7Wedge35D1K2G1C0
  | 5 => x7Wedge35D1K2G1C1
  | 6 => x7Wedge35D1K2G1C2
  | 7 => x7Wedge35D1K2G1C3
  | 8 => x7Wedge35D1K2G1C4
  | 9 => x7Wedge35D1K2G1C5
  | 10 => x7Wedge35D1K2G1C6
  | 11 => x7Wedge35D1K2G1C7
  | _ => .floor []

def x7Wedge35D1K3G1C0 : X7Evidence := .floor [(0, (16875 / 61909)), (2, (247840 / 680999)), (4, (185319 / 680999)), (6, (247840 / 680999)), (10, (62521 / 4085994))]

def x7Wedge35D1K3G1C1 : X7Evidence := .floor [(0, (78750 / 309749)), (2, (991768 / 2787741)), (4, (679163 / 2787741)), (6, (1054289 / 2787741)), (11, (62521 / 2787741))]

def x7Wedge35D1K3G1C2 : X7Evidence := .floor [(0, (50625 / 248248)), (2, (1 / 3)), (4, (61603 / 372372)), (6, (310769 / 744744)), (12, (62521 / 1489488))]

def x7Wedge35D1K3G1C3 : X7Evidence := .floor [(0, (51875 / 134079)), (3, (362800 / 638847)), (4, (64343 / 638847)), (12, (71813 / 1277694)), (13, (415 / 212949))]

def x7Wedge35D1K3G1C4 : X7Evidence := .floor [(0, (1452500 / 3740187)), (3, (9903400 / 17820891)), (4, (1985909 / 17820891)), (12, (979882 / 17820891)), (13, (2905 / 5940297))]

def x7Wedge35D1K3G1C5 : X7Evidence := .floor [(0, (1452500 / 3740187)), (3, (9903400 / 17820891)), (4, (1985909 / 17820891)), (12, (979882 / 17820891)), (13, (2905 / 5940297))]

def x7Wedge35D1K3G1 : ℕ → X7Evidence
  | 0 => x7Wedge35D1K3G1C0
  | 1 => x7Wedge35D1K3G1C0
  | 2 => x7Wedge35D1K3G1C0
  | 3 => x7Wedge35D1K3G1C0
  | 4 => x7Wedge35D1K3G1C0
  | 5 => x7Wedge35D1K3G1C0
  | 6 => x7Wedge35D1K3G1C0
  | 7 => x7Wedge35D1K3G1C1
  | 8 => x7Wedge35D1K3G1C2
  | 9 => x7Wedge35D1K3G1C3
  | 10 => x7Wedge35D1K3G1C4
  | 11 => x7Wedge35D1K3G1C5
  | _ => .floor []

def x7Wedge35D1K4G1C0 : X7Evidence := .floor [(0, (50625 / 248248)), (2, (153 / 62062)), (4, (61297 / 248248)), (6, (62521 / 248248)), (10, (153 / 248248))]

def x7Wedge35D1K4G1C1 : X7Evidence := .floor [(0, (50625 / 240823)), (3, (4590 / 240823)), (4, (233173 / 963292)), (6, (233173 / 963292)), (10, (765 / 481646))]

def x7Wedge35D1K4G1C2 : X7Evidence := .floor [(0, (50625 / 240823)), (3, (4590 / 240823)), (4, (233173 / 963292)), (6, (233173 / 963292)), (10, (765 / 481646))]

def x7Wedge35D1K4G1C3 : X7Evidence := .floor [(0, (50625 / 240823)), (3, (4590 / 240823)), (4, (233173 / 963292)), (6, (233173 / 963292)), (10, (765 / 481646))]

def x7Wedge35D1K4G1 : ℕ → X7Evidence
  | 0 => x7Wedge35D1K4G1C0
  | 1 => x7Wedge35D1K4G1C0
  | 2 => x7Wedge35D1K4G1C0
  | 3 => x7Wedge35D1K4G1C0
  | 4 => x7Wedge35D1K4G1C0
  | 5 => x7Wedge35D1K4G1C0
  | 6 => x7Wedge35D1K4G1C0
  | 7 => x7Wedge35D1K4G1C0
  | 8 => x7Wedge35D1K4G1C0
  | 9 => x7Wedge35D1K4G1C1
  | 10 => x7Wedge35D1K4G1C2
  | 11 => x7Wedge35D1K4G1C3
  | _ => .floor []

def x7Wedge35D1K5G1C0 : X7Evidence := .floor [(0, (225 / 17)), (1, (486371 / 37400)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge35D1K5G1C1 : X7Evidence := .floor [(0, (225 / 17)), (1, (486371 / 37400)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge35D1K5G1 : ℕ → X7Evidence
  | 0 => x7Wedge35D1K5G1C0
  | 1 => x7Wedge35D1K5G1C0
  | 2 => x7Wedge35D1K5G1C0
  | 3 => x7Wedge35D1K5G1C0
  | 4 => x7Wedge35D1K5G1C0
  | 5 => x7Wedge35D1K5G1C0
  | 6 => x7Wedge35D1K5G1C0
  | 7 => x7Wedge35D1K5G1C0
  | 8 => x7Wedge35D1K5G1C0
  | 9 => x7Wedge35D1K5G1C0
  | 10 => x7Wedge35D1K5G1C0
  | 11 => x7Wedge35D1K5G1C1
  | _ => .floor []

def x7Wedge35D2K1G2C0 : X7Evidence := .floor [(0, (151875 / 136)), (1, (1670319 / 1496)), (2, (1 / 2)), (6, (1 / 2)), (10, (1 / 4))]

def x7Wedge35D2K1G2C1 : X7Evidence := .floor [(0, (264375 / 272)), (1, (2907887 / 2992)), (2, (1 / 4)), (6, (1 / 2)), (11, (1 / 4))]

def x7Wedge35D2K1G2C2 : X7Evidence := .floor [(0, (28125 / 34)), (1, (154696 / 187)), (6, (1 / 2)), (12, (1 / 4))]

def x7Wedge35D2K1G2C3 : X7Evidence := .floor [(0, (9000 / 17)), (1, (198017 / 374)), (4, (1 / 10)), (6, (1 / 2)), (13, (1 / 5))]

def x7Wedge35D2K1G2C4 : X7Evidence := .floor [(0, (5625 / 17)), (1, (123767 / 374)), (4, (1 / 6)), (6, (1 / 2)), (14, (1 / 6))]

def x7Wedge35D2K1G2C5 : X7Evidence := .floor [(0, (22500 / 119)), (1, (495119 / 2618)), (4, (3 / 14)), (6, (1 / 2)), (15, (1 / 7))]

def x7Wedge35D2K1G2C6 : X7Evidence := .floor [(0, (4526875 / 13100472)), (3, (7139425 / 7802487)), (4, (15816457 / 62419896)), (15, (1 / 14)), (16, (6476363 / 124839792))]

def x7Wedge35D2K1G2C7 : X7Evidence := .floor [(0, (2843125 / 7493464)), (3, (312775 / 495891)), (4, (12351785 / 35704152)), (16, (1 / 16)), (17, (129659 / 8926038))]

def x7Wedge35D2K1G2C8 : X7Evidence := .floor [(0, (5909 / 14960)), (3, (1 / 2)), (4, (16835909 / 44550000)), (16, (489091 / 9900000)), (17, (129659 / 11137500))]

def x7Wedge35D2K1G2C9 : X7Evidence := .floor [(0, (5909 / 14960)), (3, (1 / 2)), (4, (16835909 / 44550000)), (16, (489091 / 9900000)), (17, (129659 / 11137500))]

def x7Wedge35D2K1G2 : ℕ → X7Evidence
  | 0 => x7Wedge35D2K1G2C0
  | 1 => x7Wedge35D2K1G2C0
  | 2 => x7Wedge35D2K1G2C0
  | 3 => x7Wedge35D2K1G2C1
  | 4 => x7Wedge35D2K1G2C2
  | 5 => x7Wedge35D2K1G2C3
  | 6 => x7Wedge35D2K1G2C4
  | 7 => x7Wedge35D2K1G2C5
  | 8 => x7Wedge35D2K1G2C6
  | 9 => x7Wedge35D2K1G2C7
  | 10 => x7Wedge35D2K1G2C8
  | 11 => x7Wedge35D2K1G2C9
  | _ => .floor []

def x7Wedge35D2K1G1C0 : X7Evidence := .floor [(0, (151875 / 136)), (1, (1670319 / 1496)), (2, (1 / 2)), (6, (1 / 2)), (10, (1 / 4))]

def x7Wedge35D2K1G1C1 : X7Evidence := .floor [(0, (28125 / 34)), (1, (154696 / 187)), (6, (1 / 2)), (11, (1 / 4))]

def x7Wedge35D2K1G1C2 : X7Evidence := .floor [(0, (5625 / 17)), (1, (123767 / 374)), (4, (1 / 6)), (6, (1 / 2)), (12, (1 / 6))]

def x7Wedge35D2K1G1C3 : X7Evidence := .floor [(0, (5625 / 68)), (1, (61909 / 748)), (4, (1 / 4)), (6, (1 / 2)), (13, (1 / 8))]

def x7Wedge35D2K1G1C4 : X7Evidence := .shell [(0, (7875 / 68)), (1, (312847 / 2720)), (3, (7 / 4))] [[(1, (3611 / 29920)), (3, (1 / 4))], [(0, (1417500 / 492491)), (3, (21420 / 492491)), (4, (9314489 / 1969964)), (5, (3404597 / 1969964)), (7, (6445223 / 984982))], [(1, (13403 / 5984)), (3, (5 / 4)), (5, 1), (6, 1)], [(1, (9 / 22)), (4, (21 / 4)), (5, (17 / 4)), (7, (3 / 2))]]

def x7Wedge35D2K1G1C5 : X7Evidence := .floor [(0, (5909 / 14960)), (3, (1 / 2)), (4, (16835909 / 44550000)), (13, (984091 / 17820000)), (14, (129659 / 22275000))]

def x7Wedge35D2K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge35D2K1G1C0
  | 1 => x7Wedge35D2K1G1C0
  | 2 => x7Wedge35D2K1G1C0
  | 3 => x7Wedge35D2K1G1C1
  | 4 => x7Wedge35D2K1G1C1
  | 5 => x7Wedge35D2K1G1C2
  | 6 => x7Wedge35D2K1G1C2
  | 7 => x7Wedge35D2K1G1C3
  | 8 => x7Wedge35D2K1G1C3
  | 9 => x7Wedge35D2K1G1C4
  | 10 => x7Wedge35D2K1G1C4
  | 11 => x7Wedge35D2K1G1C5
  | _ => .floor []

def x7Wedge35D2K2G2C0 : X7Evidence := .floor [(0, (253125 / 1237874)), (4, (309239 / 1237874)), (6, (309545 / 1237874)), (10, (153 / 2475748))]

def x7Wedge35D2K2G2C1 : X7Evidence := .floor [(0, (4151250 / 20303371)), (3, (1530 / 20303371)), (4, (20285011 / 81213484)), (6, (20309491 / 81213484)), (11, (1530 / 20303371))]

def x7Wedge35D2K2G2C2 : X7Evidence := .floor [(0, (1620000 / 7924631)), (3, (1530 / 7924631)), (4, (7915451 / 31698524)), (6, (7927691 / 31698524)), (12, (765 / 7924631))]

def x7Wedge35D2K2G2C3 : X7Evidence := .floor [(0, (2328750 / 11395153)), (3, (4590 / 11395153)), (4, (11376793 / 45580612)), (6, (11401273 / 45580612)), (13, (1530 / 11395153))]

def x7Wedge35D2K2G2C4 : X7Evidence := .floor [(0, (354375 / 1735261)), (3, (1530 / 1735261)), (4, (1730671 / 6941044)), (6, (1736791 / 6941044)), (14, (765 / 3470522))]

def x7Wedge35D2K2G2C5 : X7Evidence := .floor [(0, (50625 / 245773)), (3, (1530 / 245773)), (4, (244855 / 983092)), (6, (243631 / 983092)), (14, (153 / 491546))]

def x7Wedge35D2K2G2C6 : X7Evidence := .floor [(0, (50625 / 245773)), (3, (1530 / 245773)), (4, (244855 / 983092)), (6, (243631 / 983092)), (14, (153 / 491546))]

def x7Wedge35D2K2G2C7 : X7Evidence := .floor [(0, (50625 / 245773)), (3, (1530 / 245773)), (4, (244855 / 983092)), (6, (243631 / 983092)), (14, (153 / 491546))]

def x7Wedge35D2K2G2 : ℕ → X7Evidence
  | 0 => x7Wedge35D2K2G2C0
  | 1 => x7Wedge35D2K2G2C0
  | 2 => x7Wedge35D2K2G2C0
  | 3 => x7Wedge35D2K2G2C0
  | 4 => x7Wedge35D2K2G2C0
  | 5 => x7Wedge35D2K2G2C1
  | 6 => x7Wedge35D2K2G2C2
  | 7 => x7Wedge35D2K2G2C3
  | 8 => x7Wedge35D2K2G2C4
  | 9 => x7Wedge35D2K2G2C5
  | 10 => x7Wedge35D2K2G2C6
  | 11 => x7Wedge35D2K2G2C7
  | _ => .floor []

def x7Wedge35D2K2G1C0 : X7Evidence := .floor [(0, (253125 / 1237874)), (4, (309239 / 1237874)), (6, (309545 / 1237874)), (10, (153 / 2475748))]

def x7Wedge35D2K2G1C1 : X7Evidence := .floor [(0, (1620000 / 7924631)), (3, (1530 / 7924631)), (4, (7915451 / 31698524)), (6, (7927691 / 31698524)), (11, (765 / 7924631))]

def x7Wedge35D2K2G1C2 : X7Evidence := .floor [(0, (354375 / 1735261)), (3, (1530 / 1735261)), (4, (1730671 / 6941044)), (6, (1736791 / 6941044)), (12, (765 / 3470522))]

def x7Wedge35D2K2G1C3 : X7Evidence := .floor [(0, (50625 / 245773)), (3, (1530 / 245773)), (4, (244855 / 983092)), (6, (243631 / 983092)), (12, (153 / 491546))]

def x7Wedge35D2K2G1C4 : X7Evidence := .floor [(0, (50625 / 245773)), (3, (1530 / 245773)), (4, (244855 / 983092)), (6, (243631 / 983092)), (12, (153 / 491546))]

def x7Wedge35D2K2G1 : ℕ → X7Evidence
  | 0 => x7Wedge35D2K2G1C0
  | 1 => x7Wedge35D2K2G1C0
  | 2 => x7Wedge35D2K2G1C0
  | 3 => x7Wedge35D2K2G1C0
  | 4 => x7Wedge35D2K2G1C0
  | 5 => x7Wedge35D2K2G1C1
  | 6 => x7Wedge35D2K2G1C1
  | 7 => x7Wedge35D2K2G1C2
  | 8 => x7Wedge35D2K2G1C2
  | 9 => x7Wedge35D2K2G1C3
  | 10 => x7Wedge35D2K2G1C3
  | 11 => x7Wedge35D2K2G1C4
  | _ => .floor []

def x7Wedge35D3K1G3C0 : X7Evidence := .floor [(0, (13125 / 17)), (1, (433057 / 561)), (6, (1 / 3)), (10, (1 / 6))]

def x7Wedge35D3K1G3C1 : X7Evidence := .floor [(0, (7500 / 17)), (1, (247432 / 561)), (4, (1 / 9)), (6, (1 / 3)), (11, (1 / 9))]

def x7Wedge35D3K1G3C2 : X7Evidence := .floor [(0, (9375 / 34)), (1, (309239 / 1122)), (4, (1 / 6)), (6, (1 / 3)), (12, (1 / 12))]

def x7Wedge35D3K1G3C3 : X7Evidence := .floor [(0, (3000 / 17)), (1, (98932 / 561)), (4, (1 / 5)), (6, (1 / 3)), (13, (1 / 15))]

def x7Wedge35D3K1G3C4 : X7Evidence := .floor [(0, (1875 / 17)), (1, (61807 / 561)), (4, (2 / 9)), (6, (1 / 3)), (14, (1 / 18))]

def x7Wedge35D3K1G3C5 : X7Evidence := .floor [(0, (7500 / 119)), (1, (247024 / 3927)), (4, (5 / 21)), (6, (1 / 3)), (15, (1 / 21))]

def x7Wedge35D3K1G3C6 : X7Evidence := .floor [(0, (1178125 / 3275118)), (3, (6211300 / 7802487)), (4, (3210649 / 15604974)), (15, (1 / 21)), (16, (504821 / 31209948))]

def x7Wedge35D3K1G3C7 : X7Evidence := .floor [(0, (1403 / 3740)), (3, (2 / 3)), (4, (2723903 / 11137500)), (15, (60472 / 2784375)), (16, (504821 / 22275000))]

def x7Wedge35D3K1G3C8 : X7Evidence := .floor [(0, (1403 / 3740)), (3, (2 / 3)), (4, (2723903 / 11137500)), (15, (60472 / 2784375)), (16, (504821 / 22275000))]

def x7Wedge35D3K1G3C9 : X7Evidence := .floor [(0, (1403 / 3740)), (3, (2 / 3)), (4, (2723903 / 11137500)), (15, (60472 / 2784375)), (16, (504821 / 22275000))]

def x7Wedge35D3K1G3 : ℕ → X7Evidence
  | 0 => x7Wedge35D3K1G3C0
  | 1 => x7Wedge35D3K1G3C0
  | 2 => x7Wedge35D3K1G3C0
  | 3 => x7Wedge35D3K1G3C1
  | 4 => x7Wedge35D3K1G3C2
  | 5 => x7Wedge35D3K1G3C3
  | 6 => x7Wedge35D3K1G3C4
  | 7 => x7Wedge35D3K1G3C5
  | 8 => x7Wedge35D3K1G3C6
  | 9 => x7Wedge35D3K1G3C7
  | 10 => x7Wedge35D3K1G3C8
  | 11 => x7Wedge35D3K1G3C9
  | _ => .floor []

def x7Wedge35D3K1G1C0 : X7Evidence := .floor [(0, (7500 / 17)), (1, (247432 / 561)), (4, (1 / 9)), (6, (1 / 3)), (10, (1 / 9))]

def x7Wedge35D3K1G1C1 : X7Evidence := .floor [(0, (1875 / 17)), (1, (61807 / 561)), (4, (2 / 9)), (6, (1 / 3)), (11, (1 / 18))]

def x7Wedge35D3K1G1C2 : X7Evidence := .floor [(0, (20000 / 165297)), (3, (2720 / 1487673)), (4, (3465797 / 13389057)), (6, (1 / 3)), (12, (498611 / 13389057))]

def x7Wedge35D3K1G1C3 : X7Evidence := .floor [(0, (345000 / 1480193)), (3, (15640 / 4440579)), (4, (12324515 / 39965211)), (6, (327194 / 1480193)), (12, (498611 / 39965211))]

def x7Wedge35D3K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge35D3K1G1C0
  | 1 => x7Wedge35D3K1G1C0
  | 2 => x7Wedge35D3K1G1C0
  | 3 => x7Wedge35D3K1G1C0
  | 4 => x7Wedge35D3K1G1C1
  | 5 => x7Wedge35D3K1G1C1
  | 6 => x7Wedge35D3K1G1C1
  | 7 => x7Wedge35D3K1G1C2
  | 8 => x7Wedge35D3K1G1C2
  | 9 => x7Wedge35D3K1G1C2
  | 10 => x7Wedge35D3K1G1C3
  | 11 => x7Wedge35D3K1G1C3
  | _ => .floor []

def x7Wedge35D4K1G4C0 : X7Evidence := .floor [(0, (15000 / 73337)), (3, (170 / 1980099)), (4, (1979419 / 7920396)), (6, (1 / 4)), (10, (85 / 1980099))]

def x7Wedge35D4K1G4C1 : X7Evidence := .floor [(0, (78750 / 385033)), (3, (10 / 67947)), (4, (203761 / 815364)), (6, (1 / 4)), (11, (10 / 203841))]

def x7Wedge35D4K1G4C2 : X7Evidence := .floor [(0, (16875 / 82511)), (3, (170 / 742599)), (4, (742259 / 2970396)), (6, (1 / 4)), (12, (85 / 1485198))]

def x7Wedge35D4K1G4C3 : X7Evidence := .floor [(0, (3750 / 18337)), (3, (170 / 495099)), (4, (494827 / 1980396)), (6, (1 / 4)), (13, (34 / 495099))]

def x7Wedge35D4K1G4C4 : X7Evidence := .floor [(0, (22500 / 110033)), (3, (170 / 330099)), (4, (989617 / 3961188)), (6, (1 / 4)), (14, (85 / 990297))]

def x7Wedge35D4K1G4C5 : X7Evidence := .floor [(0, (33750 / 165077)), (3, (1190 / 1485693)), (4, (1484333 / 5942772)), (6, (1 / 4)), (15, (170 / 1485693))]

def x7Wedge35D4K1G4C6 : X7Evidence := .floor [(0, (101250 / 461351)), (3, (32130 / 461351)), (4, (449111 / 1845404)), (6, (418511 / 1845404)), (15, (1530 / 461351))]

def x7Wedge35D4K1G4C7 : X7Evidence := .floor [(0, (101250 / 461351)), (3, (32130 / 461351)), (4, (449111 / 1845404)), (6, (418511 / 1845404)), (15, (1530 / 461351))]

def x7Wedge35D4K1G4C8 : X7Evidence := .floor [(0, (101250 / 461351)), (3, (32130 / 461351)), (4, (449111 / 1845404)), (6, (418511 / 1845404)), (15, (1530 / 461351))]

def x7Wedge35D4K1G4C9 : X7Evidence := .floor [(0, (101250 / 461351)), (3, (32130 / 461351)), (4, (449111 / 1845404)), (6, (418511 / 1845404)), (15, (1530 / 461351))]

def x7Wedge35D4K1G4 : ℕ → X7Evidence
  | 0 => x7Wedge35D4K1G4C0
  | 1 => x7Wedge35D4K1G4C0
  | 2 => x7Wedge35D4K1G4C0
  | 3 => x7Wedge35D4K1G4C1
  | 4 => x7Wedge35D4K1G4C2
  | 5 => x7Wedge35D4K1G4C3
  | 6 => x7Wedge35D4K1G4C4
  | 7 => x7Wedge35D4K1G4C5
  | 8 => x7Wedge35D4K1G4C6
  | 9 => x7Wedge35D4K1G4C7
  | 10 => x7Wedge35D4K1G4C8
  | 11 => x7Wedge35D4K1G4C9
  | _ => .floor []

def x7Wedge35D4K1G1C0 : X7Evidence := .floor [(0, (16875 / 82511)), (3, (170 / 742599)), (4, (742259 / 2970396)), (6, (1 / 4)), (10, (85 / 1485198))]

def x7Wedge35D4K1G1C1 : X7Evidence := .floor [(0, (625 / 3058)), (3, (170 / 123849)), (4, (123679 / 495396)), (6, (1 / 4)), (11, (85 / 495396))]

def x7Wedge35D4K1G1C2 : X7Evidence := .floor [(0, (354375 / 1722886)), (3, (4590 / 861443)), (4, (859913 / 3445772)), (6, (855323 / 3445772)), (11, (765 / 3445772))]

def x7Wedge35D4K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge35D4K1G1C0
  | 1 => x7Wedge35D4K1G1C0
  | 2 => x7Wedge35D4K1G1C0
  | 3 => x7Wedge35D4K1G1C0
  | 4 => x7Wedge35D4K1G1C0
  | 5 => x7Wedge35D4K1G1C1
  | 6 => x7Wedge35D4K1G1C1
  | 7 => x7Wedge35D4K1G1C1
  | 8 => x7Wedge35D4K1G1C1
  | 9 => x7Wedge35D4K1G1C2
  | 10 => x7Wedge35D4K1G1C2
  | 11 => x7Wedge35D4K1G1C2
  | _ => .floor []

def x7Wedge35D4K1G2C0 : X7Evidence := .floor [(0, (15000 / 73337)), (3, (170 / 1980099)), (4, (1979419 / 7920396)), (6, (1 / 4)), (10, (85 / 1980099))]

def x7Wedge35D4K1G2C1 : X7Evidence := .floor [(0, (16875 / 82511)), (3, (170 / 742599)), (4, (742259 / 2970396)), (6, (1 / 4)), (11, (85 / 1485198))]

def x7Wedge35D4K1G2C2 : X7Evidence := .floor [(0, (22500 / 110033)), (3, (170 / 330099)), (4, (989617 / 3961188)), (6, (1 / 4)), (12, (85 / 990297))]

def x7Wedge35D4K1G2C3 : X7Evidence := .floor [(0, (625 / 3058)), (3, (170 / 123849)), (4, (123679 / 495396)), (6, (1 / 4)), (13, (85 / 495396))]

def x7Wedge35D4K1G2C4 : X7Evidence := .floor [(0, (354375 / 1722886)), (3, (4590 / 861443)), (4, (859913 / 3445772)), (6, (855323 / 3445772)), (13, (765 / 3445772))]

def x7Wedge35D4K1G2C5 : X7Evidence := .floor [(0, (354375 / 1722886)), (3, (4590 / 861443)), (4, (859913 / 3445772)), (6, (855323 / 3445772)), (13, (765 / 3445772))]

def x7Wedge35D4K1G2 : ℕ → X7Evidence
  | 0 => x7Wedge35D4K1G2C0
  | 1 => x7Wedge35D4K1G2C0
  | 2 => x7Wedge35D4K1G2C0
  | 3 => x7Wedge35D4K1G2C1
  | 4 => x7Wedge35D4K1G2C1
  | 5 => x7Wedge35D4K1G2C2
  | 6 => x7Wedge35D4K1G2C2
  | 7 => x7Wedge35D4K1G2C3
  | 8 => x7Wedge35D4K1G2C3
  | 9 => x7Wedge35D4K1G2C4
  | 10 => x7Wedge35D4K1G2C4
  | 11 => x7Wedge35D4K1G2C5
  | _ => .floor []

def x7Wedge35D5K1G5C0 : X7Evidence := .floor [(0, (225 / 17)), (1, (486371 / 37400)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge35D5K1G5C1 : X7Evidence := .floor [(0, (225 / 17)), (1, (486371 / 37400)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge35D5K1G5C2 : X7Evidence := .floor [(0, (225 / 17)), (1, (486371 / 37400)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge35D5K1G5C3 : X7Evidence := .floor [(0, (225 / 17)), (1, (486371 / 37400)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge35D5K1G5C4 : X7Evidence := .floor [(0, (225 / 17)), (1, (486371 / 37400)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge35D5K1G5C5 : X7Evidence := .floor [(0, (225 / 17)), (1, (486371 / 37400)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge35D5K1G5C6 : X7Evidence := .floor [(0, (225 / 17)), (1, (486371 / 37400)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge35D5K1G5C7 : X7Evidence := .floor [(0, (225 / 17)), (1, (486371 / 37400)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge35D5K1G5C8 : X7Evidence := .floor [(0, (225 / 17)), (1, (486371 / 37400)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge35D5K1G5C9 : X7Evidence := .floor [(0, (225 / 17)), (1, (486371 / 37400)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge35D5K1G5 : ℕ → X7Evidence
  | 0 => x7Wedge35D5K1G5C0
  | 1 => x7Wedge35D5K1G5C0
  | 2 => x7Wedge35D5K1G5C0
  | 3 => x7Wedge35D5K1G5C1
  | 4 => x7Wedge35D5K1G5C2
  | 5 => x7Wedge35D5K1G5C3
  | 6 => x7Wedge35D5K1G5C4
  | 7 => x7Wedge35D5K1G5C5
  | 8 => x7Wedge35D5K1G5C6
  | 9 => x7Wedge35D5K1G5C7
  | 10 => x7Wedge35D5K1G5C8
  | 11 => x7Wedge35D5K1G5C9
  | _ => .floor []

def x7Wedge35D5K1G1C0 : X7Evidence := .floor [(0, (225 / 17)), (1, (486371 / 37400)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge35D5K1G1C1 : X7Evidence := .floor [(0, (225 / 17)), (1, (486371 / 37400)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge35D5K1G1C2 : X7Evidence := .floor [(0, (225 / 17)), (1, (486371 / 37400)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge35D5K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge35D5K1G1C0
  | 1 => x7Wedge35D5K1G1C0
  | 2 => x7Wedge35D5K1G1C0
  | 3 => x7Wedge35D5K1G1C0
  | 4 => x7Wedge35D5K1G1C0
  | 5 => x7Wedge35D5K1G1C0
  | 6 => x7Wedge35D5K1G1C1
  | 7 => x7Wedge35D5K1G1C1
  | 8 => x7Wedge35D5K1G1C1
  | 9 => x7Wedge35D5K1G1C1
  | 10 => x7Wedge35D5K1G1C1
  | 11 => x7Wedge35D5K1G1C2
  | _ => .floor []

def x7Wedge35Cases : X7Type → ℕ → X7Evidence
  | ⟨1, 1, 0⟩ => x7Wedge35D1K1G1
  | ⟨1, 2, 0⟩ => x7Wedge35D1K2G1
  | ⟨1, 3, 0⟩ => x7Wedge35D1K3G1
  | ⟨1, 4, 0⟩ => x7Wedge35D1K4G1
  | ⟨1, 5, 0⟩ => x7Wedge35D1K5G1
  | ⟨2, 1, 0⟩ => x7Wedge35D2K1G2
  | ⟨2, 1, 1⟩ => x7Wedge35D2K1G1
  | ⟨2, 2, 0⟩ => x7Wedge35D2K2G2
  | ⟨2, 2, 1⟩ => x7Wedge35D2K2G1
  | ⟨3, 1, 0⟩ => x7Wedge35D3K1G3
  | ⟨3, 1, 1⟩ => x7Wedge35D3K1G1
  | ⟨3, 1, 2⟩ => x7Wedge35D3K1G1
  | ⟨4, 1, 0⟩ => x7Wedge35D4K1G4
  | ⟨4, 1, 1⟩ => x7Wedge35D4K1G1
  | ⟨4, 1, 2⟩ => x7Wedge35D4K1G2
  | ⟨4, 1, 3⟩ => x7Wedge35D4K1G1
  | ⟨5, 1, 0⟩ => x7Wedge35D5K1G5
  | ⟨5, 1, 1⟩ => x7Wedge35D5K1G1
  | ⟨5, 1, 2⟩ => x7Wedge35D5K1G1
  | ⟨5, 1, 3⟩ => x7Wedge35D5K1G1
  | ⟨5, 1, 4⟩ => x7Wedge35D5K1G1
  | _ => fun _ => .floor []

theorem x7Wedge35Cases_ok : ∀ ty ∈ x7Types, ∀ q ≤ 11,
    (x7Wedge35Cases ty q).ok x7Wedge35Cell ty q = true := by
  intro ty hty q hq
  simp only [x7Types, List.mem_cons, List.not_mem_nil, or_false] at hty
  rcases hty with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> interval_cases q <;> decide +kernel

def x7Wedge35Strip : X7Strip x7Types := ⟨x7Wedge35Cell, x7Wedge35Cases, x7Wedge35Cases_ok⟩

end Erdos361.Certificates.Row24Signed
