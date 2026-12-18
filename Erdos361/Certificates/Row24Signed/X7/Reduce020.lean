module

public import Erdos361.Certificates.Row24Signed.X7Checker
import Mathlib.Tactic.IntervalCases

/-! # Donor cuts for the lower packing reduction -/

@[expose] public section

namespace Erdos361.Certificates.Row24Signed

def x7Reduce20Cell : Cell := ⟨(1297 / 2940), (331 / 750), (18 / 77), (-24 / 77), (-1774257 / 3250000), (38367 / 26000), 0⟩

def x7Reduce20D1K2G1C0 : X7Evidence := .floor [(1, (1125 / 2933)), (2, 1), (4, (1234 / 2933)), (6, (1544 / 2933)), (10, (155 / 5866))]

def x7Reduce20D1K2G1C1 : X7Evidence := .floor [(0, (151144 / 429)), (1, (1059425 / 3003)), (2, (5 / 6)), (6, (2 / 3)), (11, (1 / 6))]

def x7Reduce20D1K2G1C2 : X7Evidence := .floor [(0, (112252 / 429)), (1, (787025 / 3003)), (2, (2 / 3)), (6, (2 / 3)), (12, (1 / 6))]

def x7Reduce20D1K2G1C3 : X7Evidence := .floor [(0, (73360 / 429)), (1, (514625 / 3003)), (2, (1 / 2)), (6, (2 / 3)), (13, (1 / 6))]

def x7Reduce20D1K2G1C4 : X7Evidence := .floor [(0, (34468 / 429)), (1, (242225 / 3003)), (2, (1 / 3)), (6, (2 / 3)), (14, (1 / 6))]

def x7Reduce20D1K2G1C5 : X7Evidence := .floor [(1, (25 / 61)), (2, (49 / 610)), (5, (158 / 915)), (6, (256 / 305)), (15, (463 / 1830))]

def x7Reduce20D1K2G1C6 : X7Evidence := .floor [(0, (173995374 / 2368324673)), (3, (36975000 / 182178821)), (4, (125008259 / 364357642)), (6, (29723989 / 364357642)), (15, (9528427 / 182178821))]

def x7Reduce20D1K2G1C7 : X7Evidence := .floor [(0, (173995374 / 2368324673)), (3, (36975000 / 182178821)), (4, (125008259 / 364357642)), (6, (29723989 / 364357642)), (15, (9528427 / 182178821))]

def x7Reduce20D1K2G1 : ℕ → X7Evidence
  | 0 => x7Reduce20D1K2G1C0
  | 1 => x7Reduce20D1K2G1C0
  | 2 => x7Reduce20D1K2G1C0
  | 3 => x7Reduce20D1K2G1C0
  | 4 => x7Reduce20D1K2G1C0
  | 5 => x7Reduce20D1K2G1C1
  | 6 => x7Reduce20D1K2G1C2
  | 7 => x7Reduce20D1K2G1C3
  | 8 => x7Reduce20D1K2G1C4
  | 9 => x7Reduce20D1K2G1C5
  | 10 => x7Reduce20D1K2G1C6
  | 11 => x7Reduce20D1K2G1C7
  | _ => .floor []

def x7Reduce20D1K5G1C0 : X7Evidence := .floor [(0, (294539 / 143000)), (1, (3003427 / 1430000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce20D1K5G1C1 : X7Evidence := .floor [(0, (294539 / 143000)), (1, (3003427 / 1430000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce20D1K5G1 : ℕ → X7Evidence
  | 0 => x7Reduce20D1K5G1C0
  | 1 => x7Reduce20D1K5G1C0
  | 2 => x7Reduce20D1K5G1C0
  | 3 => x7Reduce20D1K5G1C0
  | 4 => x7Reduce20D1K5G1C0
  | 5 => x7Reduce20D1K5G1C0
  | 6 => x7Reduce20D1K5G1C0
  | 7 => x7Reduce20D1K5G1C0
  | 8 => x7Reduce20D1K5G1C0
  | 9 => x7Reduce20D1K5G1C0
  | 10 => x7Reduce20D1K5G1C0
  | 11 => x7Reduce20D1K5G1C1
  | _ => .floor []

def x7Reduce20D2K1G2C0 : X7Evidence := .floor [(0, (151298 / 143)), (1, (2118575 / 2002)), (2, (1 / 2)), (6, (1 / 2)), (10, (1 / 4))]

def x7Reduce20D2K1G2C1 : X7Evidence := .floor [(0, (131852 / 143)), (1, (1846175 / 2002)), (2, (1 / 4)), (6, (1 / 2)), (11, (1 / 4))]

def x7Reduce20D2K1G2C2 : X7Evidence := .floor [(0, (112406 / 143)), (1, (224825 / 286)), (6, (1 / 2)), (12, (1 / 4))]

def x7Reduce20D2K1G2C3 : X7Evidence := .floor [(0, (5537 / 11)), (1, (11075 / 22)), (4, (1 / 10)), (6, (1 / 2)), (13, (1 / 5))]

def x7Reduce20D2K1G2C4 : X7Evidence := .floor [(0, (45031 / 143)), (1, (90075 / 286)), (4, (1 / 6)), (6, (1 / 2)), (14, (1 / 6))]

def x7Reduce20D2K1G2C5 : X7Evidence := .floor [(0, (25781 / 143)), (1, (51575 / 286)), (4, (3 / 14)), (6, (1 / 2)), (15, (1 / 7))]

def x7Reduce20D2K1G2C6 : X7Evidence := .floor [(0, (22687 / 286)), (1, (11350 / 143)), (4, (1 / 4)), (6, (1 / 2)), (16, (1 / 8))]

def x7Reduce20D2K1G2C7 : X7Evidence := .floor [(1, (9993917 / 5952232)), (3, (82750 / 57233)), (4, (226385 / 1373592)), (16, (1 / 16)), (17, (36089 / 343398))]

def x7Reduce20D2K1G2C8 : X7Evidence := .floor [(1, (162037 / 572000)), (3, (1 / 2)), (4, (1273589 / 3300000)), (16, (29233 / 2200000)), (17, (36089 / 825000))]

def x7Reduce20D2K1G2C9 : X7Evidence := .floor [(1, (162037 / 572000)), (3, (1 / 2)), (4, (1273589 / 3300000)), (16, (29233 / 2200000)), (17, (36089 / 825000))]

def x7Reduce20D2K1G2 : ℕ → X7Evidence
  | 0 => x7Reduce20D2K1G2C0
  | 1 => x7Reduce20D2K1G2C0
  | 2 => x7Reduce20D2K1G2C0
  | 3 => x7Reduce20D2K1G2C1
  | 4 => x7Reduce20D2K1G2C2
  | 5 => x7Reduce20D2K1G2C3
  | 6 => x7Reduce20D2K1G2C4
  | 7 => x7Reduce20D2K1G2C5
  | 8 => x7Reduce20D2K1G2C6
  | 9 => x7Reduce20D2K1G2C7
  | 10 => x7Reduce20D2K1G2C8
  | 11 => x7Reduce20D2K1G2C9
  | _ => .floor []

def x7Reduce20D2K1G1C0 : X7Evidence := .floor [(0, (151298 / 143)), (1, (2118575 / 2002)), (2, (1 / 2)), (6, (1 / 2)), (10, (1 / 4))]

def x7Reduce20D2K1G1C1 : X7Evidence := .floor [(0, (112406 / 143)), (1, (224825 / 286)), (6, (1 / 2)), (11, (1 / 4))]

def x7Reduce20D2K1G1C2 : X7Evidence := .floor [(0, (45031 / 143)), (1, (90075 / 286)), (4, (1 / 6)), (6, (1 / 2)), (12, (1 / 6))]

def x7Reduce20D2K1G1C3 : X7Evidence := .floor [(0, (22687 / 286)), (1, (11350 / 143)), (4, (1 / 4)), (6, (1 / 2)), (13, (1 / 8))]

def x7Reduce20D2K1G1C4 : X7Evidence := .shell [(0, (411943 / 10400)), (1, (4283999 / 104000)), (3, (7 / 4))] [[(1, (526037 / 1144000)), (3, (1 / 4))], [(0, (71645154 / 95594551)), (3, (15225000 / 7353427)), (4, (109265113 / 29413708)), (5, (21023989 / 29413708)), (7, (126044551 / 14706854))], [(1, (900437 / 228800)), (3, (5 / 4)), (5, 1), (6, 1)], [(1, (375 / 779)), (2, (147 / 1558)), (4, (8253 / 1558)), (5, (6695 / 1558)), (7, (1095 / 779))]]

def x7Reduce20D2K1G1C5 : X7Evidence := .floor [(1, (162037 / 572000)), (3, (1 / 2)), (4, (1273589 / 3300000)), (13, (46411 / 1320000)), (14, (36089 / 1650000))]

def x7Reduce20D2K1G1 : ℕ → X7Evidence
  | 0 => x7Reduce20D2K1G1C0
  | 1 => x7Reduce20D2K1G1C0
  | 2 => x7Reduce20D2K1G1C0
  | 3 => x7Reduce20D2K1G1C1
  | 4 => x7Reduce20D2K1G1C1
  | 5 => x7Reduce20D2K1G1C2
  | 6 => x7Reduce20D2K1G1C2
  | 7 => x7Reduce20D2K1G1C3
  | 8 => x7Reduce20D2K1G1C3
  | 9 => x7Reduce20D2K1G1C4
  | 10 => x7Reduce20D2K1G1C4
  | 11 => x7Reduce20D2K1G1C5
  | _ => .floor []

def x7Reduce20D2K2G2C0 : X7Evidence := .floor [(0, (3675 / 18073)), (4, (4453 / 18073)), (6, (4540 / 18073)), (10, (87 / 72292))]

def x7Reduce20D2K2G2C1 : X7Evidence := .floor [(0, (174192501 / 867163141)), (3, (1087500 / 733753427)), (4, (720703427 / 2935013708)), (6, (738103427 / 2935013708)), (11, (1087500 / 733753427))]

def x7Reduce20D2K2G2C2 : X7Evidence := .floor [(0, (721742511 / 3665069551)), (3, (1087500 / 281928427)), (4, (275403427 / 1127713708)), (6, (284103427 / 1127713708)), (12, (543750 / 281928427))]

def x7Reduce20D2K2G2C3 : X7Evidence := .floor [(0, (970852533 / 5121483653)), (3, (3262500 / 393960281)), (4, (380910281 / 1575841124)), (6, (398310281 / 1575841124)), (13, (1087500 / 393960281))]

def x7Reduce20D2K2G2C4 : X7Evidence := .floor [(0, (124555011 / 728207051)), (3, (1087500 / 56015927)), (4, (52753427 / 224063708)), (6, (57103427 / 224063708)), (14, (271875 / 56015927))]

def x7Reduce20D2K2G2C5 : X7Evidence := .floor [(0, (5117511 / 140834551)), (3, (1087500 / 10833427)), (4, (8223427 / 43333708)), (6, (11703427 / 43333708)), (15, (217500 / 10833427))]

def x7Reduce20D2K2G2C6 : X7Evidence := .floor [(0, (117702753 / 2368324673)), (3, (25012500 / 182178821)), (4, (169128821 / 728715284)), (6, (147378821 / 728715284)), (15, (1087500 / 182178821))]

def x7Reduce20D2K2G2C7 : X7Evidence := .floor [(0, (117702753 / 2368324673)), (3, (25012500 / 182178821)), (4, (169128821 / 728715284)), (6, (147378821 / 728715284)), (15, (1087500 / 182178821))]

def x7Reduce20D2K2G2 : ℕ → X7Evidence
  | 0 => x7Reduce20D2K2G2C0
  | 1 => x7Reduce20D2K2G2C0
  | 2 => x7Reduce20D2K2G2C0
  | 3 => x7Reduce20D2K2G2C0
  | 4 => x7Reduce20D2K2G2C0
  | 5 => x7Reduce20D2K2G2C1
  | 6 => x7Reduce20D2K2G2C2
  | 7 => x7Reduce20D2K2G2C3
  | 8 => x7Reduce20D2K2G2C4
  | 9 => x7Reduce20D2K2G2C5
  | 10 => x7Reduce20D2K2G2C6
  | 11 => x7Reduce20D2K2G2C7
  | _ => .floor []

def x7Reduce20D2K2G1C0 : X7Evidence := .floor [(0, (3675 / 18073)), (4, (4453 / 18073)), (6, (4540 / 18073)), (10, (87 / 72292))]

def x7Reduce20D2K2G1C1 : X7Evidence := .floor [(0, (721742511 / 3665069551)), (3, (1087500 / 281928427)), (4, (275403427 / 1127713708)), (6, (284103427 / 1127713708)), (11, (543750 / 281928427))]

def x7Reduce20D2K2G1C2 : X7Evidence := .floor [(0, (124555011 / 728207051)), (3, (1087500 / 56015927)), (4, (52753427 / 224063708)), (6, (57103427 / 224063708)), (12, (271875 / 56015927))]

def x7Reduce20D2K2G1C3 : X7Evidence := .shell [(0, (411943 / 10400)), (1, (4283999 / 104000)), (3, (7 / 4))] [[(1, (526037 / 1144000)), (3, (1 / 4))], [(0, (71645154 / 95594551)), (3, (15225000 / 7353427)), (4, (138678821 / 29413708)), (5, (109265113 / 29413708)), (7, (126044551 / 14706854))], [(1, (2625 / 2822)), (2, (1029 / 5644)), (5, (2021 / 2822)), (6, (9267 / 2822)), (7, (10869 / 1411))], [(1, (375 / 779)), (2, (147 / 1558)), (4, (3579 / 1558)), (5, (8253 / 1558)), (7, (1095 / 779))]]

def x7Reduce20D2K2G1C4 : X7Evidence := .floor [(0, (7830837 / 64306517)), (3, (4712500 / 64306517)), (4, (62131517 / 257226068)), (6, (57781517 / 257226068)), (13, (181250 / 64306517))]

def x7Reduce20D2K2G1 : ℕ → X7Evidence
  | 0 => x7Reduce20D2K2G1C0
  | 1 => x7Reduce20D2K2G1C0
  | 2 => x7Reduce20D2K2G1C0
  | 3 => x7Reduce20D2K2G1C0
  | 4 => x7Reduce20D2K2G1C0
  | 5 => x7Reduce20D2K2G1C1
  | 6 => x7Reduce20D2K2G1C1
  | 7 => x7Reduce20D2K2G1C2
  | 8 => x7Reduce20D2K2G1C2
  | 9 => x7Reduce20D2K2G1C3
  | 10 => x7Reduce20D2K2G1C3
  | 11 => x7Reduce20D2K2G1C4
  | _ => .floor []

def x7Reduce20D3K1G3C0 : X7Evidence := .floor [(0, (313502 / 429)), (1, (313450 / 429)), (6, (1 / 3)), (10, (1 / 6))]

def x7Reduce20D3K1G3C1 : X7Evidence := .floor [(0, (59584 / 143)), (1, (178700 / 429)), (4, (1 / 9)), (6, (1 / 3)), (11, (1 / 9))]

def x7Reduce20D3K1G3C2 : X7Evidence := .floor [(0, (111377 / 429)), (1, (111325 / 429)), (4, (1 / 6)), (6, (1 / 3)), (12, (1 / 12))]

def x7Reduce20D3K1G3C3 : X7Evidence := .floor [(0, (70952 / 429)), (1, (70900 / 429)), (4, (1 / 5)), (6, (1 / 3)), (13, (1 / 15))]

def x7Reduce20D3K1G3C4 : X7Evidence := .floor [(0, (44002 / 429)), (1, (14650 / 143)), (4, (2 / 9)), (6, (1 / 3)), (14, (1 / 18))]

def x7Reduce20D3K1G3C5 : X7Evidence := .floor [(0, (1904 / 33)), (1, (1900 / 33)), (4, (5 / 21)), (6, (1 / 3)), (15, (1 / 21))]

def x7Reduce20D3K1G3C6 : X7Evidence := .floor [(0, (20629 / 858)), (1, (20525 / 858)), (4, (1 / 4)), (6, (1 / 3)), (16, (1 / 24))]

def x7Reduce20D3K1G3C7 : X7Evidence := .floor [(1, (3238471 / 2976116)), (3, (179500 / 171699)), (4, (113891 / 686796)), (16, (1 / 24)), (17, (7226 / 171699))]

def x7Reduce20D3K1G3C8 : X7Evidence := .floor [(1, (75679 / 143000)), (3, (2 / 3)), (4, (209863 / 825000)), (16, (36233 / 1650000)), (17, (3613 / 206250))]

def x7Reduce20D3K1G3C9 : X7Evidence := .floor [(1, (75679 / 143000)), (3, (2 / 3)), (4, (209863 / 825000)), (16, (36233 / 1650000)), (17, (3613 / 206250))]

def x7Reduce20D3K1G3 : ℕ → X7Evidence
  | 0 => x7Reduce20D3K1G3C0
  | 1 => x7Reduce20D3K1G3C0
  | 2 => x7Reduce20D3K1G3C0
  | 3 => x7Reduce20D3K1G3C1
  | 4 => x7Reduce20D3K1G3C2
  | 5 => x7Reduce20D3K1G3C3
  | 6 => x7Reduce20D3K1G3C4
  | 7 => x7Reduce20D3K1G3C5
  | 8 => x7Reduce20D3K1G3C6
  | 9 => x7Reduce20D3K1G3C7
  | 10 => x7Reduce20D3K1G3C8
  | 11 => x7Reduce20D3K1G3C9
  | _ => .floor []

def x7Reduce20D3K1G1C0 : X7Evidence := .floor [(0, (59584 / 143)), (1, (178700 / 429)), (4, (1 / 9)), (6, (1 / 3)), (10, (1 / 9))]

def x7Reduce20D3K1G1C1 : X7Evidence := .floor [(0, (44002 / 429)), (1, (14650 / 143)), (4, (2 / 9)), (6, (1 / 3)), (11, (1 / 18))]

def x7Reduce20D3K1G1C2 : X7Evidence := .floor [(0, (557008 / 23328591)), (3, (5800000 / 87930843)), (4, (64523989 / 263792529)), (6, (1 / 3)), (12, (11703427 / 263792529))]

def x7Reduce20D3K1G1C3 : X7Evidence := .floor [(0, (156937004 / 2807252877)), (3, (33350000 / 215942529)), (4, (192535675 / 647827587)), (6, (36870562 / 215942529)), (12, (11703427 / 647827587))]

def x7Reduce20D3K1G1 : ℕ → X7Evidence
  | 0 => x7Reduce20D3K1G1C0
  | 1 => x7Reduce20D3K1G1C0
  | 2 => x7Reduce20D3K1G1C0
  | 3 => x7Reduce20D3K1G1C0
  | 4 => x7Reduce20D3K1G1C1
  | 5 => x7Reduce20D3K1G1C1
  | 6 => x7Reduce20D3K1G1C1
  | 7 => x7Reduce20D3K1G1C2
  | 8 => x7Reduce20D3K1G1C2
  | 9 => x7Reduce20D3K1G1C2
  | 10 => x7Reduce20D3K1G1C3
  | 11 => x7Reduce20D3K1G1C3
  | _ => .floor []

def x7Reduce20D4K1G4C0 : X7Evidence := .floor [(0, (11409813 / 56475133)), (3, (362500 / 212867809)), (4, (211417809 / 851471236)), (6, (1 / 4)), (10, (181250 / 212867809))]

def x7Reduce20D4K1G4C1 : X7Evidence := .floor [(0, (19604439 / 97925399)), (3, (1087500 / 369103427)), (4, (366203427 / 1476413708)), (6, (1 / 4)), (11, (362500 / 369103427))]

def x7Reduce20D4K1G4C2 : X7Evidence := .floor [(0, (372483 / 1884103)), (3, (362500 / 78117809)), (4, (77392809 / 312471236)), (6, (1 / 4)), (12, (90625 / 78117809))]

def x7Reduce20D4K1G4C3 : X7Evidence := .floor [(0, (2634813 / 13575133)), (3, (362500 / 51167809)), (4, (50587809 / 204671236)), (6, (1 / 4)), (13, (72500 / 51167809))]

def x7Reduce20D4K1G4C4 : X7Evidence := .floor [(0, (4979439 / 26425399)), (3, (1087500 / 99603427)), (4, (98153427 / 398413708)), (6, (1 / 4)), (14, (181250 / 99603427))]

def x7Reduce20D4K1G4C5 : X7Evidence := .floor [(0, (6743691 / 37825931)), (3, (362500 / 20367809)), (4, (139674663 / 570298652)), (6, (1 / 4)), (15, (362500 / 142574663))]

def x7Reduce20D4K1G4C6 : X7Evidence := .floor [(0, (441063 / 2850133)), (3, (362500 / 10742809)), (4, (10380309 / 42971236)), (6, (1 / 4)), (16, (90625 / 21485618))]

def x7Reduce20D4K1G4C7 : X7Evidence := .floor [(1, (219463 / 276848)), (3, (1125 / 1331)), (4, (10627 / 63888)), (16, (1 / 32)), (17, (169 / 15972))]

def x7Reduce20D4K1G4C8 : X7Evidence := .floor [(1, (746111 / 1144000)), (3, (3 / 4)), (4, (1244767 / 6600000)), (16, (115699 / 4400000)), (17, (7267 / 1650000))]

def x7Reduce20D4K1G4C9 : X7Evidence := .floor [(1, (746111 / 1144000)), (3, (3 / 4)), (4, (1244767 / 6600000)), (16, (115699 / 4400000)), (17, (7267 / 1650000))]

def x7Reduce20D4K1G4 : ℕ → X7Evidence
  | 0 => x7Reduce20D4K1G4C0
  | 1 => x7Reduce20D4K1G4C0
  | 2 => x7Reduce20D4K1G4C0
  | 3 => x7Reduce20D4K1G4C1
  | 4 => x7Reduce20D4K1G4C2
  | 5 => x7Reduce20D4K1G4C3
  | 6 => x7Reduce20D4K1G4C4
  | 7 => x7Reduce20D4K1G4C5
  | 8 => x7Reduce20D4K1G4C6
  | 9 => x7Reduce20D4K1G4C7
  | 10 => x7Reduce20D4K1G4C8
  | 11 => x7Reduce20D4K1G4C9
  | _ => .floor []

def x7Reduce20D5K1G5C0 : X7Evidence := .floor [(0, (294539 / 143000)), (1, (3003427 / 1430000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce20D5K1G5C1 : X7Evidence := .floor [(0, (294539 / 143000)), (1, (3003427 / 1430000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce20D5K1G5C2 : X7Evidence := .floor [(0, (294539 / 143000)), (1, (3003427 / 1430000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce20D5K1G5C3 : X7Evidence := .floor [(0, (294539 / 143000)), (1, (3003427 / 1430000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce20D5K1G5C4 : X7Evidence := .floor [(0, (294539 / 143000)), (1, (3003427 / 1430000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce20D5K1G5C5 : X7Evidence := .floor [(0, (294539 / 143000)), (1, (3003427 / 1430000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce20D5K1G5C6 : X7Evidence := .floor [(0, (294539 / 143000)), (1, (3003427 / 1430000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce20D5K1G5C7 : X7Evidence := .floor [(0, (294539 / 143000)), (1, (3003427 / 1430000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce20D5K1G5C8 : X7Evidence := .floor [(0, (294539 / 143000)), (1, (3003427 / 1430000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce20D5K1G5C9 : X7Evidence := .floor [(0, (294539 / 143000)), (1, (3003427 / 1430000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce20D5K1G5 : ℕ → X7Evidence
  | 0 => x7Reduce20D5K1G5C0
  | 1 => x7Reduce20D5K1G5C0
  | 2 => x7Reduce20D5K1G5C0
  | 3 => x7Reduce20D5K1G5C1
  | 4 => x7Reduce20D5K1G5C2
  | 5 => x7Reduce20D5K1G5C3
  | 6 => x7Reduce20D5K1G5C4
  | 7 => x7Reduce20D5K1G5C5
  | 8 => x7Reduce20D5K1G5C6
  | 9 => x7Reduce20D5K1G5C7
  | 10 => x7Reduce20D5K1G5C8
  | 11 => x7Reduce20D5K1G5C9
  | _ => .floor []

def x7Reduce20D5K1G1C0 : X7Evidence := .floor [(0, (294539 / 143000)), (1, (3003427 / 1430000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce20D5K1G1C1 : X7Evidence := .floor [(0, (294539 / 143000)), (1, (3003427 / 1430000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce20D5K1G1C2 : X7Evidence := .floor [(0, (294539 / 143000)), (1, (3003427 / 1430000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce20D5K1G1 : ℕ → X7Evidence
  | 0 => x7Reduce20D5K1G1C0
  | 1 => x7Reduce20D5K1G1C0
  | 2 => x7Reduce20D5K1G1C0
  | 3 => x7Reduce20D5K1G1C0
  | 4 => x7Reduce20D5K1G1C0
  | 5 => x7Reduce20D5K1G1C0
  | 6 => x7Reduce20D5K1G1C1
  | 7 => x7Reduce20D5K1G1C1
  | 8 => x7Reduce20D5K1G1C1
  | 9 => x7Reduce20D5K1G1C1
  | 10 => x7Reduce20D5K1G1C1
  | 11 => x7Reduce20D5K1G1C2
  | _ => .floor []

def x7Reduce20Cases : X7Type → ℕ → X7Evidence
  | ⟨1, 2, 0⟩ => x7Reduce20D1K2G1
  | ⟨1, 5, 0⟩ => x7Reduce20D1K5G1
  | ⟨2, 1, 0⟩ => x7Reduce20D2K1G2
  | ⟨2, 1, 1⟩ => x7Reduce20D2K1G1
  | ⟨2, 2, 0⟩ => x7Reduce20D2K2G2
  | ⟨2, 2, 1⟩ => x7Reduce20D2K2G1
  | ⟨3, 1, 0⟩ => x7Reduce20D3K1G3
  | ⟨3, 1, 1⟩ => x7Reduce20D3K1G1
  | ⟨3, 1, 2⟩ => x7Reduce20D3K1G1
  | ⟨4, 1, 0⟩ => x7Reduce20D4K1G4
  | ⟨5, 1, 0⟩ => x7Reduce20D5K1G5
  | ⟨5, 1, 1⟩ => x7Reduce20D5K1G1
  | ⟨5, 1, 2⟩ => x7Reduce20D5K1G1
  | ⟨5, 1, 3⟩ => x7Reduce20D5K1G1
  | ⟨5, 1, 4⟩ => x7Reduce20D5K1G1
  | _ => fun _ => .floor []

theorem x7Reduce20Cases_ok : ∀ ty ∈ x7NonSurvivors, ∀ q ≤ 11,
    (x7Reduce20Cases ty q).ok x7Reduce20Cell ty q = true := by
  intro ty hty q hq
  simp only [x7NonSurvivors, List.mem_cons, List.not_mem_nil, or_false] at hty
  rcases hty with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> interval_cases q <;> decide +kernel

def x7Reduce20Strip : X7Strip x7NonSurvivors := ⟨x7Reduce20Cell, x7Reduce20Cases, x7Reduce20Cases_ok⟩

end Erdos361.Certificates.Row24Signed
