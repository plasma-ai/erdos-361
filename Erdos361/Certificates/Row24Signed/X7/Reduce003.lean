module

public import Erdos361.Certificates.Row24Signed.X7Checker
import Mathlib.Tactic.IntervalCases

/-! # Donor cuts for the lower packing reduction -/

@[expose] public section

namespace Erdos361.Certificates.Row24Signed

def x7Reduce3Cell : Cell := ⟨(629 / 1440), (661 / 1512), (18 / 77), (-24 / 77), (-3463791 / 11000000), (32697 / 34375), 0⟩

def x7Reduce3D1K2G1C0 : X7Evidence := .floor [(1, (324 / 851)), (2, 1), (4, (2557 / 5957)), (6, (3119 / 5957)), (10, (281 / 11914))]

def x7Reduce3D1K2G1C1 : X7Evidence := .floor [(0, (40820 / 231)), (1, (1949 / 11)), (2, (5 / 6)), (6, (2 / 3)), (11, (1 / 6))]

def x7Reduce3D1K2G1C2 : X7Evidence := .floor [(0, (30500 / 231)), (1, (1457 / 11)), (2, (2 / 3)), (6, (2 / 3)), (12, (1 / 6))]

def x7Reduce3D1K2G1C3 : X7Evidence := .floor [(0, (20180 / 231)), (1, (965 / 11)), (2, (1 / 2)), (6, (2 / 3)), (13, (1 / 6))]

def x7Reduce3D1K2G1C4 : X7Evidence := .floor [(0, (9860 / 231)), (1, 43), (2, (1 / 3)), (6, (2 / 3)), (14, (1 / 6))]

def x7Reduce3D1K2G1C5 : X7Evidence := .floor [(1, (827885 / 903749)), (3, (22375000 / 15528051)), (5, (2338082 / 15528051)), (14, (3172529 / 31056102)), (15, (723595 / 5176017))]

def x7Reduce3D1K2G1C6 : X7Evidence := .floor [(0, (391745 / 9893477)), (3, (3531250 / 8094663)), (4, (833029 / 2698221)), (14, (162641 / 16189326)), (15, (434761 / 8094663))]

def x7Reduce3D1K2G1C7 : X7Evidence := .floor [(0, (391745 / 9893477)), (3, (3531250 / 8094663)), (4, (833029 / 2698221)), (14, (162641 / 16189326)), (15, (434761 / 8094663))]

def x7Reduce3D1K2G1 : ℕ → X7Evidence
  | 0 => x7Reduce3D1K2G1C0
  | 1 => x7Reduce3D1K2G1C0
  | 2 => x7Reduce3D1K2G1C0
  | 3 => x7Reduce3D1K2G1C0
  | 4 => x7Reduce3D1K2G1C0
  | 5 => x7Reduce3D1K2G1C1
  | 6 => x7Reduce3D1K2G1C2
  | 7 => x7Reduce3D1K2G1C3
  | 8 => x7Reduce3D1K2G1C4
  | 9 => x7Reduce3D1K2G1C5
  | 10 => x7Reduce3D1K2G1C6
  | 11 => x7Reduce3D1K2G1C7
  | _ => .floor []

def x7Reduce3D1K5G1C0 : X7Evidence := .floor [(0, (172529 / 343750)), (1, (150423 / 343750)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce3D1K5G1C1 : X7Evidence := .floor [(0, (172529 / 343750)), (1, (150423 / 343750)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce3D1K5G1 : ℕ → X7Evidence
  | 0 => x7Reduce3D1K5G1C0
  | 1 => x7Reduce3D1K5G1C0
  | 2 => x7Reduce3D1K5G1C0
  | 3 => x7Reduce3D1K5G1C0
  | 4 => x7Reduce3D1K5G1C0
  | 5 => x7Reduce3D1K5G1C0
  | 6 => x7Reduce3D1K5G1C0
  | 7 => x7Reduce3D1K5G1C0
  | 8 => x7Reduce3D1K5G1C0
  | 9 => x7Reduce3D1K5G1C0
  | 10 => x7Reduce3D1K5G1C0
  | 11 => x7Reduce3D1K5G1C1
  | _ => .floor []

def x7Reduce3D2K1G2C0 : X7Evidence := .floor [(0, (39790 / 77)), (1, (11373 / 22)), (2, (1 / 2)), (6, (1 / 2)), (10, (1 / 4))]

def x7Reduce3D2K1G2C1 : X7Evidence := .floor [(0, (34630 / 77)), (1, (9897 / 22)), (2, (1 / 4)), (6, (1 / 2)), (11, (1 / 4))]

def x7Reduce3D2K1G2C2 : X7Evidence := .floor [(0, (4210 / 11)), (1, (8421 / 22)), (6, (1 / 2)), (12, (1 / 4))]

def x7Reduce3D2K1G2C3 : X7Evidence := .floor [(0, (2698 / 11)), (1, (5397 / 22)), (4, (1 / 10)), (6, (1 / 2)), (13, (1 / 5))]

def x7Reduce3D2K1G2C4 : X7Evidence := .floor [(0, (1690 / 11)), (1, (3381 / 22)), (4, (1 / 6)), (6, (1 / 2)), (14, (1 / 6))]

def x7Reduce3D2K1G2C5 : X7Evidence := .floor [(0, (970 / 11)), (1, (1941 / 22)), (4, (3 / 14)), (6, (1 / 2)), (15, (1 / 7))]

def x7Reduce3D2K1G2C6 : X7Evidence := .floor [(0, (430 / 11)), (1, (861 / 22)), (4, (1 / 4)), (6, (1 / 2)), (16, (1 / 8))]

def x7Reduce3D2K1G2C7 : X7Evidence := .floor [(1, (46145 / 91549)), (3, (1937500 / 1922529)), (4, (36288515 / 138422088)), (16, (1 / 16)), (17, (1952471 / 34605522))]

def x7Reduce3D2K1G2C8 : X7Evidence := .floor [(1, (1447 / 68750)), (3, (1 / 2)), (4, (72827471 / 189000000)), (16, (672529 / 42000000)), (17, (1952471 / 47250000))]

def x7Reduce3D2K1G2C9 : X7Evidence := .floor [(1, (1447 / 68750)), (3, (1 / 2)), (4, (72827471 / 189000000)), (16, (672529 / 42000000)), (17, (1952471 / 47250000))]

def x7Reduce3D2K1G2 : ℕ → X7Evidence
  | 0 => x7Reduce3D2K1G2C0
  | 1 => x7Reduce3D2K1G2C0
  | 2 => x7Reduce3D2K1G2C0
  | 3 => x7Reduce3D2K1G2C1
  | 4 => x7Reduce3D2K1G2C2
  | 5 => x7Reduce3D2K1G2C3
  | 6 => x7Reduce3D2K1G2C4
  | 7 => x7Reduce3D2K1G2C5
  | 8 => x7Reduce3D2K1G2C6
  | 9 => x7Reduce3D2K1G2C7
  | 10 => x7Reduce3D2K1G2C8
  | 11 => x7Reduce3D2K1G2C9
  | _ => .floor []

def x7Reduce3D2K1G1C0 : X7Evidence := .floor [(0, (39790 / 77)), (1, (11373 / 22)), (2, (1 / 2)), (6, (1 / 2)), (10, (1 / 4))]

def x7Reduce3D2K1G1C1 : X7Evidence := .floor [(0, (4210 / 11)), (1, (8421 / 22)), (6, (1 / 2)), (11, (1 / 4))]

def x7Reduce3D2K1G1C2 : X7Evidence := .floor [(0, (1690 / 11)), (1, (3381 / 22)), (4, (1 / 6)), (6, (1 / 2)), (12, (1 / 6))]

def x7Reduce3D2K1G1C3 : X7Evidence := .floor [(0, (430 / 11)), (1, (861 / 22)), (4, (1 / 4)), (6, (1 / 2)), (13, (1 / 8))]

def x7Reduce3D2K1G1C4 : X7Evidence := .shell [(0, (7957703 / 275000)), (1, (8140461 / 275000)), (3, (7 / 4))] [[(1, (45197 / 137500)), (3, (1 / 4))], [(0, (263421 / 199298)), (3, (28125 / 9059)), (4, (115871 / 36236)), (5, (7163 / 36236)), (7, (174017 / 18118))], [(1, (90197 / 27500)), (3, (5 / 4)), (5, 1), (6, 1)], [(1, (756 / 1199)), (2, (63 / 218)), (4, (588 / 109)), (5, (479 / 109)), (7, (132 / 109))]]

def x7Reduce3D2K1G1C5 : X7Evidence := .floor [(1, (1447 / 68750)), (3, (1 / 2)), (4, (72827471 / 189000000)), (13, (2772529 / 75600000)), (14, (1952471 / 94500000))]

def x7Reduce3D2K1G1 : ℕ → X7Evidence
  | 0 => x7Reduce3D2K1G1C0
  | 1 => x7Reduce3D2K1G1C0
  | 2 => x7Reduce3D2K1G1C0
  | 3 => x7Reduce3D2K1G1C1
  | 4 => x7Reduce3D2K1G1C1
  | 5 => x7Reduce3D2K1G1C2
  | 6 => x7Reduce3D2K1G1C2
  | 7 => x7Reduce3D2K1G1C3
  | 8 => x7Reduce3D2K1G1C3
  | 9 => x7Reduce3D2K1G1C4
  | 10 => x7Reduce3D2K1G1C4
  | 11 => x7Reduce3D2K1G1C5
  | _ => .floor []

def x7Reduce3D2K2G2C0 : X7Evidence := .floor [(0, (1800 / 8921)), (4, (196 / 811)), (6, (205 / 811)), (10, (9 / 3244))]

def x7Reduce3D2K2G2C1 : X7Evidence := .floor [(0, (36263421 / 183190172)), (3, (28125 / 8326826)), (4, (3994663 / 16653652)), (6, (4219663 / 16653652)), (11, (28125 / 8326826))]

def x7Reduce3D2K2G2C2 : X7Evidence := .floor [(0, (13763421 / 71677672)), (3, (28125 / 3258076)), (4, (1544663 / 6516152)), (6, (1657163 / 6516152)), (12, (28125 / 6516152))]

def x7Reduce3D2K2G2C3 : X7Evidence := .floor [(0, (18790263 / 103520516)), (3, (84375 / 4705478)), (4, (2183989 / 9410956)), (6, (2408989 / 9410956)), (13, (28125 / 4705478))]

def x7Reduce3D2K2G2C4 : X7Evidence := .floor [(0, (2513421 / 15921422)), (3, (28125 / 723701)), (4, (319663 / 1447402)), (6, (375913 / 1447402)), (14, (28125 / 2894804))]

def x7Reduce3D2K2G2C5 : X7Evidence := .floor [(1, (222885 / 986381)), (3, (12125000 / 16947819)), (4, (804215 / 5649273)), (14, (2422529 / 67791276)), (15, (353 / 2421117))]

def x7Reduce3D2K2G2C6 : X7Evidence := .floor [(1, (2224015 / 9889671)), (3, (121375000 / 169922529)), (4, (8093314 / 56640843)), (14, (24218167 / 679690116)), (15, (1765 / 24274647))]

def x7Reduce3D2K2G2C7 : X7Evidence := .floor [(1, (2224015 / 9889671)), (3, (121375000 / 169922529)), (4, (8093314 / 56640843)), (14, (24218167 / 679690116)), (15, (1765 / 24274647))]

def x7Reduce3D2K2G2 : ℕ → X7Evidence
  | 0 => x7Reduce3D2K2G2C0
  | 1 => x7Reduce3D2K2G2C0
  | 2 => x7Reduce3D2K2G2C0
  | 3 => x7Reduce3D2K2G2C0
  | 4 => x7Reduce3D2K2G2C0
  | 5 => x7Reduce3D2K2G2C1
  | 6 => x7Reduce3D2K2G2C2
  | 7 => x7Reduce3D2K2G2C3
  | 8 => x7Reduce3D2K2G2C4
  | 9 => x7Reduce3D2K2G2C5
  | 10 => x7Reduce3D2K2G2C6
  | 11 => x7Reduce3D2K2G2C7
  | _ => .floor []

def x7Reduce3D2K2G1C0 : X7Evidence := .floor [(0, (1800 / 8921)), (4, (196 / 811)), (6, (205 / 811)), (10, (9 / 3244))]

def x7Reduce3D2K2G1C1 : X7Evidence := .floor [(0, (13763421 / 71677672)), (3, (28125 / 3258076)), (4, (1544663 / 6516152)), (6, (1657163 / 6516152)), (11, (28125 / 6516152))]

def x7Reduce3D2K2G1C2 : X7Evidence := .floor [(0, (2513421 / 15921422)), (3, (28125 / 723701)), (4, (319663 / 1447402)), (6, (375913 / 1447402)), (12, (28125 / 2894804))]

def x7Reduce3D2K2G1C3 : X7Evidence := .shell [(0, (7957703 / 275000)), (1, (8140461 / 275000)), (3, (7 / 4))] [[(1, (45197 / 137500)), (3, (1 / 4))], [(0, (263421 / 199298)), (3, (28125 / 9059)), (4, (152107 / 36236)), (5, (115871 / 36236)), (7, (174017 / 18118))], [(1, (2646 / 1705)), (2, (441 / 620)), (5, (152 / 155)), (6, (468 / 155)), (7, (948 / 155))], [(1, (756 / 1199)), (2, (63 / 218)), (4, (261 / 109)), (5, (588 / 109)), (7, (132 / 109))]]

def x7Reduce3D2K2G1C4 : X7Evidence := .floor [(1, (2224015 / 9889671)), (3, (121375000 / 169922529)), (4, (8093314 / 56640843)), (12, (2693653 / 75521124)), (13, (1765 / 48549294))]

def x7Reduce3D2K2G1 : ℕ → X7Evidence
  | 0 => x7Reduce3D2K2G1C0
  | 1 => x7Reduce3D2K2G1C0
  | 2 => x7Reduce3D2K2G1C0
  | 3 => x7Reduce3D2K2G1C0
  | 4 => x7Reduce3D2K2G1C0
  | 5 => x7Reduce3D2K2G1C1
  | 6 => x7Reduce3D2K2G1C1
  | 7 => x7Reduce3D2K2G1C2
  | 8 => x7Reduce3D2K2G1C2
  | 9 => x7Reduce3D2K2G1C3
  | 10 => x7Reduce3D2K2G1C3
  | 11 => x7Reduce3D2K2G1C4
  | _ => .floor []

def x7Reduce3D3K1G3C0 : X7Evidence := .floor [(0, (11680 / 33)), (1, (3892 / 11)), (6, (1 / 3)), (10, (1 / 6))]

def x7Reduce3D3K1G3C1 : X7Evidence := .floor [(0, (6640 / 33)), (1, (2212 / 11)), (4, (1 / 9)), (6, (1 / 3)), (11, (1 / 9))]

def x7Reduce3D3K1G3C2 : X7Evidence := .floor [(0, (4120 / 33)), (1, (1372 / 11)), (4, (1 / 6)), (6, (1 / 3)), (12, (1 / 12))]

def x7Reduce3D3K1G3C3 : X7Evidence := .floor [(0, (2608 / 33)), (1, (868 / 11)), (4, (1 / 5)), (6, (1 / 3)), (13, (1 / 15))]

def x7Reduce3D3K1G3C4 : X7Evidence := .floor [(0, (1600 / 33)), (1, (532 / 11)), (4, (2 / 9)), (6, (1 / 3)), (14, (1 / 18))]

def x7Reduce3D3K1G3C5 : X7Evidence := .floor [(0, (80 / 3)), (1, (292 / 11)), (4, (5 / 21)), (6, (1 / 3)), (15, (1 / 21))]

def x7Reduce3D3K1G3C6 : X7Evidence := .floor [(0, (340 / 33)), (1, (112 / 11)), (4, (1 / 4)), (6, (1 / 3)), (16, (1 / 24))]

def x7Reduce3D3K1G3C7 : X7Evidence := .floor [(1, (289615 / 1007039)), (3, (500000 / 640843)), (4, (15556249 / 69211044)), (16, (1 / 24)), (17, (218314 / 17302761))]

def x7Reduce3D3K1G3C8 : X7Evidence := .floor [(1, (6173 / 34375)), (3, (2 / 3)), (4, (11921657 / 47250000)), (16, (328343 / 10500000)), (17, (109157 / 11812500))]

def x7Reduce3D3K1G3C9 : X7Evidence := .floor [(1, (6173 / 34375)), (3, (2 / 3)), (4, (11921657 / 47250000)), (16, (328343 / 10500000)), (17, (109157 / 11812500))]

def x7Reduce3D3K1G3 : ℕ → X7Evidence
  | 0 => x7Reduce3D3K1G3C0
  | 1 => x7Reduce3D3K1G3C0
  | 2 => x7Reduce3D3K1G3C0
  | 3 => x7Reduce3D3K1G3C1
  | 4 => x7Reduce3D3K1G3C2
  | 5 => x7Reduce3D3K1G3C3
  | 6 => x7Reduce3D3K1G3C4
  | 7 => x7Reduce3D3K1G3C5
  | 8 => x7Reduce3D3K1G3C6
  | 9 => x7Reduce3D3K1G3C7
  | 10 => x7Reduce3D3K1G3C8
  | 11 => x7Reduce3D3K1G3C9
  | _ => .floor []

def x7Reduce3D3K1G1C0 : X7Evidence := .floor [(0, (6640 / 33)), (1, (2212 / 11)), (4, (1 / 9)), (6, (1 / 3)), (10, (1 / 9))]

def x7Reduce3D3K1G1C1 : X7Evidence := .floor [(0, (1600 / 33)), (1, (532 / 11)), (4, (2 / 9)), (6, (1 / 3)), (11, (1 / 18))]

def x7Reduce3D3K1G1C2 : X7Evidence := .floor [(0, (117076 / 3123879)), (3, (25000 / 283989)), (4, (612641 / 2555901)), (6, (1 / 3)), (12, (119663 / 2555901))]

def x7Reduce3D3K1G1C3 : X7Evidence := .floor [(0, (673187 / 7102887)), (3, (143750 / 645717)), (4, (1697825 / 5811453)), (6, (95576 / 645717)), (12, (119663 / 5811453))]

def x7Reduce3D3K1G1 : ℕ → X7Evidence
  | 0 => x7Reduce3D3K1G1C0
  | 1 => x7Reduce3D3K1G1C0
  | 2 => x7Reduce3D3K1G1C0
  | 3 => x7Reduce3D3K1G1C0
  | 4 => x7Reduce3D3K1G1C1
  | 5 => x7Reduce3D3K1G1C1
  | 6 => x7Reduce3D3K1G1C1
  | 7 => x7Reduce3D3K1G1C2
  | 8 => x7Reduce3D3K1G1C2
  | 9 => x7Reduce3D3K1G1C2
  | 10 => x7Reduce3D3K1G1C3
  | 11 => x7Reduce3D3K1G1C3
  | _ => .floor []

def x7Reduce3D4K1G4C0 : X7Evidence := .floor [(0, (3529269 / 17573908)), (3, (3125 / 798814)), (4, (393157 / 1597628)), (6, (1 / 4)), (10, (3125 / 1597628))]

def x7Reduce3D4K1G4C1 : X7Evidence := .floor [(0, (553437 / 2792884)), (3, (9375 / 1396442)), (4, (685721 / 2792884)), (6, (1 / 4)), (11, (3125 / 1396442))]

def x7Reduce3D4K1G4C2 : X7Evidence := .floor [(0, (1279269 / 6573908)), (3, (3125 / 298814)), (4, (73141 / 298814)), (6, (1 / 4)), (12, (3125 / 1195256))]

def x7Reduce3D4K1G4C3 : X7Evidence := .floor [(0, (118467 / 624844)), (3, (3125 / 198814)), (4, (96907 / 397628)), (6, (1 / 4)), (13, (625 / 198814))]

def x7Reduce3D4K1G4C4 : X7Evidence := .floor [(0, (1587807 / 8721724)), (3, (9375 / 396442)), (4, (191971 / 792884)), (6, (1 / 4)), (14, (3125 / 792884))]

def x7Reduce3D4K1G4C5 : X7Evidence := .floor [(0, (2204883 / 13017356)), (3, (21875 / 591698)), (4, (283349 / 1183396)), (6, (1 / 4)), (15, (3125 / 591698))]

def x7Reduce3D4K1G4C6 : X7Evidence := .floor [(0, (154269 / 1073908)), (3, (3125 / 48814)), (4, (45689 / 195256)), (6, (1 / 4)), (16, (3125 / 390512))]

def x7Reduce3D4K1G4C7 : X7Evidence := .floor [(1, (7029477 / 77773828)), (3, (843750 / 1767587)), (4, (1486337 / 7070348)), (6, (642587 / 7070348)), (16, (140625 / 7070348))]

def x7Reduce3D4K1G4C8 : X7Evidence := .floor [(1, (7029477 / 77773828)), (3, (843750 / 1767587)), (4, (1486337 / 7070348)), (6, (642587 / 7070348)), (16, (140625 / 7070348))]

def x7Reduce3D4K1G4C9 : X7Evidence := .floor [(1, (7029477 / 77773828)), (3, (843750 / 1767587)), (4, (1486337 / 7070348)), (6, (642587 / 7070348)), (16, (140625 / 7070348))]

def x7Reduce3D4K1G4 : ℕ → X7Evidence
  | 0 => x7Reduce3D4K1G4C0
  | 1 => x7Reduce3D4K1G4C0
  | 2 => x7Reduce3D4K1G4C0
  | 3 => x7Reduce3D4K1G4C1
  | 4 => x7Reduce3D4K1G4C2
  | 5 => x7Reduce3D4K1G4C3
  | 6 => x7Reduce3D4K1G4C4
  | 7 => x7Reduce3D4K1G4C5
  | 8 => x7Reduce3D4K1G4C6
  | 9 => x7Reduce3D4K1G4C7
  | 10 => x7Reduce3D4K1G4C8
  | 11 => x7Reduce3D4K1G4C9
  | _ => .floor []

def x7Reduce3D5K1G5C0 : X7Evidence := .floor [(0, (172529 / 343750)), (1, (150423 / 343750)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce3D5K1G5C1 : X7Evidence := .floor [(0, (172529 / 343750)), (1, (150423 / 343750)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce3D5K1G5C2 : X7Evidence := .floor [(0, (172529 / 343750)), (1, (150423 / 343750)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce3D5K1G5C3 : X7Evidence := .floor [(0, (172529 / 343750)), (1, (150423 / 343750)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce3D5K1G5C4 : X7Evidence := .floor [(0, (172529 / 343750)), (1, (150423 / 343750)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce3D5K1G5C5 : X7Evidence := .floor [(0, (172529 / 343750)), (1, (150423 / 343750)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce3D5K1G5C6 : X7Evidence := .floor [(0, (172529 / 343750)), (1, (150423 / 343750)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce3D5K1G5C7 : X7Evidence := .floor [(0, (172529 / 343750)), (1, (150423 / 343750)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce3D5K1G5C8 : X7Evidence := .floor [(0, (172529 / 343750)), (1, (150423 / 343750)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce3D5K1G5C9 : X7Evidence := .floor [(0, (172529 / 343750)), (1, (150423 / 343750)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce3D5K1G5 : ℕ → X7Evidence
  | 0 => x7Reduce3D5K1G5C0
  | 1 => x7Reduce3D5K1G5C0
  | 2 => x7Reduce3D5K1G5C0
  | 3 => x7Reduce3D5K1G5C1
  | 4 => x7Reduce3D5K1G5C2
  | 5 => x7Reduce3D5K1G5C3
  | 6 => x7Reduce3D5K1G5C4
  | 7 => x7Reduce3D5K1G5C5
  | 8 => x7Reduce3D5K1G5C6
  | 9 => x7Reduce3D5K1G5C7
  | 10 => x7Reduce3D5K1G5C8
  | 11 => x7Reduce3D5K1G5C9
  | _ => .floor []

def x7Reduce3D5K1G1C0 : X7Evidence := .floor [(0, (172529 / 343750)), (1, (150423 / 343750)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce3D5K1G1C1 : X7Evidence := .floor [(0, (172529 / 343750)), (1, (150423 / 343750)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce3D5K1G1C2 : X7Evidence := .floor [(0, (172529 / 343750)), (1, (150423 / 343750)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce3D5K1G1 : ℕ → X7Evidence
  | 0 => x7Reduce3D5K1G1C0
  | 1 => x7Reduce3D5K1G1C0
  | 2 => x7Reduce3D5K1G1C0
  | 3 => x7Reduce3D5K1G1C0
  | 4 => x7Reduce3D5K1G1C0
  | 5 => x7Reduce3D5K1G1C0
  | 6 => x7Reduce3D5K1G1C1
  | 7 => x7Reduce3D5K1G1C1
  | 8 => x7Reduce3D5K1G1C1
  | 9 => x7Reduce3D5K1G1C1
  | 10 => x7Reduce3D5K1G1C1
  | 11 => x7Reduce3D5K1G1C2
  | _ => .floor []

def x7Reduce3Cases : X7Type → ℕ → X7Evidence
  | ⟨1, 2, 0⟩ => x7Reduce3D1K2G1
  | ⟨1, 5, 0⟩ => x7Reduce3D1K5G1
  | ⟨2, 1, 0⟩ => x7Reduce3D2K1G2
  | ⟨2, 1, 1⟩ => x7Reduce3D2K1G1
  | ⟨2, 2, 0⟩ => x7Reduce3D2K2G2
  | ⟨2, 2, 1⟩ => x7Reduce3D2K2G1
  | ⟨3, 1, 0⟩ => x7Reduce3D3K1G3
  | ⟨3, 1, 1⟩ => x7Reduce3D3K1G1
  | ⟨3, 1, 2⟩ => x7Reduce3D3K1G1
  | ⟨4, 1, 0⟩ => x7Reduce3D4K1G4
  | ⟨5, 1, 0⟩ => x7Reduce3D5K1G5
  | ⟨5, 1, 1⟩ => x7Reduce3D5K1G1
  | ⟨5, 1, 2⟩ => x7Reduce3D5K1G1
  | ⟨5, 1, 3⟩ => x7Reduce3D5K1G1
  | ⟨5, 1, 4⟩ => x7Reduce3D5K1G1
  | _ => fun _ => .floor []

theorem x7Reduce3Cases_ok : ∀ ty ∈ x7NonSurvivors, ∀ q ≤ 11,
    (x7Reduce3Cases ty q).ok x7Reduce3Cell ty q = true := by
  intro ty hty q hq
  simp only [x7NonSurvivors, List.mem_cons, List.not_mem_nil, or_false] at hty
  rcases hty with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> interval_cases q <;> decide +kernel

def x7Reduce3Strip : X7Strip x7NonSurvivors := ⟨x7Reduce3Cell, x7Reduce3Cases, x7Reduce3Cases_ok⟩

end Erdos361.Certificates.Row24Signed
