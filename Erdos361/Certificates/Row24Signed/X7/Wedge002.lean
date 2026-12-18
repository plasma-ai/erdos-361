module

public import Erdos361.Certificates.Row24Signed.X7Checker
import Mathlib.Tactic.IntervalCases

/-! # Donor cuts for the lower packing wedge -/

@[expose] public section

namespace Erdos361.Certificates.Row24Signed

def x7Wedge2Cell : Cell := ⟨(14813 / 33750), (22228 / 50625), (18 / 77), (-24 / 77), (-3277847 / 17000000), (8991 / 13600), 0⟩

def x7Wedge2D1K1G1C0 : X7Evidence := .floor [(0, (2833335 / 1309)), (1, (257715 / 119)), (2, 2), (6, 1), (10, (1 / 2))]

def x7Wedge2D1K1G1C1 : X7Evidence := .floor [(0, (2455557 / 1309)), (1, (223353 / 119)), (2, (3 / 2)), (6, 1), (11, (1 / 2))]

def x7Wedge2D1K1G1C2 : X7Evidence := .floor [(0, (188889 / 119)), (1, (188991 / 119)), (2, 1), (6, 1), (12, (1 / 2))]

def x7Wedge2D1K1G1C3 : X7Evidence := .floor [(0, (1700001 / 1309)), (1, (154629 / 119)), (2, (1 / 2)), (6, 1), (13, (1 / 2))]

def x7Wedge2D1K1G1C4 : X7Evidence := .floor [(0, (188889 / 187)), (1, (17181 / 17)), (6, 1), (14, (1 / 2))]

def x7Wedge2D1K1G1C5 : X7Evidence := .floor [(0, (765348 / 1309)), (1, (69642 / 119)), (4, (1 / 7)), (6, 1), (15, (3 / 7))]

def x7Wedge2D1K1G1C6 : X7Evidence := .floor [(1, (399935 / 1092539)), (3, (213232000 / 171785691)), (4, (69396065 / 171785691)), (15, (1 / 7)), (16, (26654000 / 171785691))]

def x7Wedge2D1K1G1C7 : X7Evidence := .floor [(1, (30900665 / 91919476)), (3, (14551000 / 12165813)), (4, (212068951 / 437969268)), (16, (1 / 8)), (17, (14551000 / 109492317))]

def x7Wedge2D1K1G1C8 : X7Evidence := .floor [(1, (5045 / 27973)), (3, (2176000 / 2265813)), (4, (1327099 / 2265813)), (17, (1 / 9)), (18, (217600 / 2265813))]

def x7Wedge2D1K1G1C9 : X7Evidence := .floor [(0, (5 / 11)), (4, (2642 / 3375)), (17, (58 / 675)), (18, (17 / 750))]

def x7Wedge2D1K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge2D1K1G1C0
  | 1 => x7Wedge2D1K1G1C0
  | 2 => x7Wedge2D1K1G1C0
  | 3 => x7Wedge2D1K1G1C1
  | 4 => x7Wedge2D1K1G1C2
  | 5 => x7Wedge2D1K1G1C3
  | 6 => x7Wedge2D1K1G1C4
  | 7 => x7Wedge2D1K1G1C5
  | 8 => x7Wedge2D1K1G1C6
  | 9 => x7Wedge2D1K1G1C7
  | 10 => x7Wedge2D1K1G1C8
  | 11 => x7Wedge2D1K1G1C9
  | _ => .floor []

def x7Wedge2D1K2G1C0 : X7Evidence := .floor [(1, (151875 / 397558)), (2, 1), (4, (169109 / 397558)), (6, (208669 / 397558)), (10, (4945 / 198779))]

def x7Wedge2D1K2G1C1 : X7Evidence := .floor [(0, (1482421 / 3927)), (1, (44978 / 119)), (2, (5 / 6)), (6, (2 / 3)), (11, (1 / 6))]

def x7Wedge2D1K2G1C2 : X7Evidence := .floor [(0, (64979 / 231)), (1, (1972 / 7)), (2, (2 / 3)), (6, (2 / 3)), (12, (1 / 6))]

def x7Wedge2D1K2G1C3 : X7Evidence := .floor [(0, (726865 / 3927)), (1, (22070 / 119)), (2, (1 / 2)), (6, (2 / 3)), (13, (1 / 6))]

def x7Wedge2D1K2G1C4 : X7Evidence := .floor [(0, (349087 / 3927)), (1, (10616 / 119)), (2, (1 / 3)), (6, (2 / 3)), (14, (1 / 6))]

def x7Wedge2D1K2G1C5 : X7Evidence := .floor [(1, (2058790 / 23930951)), (3, (8476000 / 10365813)), (4, (22029046 / 190039905)), (14, (89512691 / 1140239430)), (15, (28234561 / 570119715))]

def x7Wedge2D1K2G1C6 : X7Evidence := .floor [(0, (14168680 / 84398149)), (3, (5284000 / 12185829)), (4, (1222057 / 4061943)), (14, (756803 / 24371658)), (15, (430513 / 12185829))]

def x7Wedge2D1K2G1C7 : X7Evidence := .floor [(0, (14168680 / 84398149)), (3, (5284000 / 12185829)), (4, (1222057 / 4061943)), (14, (756803 / 24371658)), (15, (430513 / 12185829))]

def x7Wedge2D1K2G1 : ℕ → X7Evidence
  | 0 => x7Wedge2D1K2G1C0
  | 1 => x7Wedge2D1K2G1C0
  | 2 => x7Wedge2D1K2G1C0
  | 3 => x7Wedge2D1K2G1C0
  | 4 => x7Wedge2D1K2G1C0
  | 5 => x7Wedge2D1K2G1C1
  | 6 => x7Wedge2D1K2G1C2
  | 7 => x7Wedge2D1K2G1C3
  | 8 => x7Wedge2D1K2G1C4
  | 9 => x7Wedge2D1K2G1C5
  | 10 => x7Wedge2D1K2G1C6
  | 11 => x7Wedge2D1K2G1C7
  | _ => .floor []

def x7Wedge2D1K3G1C0 : X7Evidence := .floor [(1, (33750 / 1230569)), (2, (452165 / 1230569)), (4, (326239 / 1230569)), (6, (452165 / 1230569)), (10, (62963 / 3691707))]

def x7Wedge2D1K3G1C1 : X7Evidence := .floor [(1, (33750 / 852791)), (2, (915754 / 2558373)), (4, (200313 / 852791)), (6, (326239 / 852791)), (11, (62963 / 2558373))]

def x7Wedge2D1K3G1C2 : X7Evidence := .floor [(1, (33750 / 475013)), (2, (1 / 3)), (4, (74387 / 475013)), (6, (200313 / 475013)), (12, (62963 / 1425039))]

def x7Wedge2D1K3G1C3 : X7Evidence := .floor [(0, (130 / 1562759)), (3, (1396000 / 2030751)), (4, (119 / 2030751)), (12, (253829 / 4061502)), (13, (14095 / 676917))]

def x7Wedge2D1K3G1C4 : X7Evidence := .floor [(0, (2147245 / 25098766)), (3, (3034000 / 5435829)), (4, (632171 / 5435829)), (12, (36094 / 776547)), (13, (14095 / 1811943))]

def x7Wedge2D1K3G1C5 : X7Evidence := .floor [(0, (2147245 / 25098766)), (3, (3034000 / 5435829)), (4, (632171 / 5435829)), (12, (36094 / 776547)), (13, (14095 / 1811943))]

def x7Wedge2D1K3G1 : ℕ → X7Evidence
  | 0 => x7Wedge2D1K3G1C0
  | 1 => x7Wedge2D1K3G1C0
  | 2 => x7Wedge2D1K3G1C0
  | 3 => x7Wedge2D1K3G1C0
  | 4 => x7Wedge2D1K3G1C0
  | 5 => x7Wedge2D1K3G1C0
  | 6 => x7Wedge2D1K3G1C0
  | 7 => x7Wedge2D1K3G1C1
  | 8 => x7Wedge2D1K3G1C2
  | 9 => x7Wedge2D1K3G1C3
  | 10 => x7Wedge2D1K3G1C4
  | 11 => x7Wedge2D1K3G1C5
  | _ => .floor []

def x7Wedge2D1K4G1C0 : X7Evidence := .floor [(0, (16875 / 123266)), (2, (357 / 5603)), (4, (1909 / 11206)), (6, (3337 / 11206)), (10, (357 / 22412))]

def x7Wedge2D1K4G1C1 : X7Evidence := .floor [(0, (614439 / 7830856)), (3, (45900 / 88987)), (4, (12487 / 355948)), (6, (12487 / 355948)), (10, (3825 / 88987))]

def x7Wedge2D1K4G1C2 : X7Evidence := .floor [(0, (614439 / 7830856)), (3, (45900 / 88987)), (4, (12487 / 355948)), (6, (12487 / 355948)), (10, (3825 / 88987))]

def x7Wedge2D1K4G1C3 : X7Evidence := .floor [(0, (614439 / 7830856)), (3, (45900 / 88987)), (4, (12487 / 355948)), (6, (12487 / 355948)), (10, (3825 / 88987))]

def x7Wedge2D1K4G1 : ℕ → X7Evidence
  | 0 => x7Wedge2D1K4G1C0
  | 1 => x7Wedge2D1K4G1C0
  | 2 => x7Wedge2D1K4G1C0
  | 3 => x7Wedge2D1K4G1C0
  | 4 => x7Wedge2D1K4G1C0
  | 5 => x7Wedge2D1K4G1C0
  | 6 => x7Wedge2D1K4G1C0
  | 7 => x7Wedge2D1K4G1C0
  | 8 => x7Wedge2D1K4G1C0
  | 9 => x7Wedge2D1K4G1C1
  | 10 => x7Wedge2D1K4G1C2
  | 11 => x7Wedge2D1K4G1C3
  | _ => .floor []

def x7Wedge2D1K5G1C0 : X7Evidence := .floor [(0, (6073013 / 748000)), (1, (271887 / 34000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge2D1K5G1C1 : X7Evidence := .floor [(0, (6073013 / 748000)), (1, (271887 / 34000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge2D1K5G1 : ℕ → X7Evidence
  | 0 => x7Wedge2D1K5G1C0
  | 1 => x7Wedge2D1K5G1C0
  | 2 => x7Wedge2D1K5G1C0
  | 3 => x7Wedge2D1K5G1C0
  | 4 => x7Wedge2D1K5G1C0
  | 5 => x7Wedge2D1K5G1C0
  | 6 => x7Wedge2D1K5G1C0
  | 7 => x7Wedge2D1K5G1C0
  | 8 => x7Wedge2D1K5G1C0
  | 9 => x7Wedge2D1K5G1C0
  | 10 => x7Wedge2D1K5G1C0
  | 11 => x7Wedge2D1K5G1C1
  | _ => .floor []

def x7Wedge2D2K1G2C0 : X7Evidence := .floor [(0, (2924989 / 2618)), (1, (132978 / 119)), (2, (1 / 2)), (6, (1 / 2)), (10, (1 / 4))]

def x7Wedge2D2K1G2C1 : X7Evidence := .floor [(0, (2547211 / 2618)), (1, (115797 / 119)), (2, (1 / 4)), (6, (1 / 2)), (11, (1 / 4))]

def x7Wedge2D2K1G2C2 : X7Evidence := .floor [(0, (309919 / 374)), (1, (14088 / 17)), (6, (1 / 2)), (12, (1 / 4))]

def x7Wedge2D2K1G2C3 : X7Evidence := .floor [(0, (99272 / 187)), (1, (18051 / 34)), (4, (1 / 10)), (6, (1 / 2)), (13, (1 / 5))]

def x7Wedge2D2K1G2C4 : X7Evidence := .floor [(0, (62147 / 187)), (1, (11301 / 34)), (4, (1 / 6)), (6, (1 / 2)), (14, (1 / 6))]

def x7Wedge2D2K1G2C5 : X7Evidence := .floor [(0, (249404 / 1309)), (1, (45357 / 238)), (4, (3 / 14)), (6, (1 / 2)), (15, (1 / 7))]

def x7Wedge2D2K1G2C6 : X7Evidence := .floor [(1, (1326355 / 8740312)), (3, (157544500 / 171785691)), (4, (347512951 / 1374285528)), (15, (1 / 14)), (16, (143303309 / 2748571056))]

def x7Wedge2D2K1G2C7 : X7Evidence := .floor [(0, (1685 / 26476208)), (3, (18250 / 26547)), (4, (637145 / 1911384)), (16, (1 / 16)), (17, (9953 / 477846))]

def x7Wedge2D2K1G2C8 : X7Evidence := .floor [(0, (37099 / 299200)), (3, (1 / 2)), (4, (5132171 / 13500000)), (16, (117829 / 3000000)), (17, (69671 / 3375000))]

def x7Wedge2D2K1G2C9 : X7Evidence := .floor [(0, (37099 / 299200)), (3, (1 / 2)), (4, (5132171 / 13500000)), (16, (117829 / 3000000)), (17, (69671 / 3375000))]

def x7Wedge2D2K1G2 : ℕ → X7Evidence
  | 0 => x7Wedge2D2K1G2C0
  | 1 => x7Wedge2D2K1G2C0
  | 2 => x7Wedge2D2K1G2C0
  | 3 => x7Wedge2D2K1G2C1
  | 4 => x7Wedge2D2K1G2C2
  | 5 => x7Wedge2D2K1G2C3
  | 6 => x7Wedge2D2K1G2C4
  | 7 => x7Wedge2D2K1G2C5
  | 8 => x7Wedge2D2K1G2C6
  | 9 => x7Wedge2D2K1G2C7
  | 10 => x7Wedge2D2K1G2C8
  | 11 => x7Wedge2D2K1G2C9
  | _ => .floor []

def x7Wedge2D2K1G1C0 : X7Evidence := .floor [(0, (2924989 / 2618)), (1, (132978 / 119)), (2, (1 / 2)), (6, (1 / 2)), (10, (1 / 4))]

def x7Wedge2D2K1G1C1 : X7Evidence := .floor [(0, (309919 / 374)), (1, (14088 / 17)), (6, (1 / 2)), (11, (1 / 4))]

def x7Wedge2D2K1G1C2 : X7Evidence := .floor [(0, (62147 / 187)), (1, (11301 / 34)), (4, (1 / 6)), (6, (1 / 2)), (12, (1 / 6))]

def x7Wedge2D2K1G1C3 : X7Evidence := .floor [(0, (62963 / 748)), (1, (5727 / 68)), (4, (1 / 4)), (6, (1 / 2)), (13, (1 / 8))]

def x7Wedge2D2K1G1C4 : X7Evidence := .floor [(1, (2059745 / 3804328)), (3, (3413500 / 2265813)), (4, (15742447 / 90632520)), (13, (1 / 16)), (14, (4561187 / 45316260))]

def x7Wedge2D2K1G1C5 : X7Evidence := .floor [(0, (37099 / 299200)), (3, (1 / 2)), (4, (5132171 / 13500000)), (13, (267829 / 5400000)), (14, (69671 / 6750000))]

def x7Wedge2D2K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge2D2K1G1C0
  | 1 => x7Wedge2D2K1G1C0
  | 2 => x7Wedge2D2K1G1C0
  | 3 => x7Wedge2D2K1G1C1
  | 4 => x7Wedge2D2K1G1C1
  | 5 => x7Wedge2D2K1G1C2
  | 6 => x7Wedge2D2K1G1C2
  | 7 => x7Wedge2D2K1G1C3
  | 8 => x7Wedge2D2K1G1C3
  | 9 => x7Wedge2D2K1G1C4
  | 10 => x7Wedge2D2K1G1C4
  | 11 => x7Wedge2D2K1G1C5
  | _ => .floor []

def x7Wedge2D2K2G2C0 : X7Evidence := .floor [(0, (84375 / 416614)), (4, (9239 / 37874)), (6, (9545 / 37874)), (10, (153 / 75748))]

def x7Wedge2D2K2G2C1 : X7Evidence := .floor [(0, (110454813 / 550935352)), (3, (15300 / 6260629)), (4, (6077029 / 25042516)), (6, (6321829 / 25042516)), (11, (15300 / 6260629))]

def x7Wedge2D2K2G2C2 : X7Evidence := .floor [(0, (3904983 / 19785832)), (3, (15300 / 2473229)), (4, (2381429 / 9892916)), (6, (2503829 / 9892916)), (12, (7650 / 2473229))]

def x7Wedge2D2K2G2C3 : X7Evidence := .floor [(0, (61364439 / 319641256)), (3, (45900 / 3632287)), (4, (3448687 / 14529148)), (6, (3693487 / 14529148)), (13, (15300 / 3632287))]

def x7Wedge2D2K2G2C4 : X7Evidence := .floor [(0, (9204813 / 50998552)), (3, (15300 / 579529)), (4, (533629 / 2318116)), (6, (594829 / 2318116)), (14, (3825 / 579529))]

def x7Wedge2D2K2G2C5 : X7Evidence := .floor [(0, (1104813 / 7449112)), (3, (15300 / 84649)), (4, (75469 / 338596)), (6, (63229 / 338596)), (14, (765 / 84649))]

def x7Wedge2D2K2G2C6 : X7Evidence := .floor [(0, (1104813 / 7449112)), (3, (15300 / 84649)), (4, (75469 / 338596)), (6, (63229 / 338596)), (14, (765 / 84649))]

def x7Wedge2D2K2G2C7 : X7Evidence := .floor [(0, (1104813 / 7449112)), (3, (15300 / 84649)), (4, (75469 / 338596)), (6, (63229 / 338596)), (14, (765 / 84649))]

def x7Wedge2D2K2G2 : ℕ → X7Evidence
  | 0 => x7Wedge2D2K2G2C0
  | 1 => x7Wedge2D2K2G2C0
  | 2 => x7Wedge2D2K2G2C0
  | 3 => x7Wedge2D2K2G2C0
  | 4 => x7Wedge2D2K2G2C0
  | 5 => x7Wedge2D2K2G2C1
  | 6 => x7Wedge2D2K2G2C2
  | 7 => x7Wedge2D2K2G2C3
  | 8 => x7Wedge2D2K2G2C4
  | 9 => x7Wedge2D2K2G2C5
  | 10 => x7Wedge2D2K2G2C6
  | 11 => x7Wedge2D2K2G2C7
  | _ => .floor []

def x7Wedge2D2K2G1C0 : X7Evidence := .floor [(0, (84375 / 416614)), (4, (9239 / 37874)), (6, (9545 / 37874)), (10, (153 / 75748))]

def x7Wedge2D2K2G1C1 : X7Evidence := .floor [(0, (3904983 / 19785832)), (3, (15300 / 2473229)), (4, (2381429 / 9892916)), (6, (2503829 / 9892916)), (11, (7650 / 2473229))]

def x7Wedge2D2K2G1C2 : X7Evidence := .floor [(0, (9204813 / 50998552)), (3, (15300 / 579529)), (4, (533629 / 2318116)), (6, (594829 / 2318116)), (12, (3825 / 579529))]

def x7Wedge2D2K2G1C3 : X7Evidence := .floor [(0, (1104813 / 7449112)), (3, (15300 / 84649)), (4, (75469 / 338596)), (6, (63229 / 338596)), (12, (765 / 84649))]

def x7Wedge2D2K2G1C4 : X7Evidence := .floor [(0, (1104813 / 7449112)), (3, (15300 / 84649)), (4, (75469 / 338596)), (6, (63229 / 338596)), (12, (765 / 84649))]

def x7Wedge2D2K2G1 : ℕ → X7Evidence
  | 0 => x7Wedge2D2K2G1C0
  | 1 => x7Wedge2D2K2G1C0
  | 2 => x7Wedge2D2K2G1C0
  | 3 => x7Wedge2D2K2G1C0
  | 4 => x7Wedge2D2K2G1C0
  | 5 => x7Wedge2D2K2G1C1
  | 6 => x7Wedge2D2K2G1C1
  | 7 => x7Wedge2D2K2G1C2
  | 8 => x7Wedge2D2K2G1C2
  | 9 => x7Wedge2D2K2G1C3
  | 10 => x7Wedge2D2K2G1C3
  | 11 => x7Wedge2D2K2G1C4
  | _ => .floor []

def x7Wedge2D3K1G3C0 : X7Evidence := .floor [(0, (430949 / 561)), (1, (13057 / 17)), (6, (1 / 3)), (10, (1 / 6))]

def x7Wedge2D3K1G3C1 : X7Evidence := .floor [(0, (245324 / 561)), (1, (7432 / 17)), (4, (1 / 9)), (6, (1 / 3)), (11, (1 / 9))]

def x7Wedge2D3K1G3C2 : X7Evidence := .floor [(0, (305023 / 1122)), (1, (9239 / 34)), (4, (1 / 6)), (6, (1 / 3)), (12, (1 / 12))]

def x7Wedge2D3K1G3C3 : X7Evidence := .floor [(0, (96824 / 561)), (1, (2932 / 17)), (4, (1 / 5)), (6, (1 / 3)), (13, (1 / 15))]

def x7Wedge2D3K1G3C4 : X7Evidence := .floor [(0, (59699 / 561)), (1, (1807 / 17)), (4, (2 / 9)), (6, (1 / 3)), (14, (1 / 18))]

def x7Wedge2D3K1G3C5 : X7Evidence := .floor [(0, (232268 / 3927)), (1, (7024 / 119)), (4, (5 / 21)), (6, (1 / 3)), (15, (1 / 21))]

def x7Wedge2D3K1G3C6 : X7Evidence := .floor [(1, (175495 / 2185078)), (3, (138982000 / 171785691)), (4, (69573607 / 343571382)), (15, (1 / 21)), (16, (12229103 / 687142764))]

def x7Wedge2D3K1G3C7 : X7Evidence := .floor [(0, (1033 / 74800)), (3, (2 / 3)), (4, (830057 / 3375000)), (15, (13693 / 843750)), (16, (185399 / 6750000))]

def x7Wedge2D3K1G3C8 : X7Evidence := .floor [(0, (1033 / 74800)), (3, (2 / 3)), (4, (830057 / 3375000)), (15, (13693 / 843750)), (16, (185399 / 6750000))]

def x7Wedge2D3K1G3C9 : X7Evidence := .floor [(0, (1033 / 74800)), (3, (2 / 3)), (4, (830057 / 3375000)), (15, (13693 / 843750)), (16, (185399 / 6750000))]

def x7Wedge2D3K1G3 : ℕ → X7Evidence
  | 0 => x7Wedge2D3K1G3C0
  | 1 => x7Wedge2D3K1G3C0
  | 2 => x7Wedge2D3K1G3C0
  | 3 => x7Wedge2D3K1G3C1
  | 4 => x7Wedge2D3K1G3C2
  | 5 => x7Wedge2D3K1G3C3
  | 6 => x7Wedge2D3K1G3C4
  | 7 => x7Wedge2D3K1G3C5
  | 8 => x7Wedge2D3K1G3C6
  | 9 => x7Wedge2D3K1G3C7
  | 10 => x7Wedge2D3K1G3C8
  | 11 => x7Wedge2D3K1G3C9
  | _ => .floor []

def x7Wedge2D3K1G1C0 : X7Evidence := .floor [(0, (245324 / 561)), (1, (7432 / 17)), (4, (1 / 9)), (6, (1 / 3)), (10, (1 / 9))]

def x7Wedge2D3K1G1C1 : X7Evidence := .floor [(0, (59699 / 561)), (1, (1807 / 17)), (4, (2 / 9)), (6, (1 / 3)), (11, (1 / 18))]

def x7Wedge2D3K1G1C2 : X7Evidence := .floor [(0, (181838 / 2044119)), (3, (27200 / 557487)), (4, (1246403 / 5017383)), (6, (1 / 3)), (12, (213029 / 5017383))]

def x7Wedge2D3K1G1C3 : X7Evidence := .floor [(0, (2091137 / 10619114)), (3, (156400 / 1448061)), (4, (3918125 / 13032549)), (6, (89886 / 482687)), (12, (213029 / 13032549))]

def x7Wedge2D3K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge2D3K1G1C0
  | 1 => x7Wedge2D3K1G1C0
  | 2 => x7Wedge2D3K1G1C0
  | 3 => x7Wedge2D3K1G1C0
  | 4 => x7Wedge2D3K1G1C1
  | 5 => x7Wedge2D3K1G1C1
  | 6 => x7Wedge2D3K1G1C1
  | 7 => x7Wedge2D3K1G1C2
  | 8 => x7Wedge2D3K1G1C2
  | 9 => x7Wedge2D3K1G1C2
  | 10 => x7Wedge2D3K1G1C3
  | 11 => x7Wedge2D3K1G1C3
  | _ => .floor []

def x7Wedge2D4K1G4C0 : X7Evidence := .floor [(0, (1196973 / 5905592)), (3, (1700 / 603981)), (4, (597181 / 2415924)), (6, (1 / 4)), (10, (850 / 603981))]

def x7Wedge2D4K1G4C1 : X7Evidence := .floor [(0, (6272757 / 31150328)), (3, (1700 / 353981)), (4, (1048343 / 4247772)), (6, (1 / 4)), (11, (1700 / 1061943))]

def x7Wedge2D4K1G4C2 : X7Evidence := .floor [(0, (1340919 / 6716776)), (3, (1700 / 228981)), (4, (225581 / 915924)), (6, (1 / 4)), (12, (425 / 228981))]

def x7Wedge2D4K1G4C3 : X7Evidence := .floor [(0, (32997 / 167288)), (3, (1700 / 153981)), (4, (151261 / 615924)), (6, (1 / 4)), (13, (340 / 153981))]

def x7Wedge2D4K1G4C4 : X7Evidence := .floor [(0, (1772757 / 9150328)), (3, (1700 / 103981)), (4, (305143 / 1247772)), (6, (1 / 4)), (14, (850 / 311943))]

def x7Wedge2D4K1G4C5 : X7Evidence := .floor [(0, (2636433 / 14017432)), (3, (11900 / 477867)), (4, (464267 / 1911468)), (6, (1 / 4)), (15, (1700 / 477867))]

def x7Wedge2D4K1G4C6 : X7Evidence := .floor [(1, (779585 / 17480624)), (3, (129700750 / 171785691)), (4, (487370333 / 2748571056)), (15, (1 / 28)), (16, (3445927 / 5497142112))]

def x7Wedge2D4K1G4C7 : X7Evidence := .floor [(1, (24703 / 598400)), (3, (3 / 4)), (4, (318706561 / 1782000000)), (15, (15418439 / 445500000)), (16, (3445927 / 3564000000))]

def x7Wedge2D4K1G4C8 : X7Evidence := .floor [(1, (24703 / 598400)), (3, (3 / 4)), (4, (318706561 / 1782000000)), (15, (15418439 / 445500000)), (16, (3445927 / 3564000000))]

def x7Wedge2D4K1G4C9 : X7Evidence := .floor [(1, (24703 / 598400)), (3, (3 / 4)), (4, (318706561 / 1782000000)), (15, (15418439 / 445500000)), (16, (3445927 / 3564000000))]

def x7Wedge2D4K1G4 : ℕ → X7Evidence
  | 0 => x7Wedge2D4K1G4C0
  | 1 => x7Wedge2D4K1G4C0
  | 2 => x7Wedge2D4K1G4C0
  | 3 => x7Wedge2D4K1G4C1
  | 4 => x7Wedge2D4K1G4C2
  | 5 => x7Wedge2D4K1G4C3
  | 6 => x7Wedge2D4K1G4C4
  | 7 => x7Wedge2D4K1G4C5
  | 8 => x7Wedge2D4K1G4C6
  | 9 => x7Wedge2D4K1G4C7
  | 10 => x7Wedge2D4K1G4C8
  | 11 => x7Wedge2D4K1G4C9
  | _ => .floor []

def x7Wedge2D4K1G1C0 : X7Evidence := .floor [(0, (1340919 / 6716776)), (3, (1700 / 228981)), (4, (225581 / 915924)), (6, (1 / 4)), (10, (425 / 228981))]

def x7Wedge2D4K1G1C1 : X7Evidence := .floor [(0, (6543 / 36872)), (3, (1700 / 41481)), (4, (39781 / 165924)), (6, (1 / 4)), (11, (425 / 82962))]

def x7Wedge2D4K1G1C2 : X7Evidence := .floor [(0, (3989439 / 25976456)), (3, (45900 / 295187)), (4, (279887 / 1180748)), (6, (233987 / 1180748)), (11, (3825 / 590374))]

def x7Wedge2D4K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge2D4K1G1C0
  | 1 => x7Wedge2D4K1G1C0
  | 2 => x7Wedge2D4K1G1C0
  | 3 => x7Wedge2D4K1G1C0
  | 4 => x7Wedge2D4K1G1C0
  | 5 => x7Wedge2D4K1G1C1
  | 6 => x7Wedge2D4K1G1C1
  | 7 => x7Wedge2D4K1G1C1
  | 8 => x7Wedge2D4K1G1C1
  | 9 => x7Wedge2D4K1G1C2
  | 10 => x7Wedge2D4K1G1C2
  | 11 => x7Wedge2D4K1G1C2
  | _ => .floor []

def x7Wedge2D4K1G2C0 : X7Evidence := .floor [(0, (1196973 / 5905592)), (3, (1700 / 603981)), (4, (597181 / 2415924)), (6, (1 / 4)), (10, (850 / 603981))]

def x7Wedge2D4K1G2C1 : X7Evidence := .floor [(0, (1340919 / 6716776)), (3, (1700 / 228981)), (4, (225581 / 915924)), (6, (1 / 4)), (11, (425 / 228981))]

def x7Wedge2D4K1G2C2 : X7Evidence := .floor [(0, (1772757 / 9150328)), (3, (1700 / 103981)), (4, (305143 / 1247772)), (6, (1 / 4)), (12, (850 / 311943))]

def x7Wedge2D4K1G2C3 : X7Evidence := .floor [(0, (6543 / 36872)), (3, (1700 / 41481)), (4, (39781 / 165924)), (6, (1 / 4)), (13, (425 / 82962))]

def x7Wedge2D4K1G2C4 : X7Evidence := .floor [(0, (3989439 / 25976456)), (3, (45900 / 295187)), (4, (279887 / 1180748)), (6, (233987 / 1180748)), (13, (3825 / 590374))]

def x7Wedge2D4K1G2C5 : X7Evidence := .floor [(0, (3989439 / 25976456)), (3, (45900 / 295187)), (4, (279887 / 1180748)), (6, (233987 / 1180748)), (13, (3825 / 590374))]

def x7Wedge2D4K1G2 : ℕ → X7Evidence
  | 0 => x7Wedge2D4K1G2C0
  | 1 => x7Wedge2D4K1G2C0
  | 2 => x7Wedge2D4K1G2C0
  | 3 => x7Wedge2D4K1G2C1
  | 4 => x7Wedge2D4K1G2C1
  | 5 => x7Wedge2D4K1G2C2
  | 6 => x7Wedge2D4K1G2C2
  | 7 => x7Wedge2D4K1G2C3
  | 8 => x7Wedge2D4K1G2C3
  | 9 => x7Wedge2D4K1G2C4
  | 10 => x7Wedge2D4K1G2C4
  | 11 => x7Wedge2D4K1G2C5
  | _ => .floor []

def x7Wedge2D5K1G5C0 : X7Evidence := .floor [(0, (6073013 / 748000)), (1, (271887 / 34000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge2D5K1G5C1 : X7Evidence := .floor [(0, (6073013 / 748000)), (1, (271887 / 34000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge2D5K1G5C2 : X7Evidence := .floor [(0, (6073013 / 748000)), (1, (271887 / 34000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge2D5K1G5C3 : X7Evidence := .floor [(0, (6073013 / 748000)), (1, (271887 / 34000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge2D5K1G5C4 : X7Evidence := .floor [(0, (6073013 / 748000)), (1, (271887 / 34000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge2D5K1G5C5 : X7Evidence := .floor [(0, (6073013 / 748000)), (1, (271887 / 34000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge2D5K1G5C6 : X7Evidence := .floor [(0, (6073013 / 748000)), (1, (271887 / 34000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge2D5K1G5C7 : X7Evidence := .floor [(0, (6073013 / 748000)), (1, (271887 / 34000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge2D5K1G5C8 : X7Evidence := .floor [(0, (6073013 / 748000)), (1, (271887 / 34000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge2D5K1G5C9 : X7Evidence := .floor [(0, (6073013 / 748000)), (1, (271887 / 34000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge2D5K1G5 : ℕ → X7Evidence
  | 0 => x7Wedge2D5K1G5C0
  | 1 => x7Wedge2D5K1G5C0
  | 2 => x7Wedge2D5K1G5C0
  | 3 => x7Wedge2D5K1G5C1
  | 4 => x7Wedge2D5K1G5C2
  | 5 => x7Wedge2D5K1G5C3
  | 6 => x7Wedge2D5K1G5C4
  | 7 => x7Wedge2D5K1G5C5
  | 8 => x7Wedge2D5K1G5C6
  | 9 => x7Wedge2D5K1G5C7
  | 10 => x7Wedge2D5K1G5C8
  | 11 => x7Wedge2D5K1G5C9
  | _ => .floor []

def x7Wedge2D5K1G1C0 : X7Evidence := .floor [(0, (6073013 / 748000)), (1, (271887 / 34000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge2D5K1G1C1 : X7Evidence := .floor [(0, (6073013 / 748000)), (1, (271887 / 34000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge2D5K1G1C2 : X7Evidence := .floor [(0, (6073013 / 748000)), (1, (271887 / 34000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge2D5K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge2D5K1G1C0
  | 1 => x7Wedge2D5K1G1C0
  | 2 => x7Wedge2D5K1G1C0
  | 3 => x7Wedge2D5K1G1C0
  | 4 => x7Wedge2D5K1G1C0
  | 5 => x7Wedge2D5K1G1C0
  | 6 => x7Wedge2D5K1G1C1
  | 7 => x7Wedge2D5K1G1C1
  | 8 => x7Wedge2D5K1G1C1
  | 9 => x7Wedge2D5K1G1C1
  | 10 => x7Wedge2D5K1G1C1
  | 11 => x7Wedge2D5K1G1C2
  | _ => .floor []

def x7Wedge2Cases : X7Type → ℕ → X7Evidence
  | ⟨1, 1, 0⟩ => x7Wedge2D1K1G1
  | ⟨1, 2, 0⟩ => x7Wedge2D1K2G1
  | ⟨1, 3, 0⟩ => x7Wedge2D1K3G1
  | ⟨1, 4, 0⟩ => x7Wedge2D1K4G1
  | ⟨1, 5, 0⟩ => x7Wedge2D1K5G1
  | ⟨2, 1, 0⟩ => x7Wedge2D2K1G2
  | ⟨2, 1, 1⟩ => x7Wedge2D2K1G1
  | ⟨2, 2, 0⟩ => x7Wedge2D2K2G2
  | ⟨2, 2, 1⟩ => x7Wedge2D2K2G1
  | ⟨3, 1, 0⟩ => x7Wedge2D3K1G3
  | ⟨3, 1, 1⟩ => x7Wedge2D3K1G1
  | ⟨3, 1, 2⟩ => x7Wedge2D3K1G1
  | ⟨4, 1, 0⟩ => x7Wedge2D4K1G4
  | ⟨4, 1, 1⟩ => x7Wedge2D4K1G1
  | ⟨4, 1, 2⟩ => x7Wedge2D4K1G2
  | ⟨4, 1, 3⟩ => x7Wedge2D4K1G1
  | ⟨5, 1, 0⟩ => x7Wedge2D5K1G5
  | ⟨5, 1, 1⟩ => x7Wedge2D5K1G1
  | ⟨5, 1, 2⟩ => x7Wedge2D5K1G1
  | ⟨5, 1, 3⟩ => x7Wedge2D5K1G1
  | ⟨5, 1, 4⟩ => x7Wedge2D5K1G1
  | _ => fun _ => .floor []

theorem x7Wedge2Cases_ok : ∀ ty ∈ x7Types, ∀ q ≤ 11,
    (x7Wedge2Cases ty q).ok x7Wedge2Cell ty q = true := by
  intro ty hty q hq
  simp only [x7Types, List.mem_cons, List.not_mem_nil, or_false] at hty
  rcases hty with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> interval_cases q <;> decide +kernel

def x7Wedge2Strip : X7Strip x7Types := ⟨x7Wedge2Cell, x7Wedge2Cases, x7Wedge2Cases_ok⟩

end Erdos361.Certificates.Row24Signed
