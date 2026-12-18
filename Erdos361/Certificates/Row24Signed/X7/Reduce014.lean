module

public import Erdos361.Certificates.Row24Signed.X7Checker
import Mathlib.Tactic.IntervalCases

/-! # Donor cuts for the lower packing reduction -/

@[expose] public section

namespace Erdos361.Certificates.Row24Signed

def x7Reduce14Cell : Cell := ⟨(30801 / 70000), (2641 / 6000), (18 / 77), (-24 / 77), (-10081987 / 32000000), (609 / 640), 0⟩

def x7Reduce14D1K2G1C0 : X7Evidence := .floor [(1, (9000 / 23513)), (2, 1), (4, (9949 / 23513)), (6, (12359 / 23513)), (10, (1205 / 47026))]

def x7Reduce14D1K2G1C1 : X7Evidence := .floor [(0, (39605 / 96)), (1, (1017691 / 2464)), (2, (5 / 6)), (6, (2 / 3)), (11, (1 / 6))]

def x7Reduce14D1K2G1C2 : X7Evidence := .floor [(0, (29465 / 96)), (1, (757303 / 2464)), (2, (2 / 3)), (6, (2 / 3)), (12, (1 / 6))]

def x7Reduce14D1K2G1C3 : X7Evidence := .floor [(0, (19325 / 96)), (1, (496915 / 2464)), (2, (1 / 2)), (6, (2 / 3)), (13, (1 / 6))]

def x7Reduce14D1K2G1C4 : X7Evidence := .floor [(0, (9185 / 96)), (1, (236527 / 2464)), (2, (1 / 3)), (6, (2 / 3)), (14, (1 / 6))]

def x7Reduce14D1K2G1C5 : X7Evidence := .floor [(1, (8828745 / 3297536)), (3, (23125 / 7026)), (5, (3266 / 3513)), (14, (701 / 3513)), (15, (3035 / 7026))]

def x7Reduce14D1K2G1C6 : X7Evidence := .floor [(0, (143505 / 3626656)), (3, (30099500 / 69019797)), (4, (7092901 / 23006599)), (14, (1546579 / 138039594)), (15, (519587 / 9859971))]

def x7Reduce14D1K2G1C7 : X7Evidence := .floor [(0, (143505 / 3626656)), (3, (30099500 / 69019797)), (4, (7092901 / 23006599)), (14, (1546579 / 138039594)), (15, (519587 / 9859971))]

def x7Reduce14D1K2G1 : ℕ → X7Evidence
  | 0 => x7Reduce14D1K2G1C0
  | 1 => x7Reduce14D1K2G1C0
  | 2 => x7Reduce14D1K2G1C0
  | 3 => x7Reduce14D1K2G1C0
  | 4 => x7Reduce14D1K2G1C0
  | 5 => x7Reduce14D1K2G1C1
  | 6 => x7Reduce14D1K2G1C2
  | 7 => x7Reduce14D1K2G1C3
  | 8 => x7Reduce14D1K2G1C4
  | 9 => x7Reduce14D1K2G1C5
  | 10 => x7Reduce14D1K2G1C6
  | 11 => x7Reduce14D1K2G1C7
  | _ => .floor []

def x7Reduce14D1K5G1C0 : X7Evidence := .floor [(0, (2471 / 1000)), (1, (423591 / 176000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce14D1K5G1C1 : X7Evidence := .floor [(0, (2471 / 1000)), (1, (423591 / 176000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce14D1K5G1 : ℕ → X7Evidence
  | 0 => x7Reduce14D1K5G1C0
  | 1 => x7Reduce14D1K5G1C0
  | 2 => x7Reduce14D1K5G1C0
  | 3 => x7Reduce14D1K5G1C0
  | 4 => x7Reduce14D1K5G1C0
  | 5 => x7Reduce14D1K5G1C0
  | 6 => x7Reduce14D1K5G1C0
  | 7 => x7Reduce14D1K5G1C0
  | 8 => x7Reduce14D1K5G1C0
  | 9 => x7Reduce14D1K5G1C0
  | 10 => x7Reduce14D1K5G1C0
  | 11 => x7Reduce14D1K5G1C1
  | _ => .floor []

def x7Reduce14D2K1G2C0 : X7Evidence := .floor [(0, (78695 / 64)), (1, (6060507 / 4928)), (2, (1 / 2)), (6, (1 / 2)), (10, (1 / 4))]

def x7Reduce14D2K1G2C1 : X7Evidence := .floor [(0, (68555 / 64)), (1, (5279343 / 4928)), (2, (1 / 4)), (6, (1 / 2)), (11, (1 / 4))]

def x7Reduce14D2K1G2C2 : X7Evidence := .floor [(0, (58415 / 64)), (1, (642597 / 704)), (6, (1 / 2)), (12, (1 / 4))]

def x7Reduce14D2K1G2C3 : X7Evidence := .floor [(0, (37415 / 64)), (1, (411597 / 704)), (4, (1 / 10)), (6, (1 / 2)), (13, (1 / 5))]

def x7Reduce14D2K1G2C4 : X7Evidence := .floor [(0, (23415 / 64)), (1, (257597 / 704)), (4, (1 / 6)), (6, (1 / 2)), (14, (1 / 6))]

def x7Reduce14D2K1G2C5 : X7Evidence := .floor [(0, (13415 / 64)), (1, (147597 / 704)), (4, (3 / 14)), (6, (1 / 2)), (15, (1 / 7))]

def x7Reduce14D2K1G2C6 : X7Evidence := .floor [(0, (5915 / 64)), (1, (65097 / 704)), (4, (1 / 4)), (6, (1 / 2)), (16, (1 / 8))]

def x7Reduce14D2K1G2C7 : X7Evidence := .floor [(1, (507655 / 725384)), (3, (10000 / 8243)), (4, (42835 / 197832)), (16, (1 / 16)), (17, (3919 / 49458))]

def x7Reduce14D2K1G2C8 : X7Evidence := .floor [(1, (299 / 14080)), (3, (1 / 2)), (4, (18068 / 46875)), (16, (967 / 62500)), (17, (3919 / 93750))]

def x7Reduce14D2K1G2C9 : X7Evidence := .floor [(1, (299 / 14080)), (3, (1 / 2)), (4, (18068 / 46875)), (16, (967 / 62500)), (17, (3919 / 93750))]

def x7Reduce14D2K1G2 : ℕ → X7Evidence
  | 0 => x7Reduce14D2K1G2C0
  | 1 => x7Reduce14D2K1G2C0
  | 2 => x7Reduce14D2K1G2C0
  | 3 => x7Reduce14D2K1G2C1
  | 4 => x7Reduce14D2K1G2C2
  | 5 => x7Reduce14D2K1G2C3
  | 6 => x7Reduce14D2K1G2C4
  | 7 => x7Reduce14D2K1G2C5
  | 8 => x7Reduce14D2K1G2C6
  | 9 => x7Reduce14D2K1G2C7
  | 10 => x7Reduce14D2K1G2C8
  | 11 => x7Reduce14D2K1G2C9
  | _ => .floor []

def x7Reduce14D2K1G1C0 : X7Evidence := .floor [(0, (78695 / 64)), (1, (6060507 / 4928)), (2, (1 / 2)), (6, (1 / 2)), (10, (1 / 4))]

def x7Reduce14D2K1G1C1 : X7Evidence := .floor [(0, (58415 / 64)), (1, (642597 / 704)), (6, (1 / 2)), (11, (1 / 4))]

def x7Reduce14D2K1G1C2 : X7Evidence := .floor [(0, (23415 / 64)), (1, (257597 / 704)), (4, (1 / 6)), (6, (1 / 2)), (12, (1 / 6))]

def x7Reduce14D2K1G1C3 : X7Evidence := .floor [(0, (5915 / 64)), (1, (65097 / 704)), (4, (1 / 4)), (6, (1 / 2)), (13, (1 / 8))]

def x7Reduce14D2K1G1C4 : X7Evidence := .shell [(0, (89719 / 1600)), (1, (726267 / 12800)), (3, (7 / 4))] [[(1, (9259 / 28160)), (3, (1 / 4))], [(0, (45956267 / 26899008)), (3, (976850 / 420297)), (4, (6031943 / 1681188)), (5, (988379 / 1681188)), (7, (7417561 / 840594))], [(1, (18475 / 5632)), (3, (5 / 4)), (5, 1), (6, 1)], [(1, (3000 / 5819)), (2, (147 / 1058)), (4, (2814 / 529)), (5, (2285 / 529)), (7, (720 / 529))]]

def x7Reduce14D2K1G1C5 : X7Evidence := .floor [(1, (299 / 14080)), (3, (1 / 2)), (4, (18068 / 46875)), (13, (341 / 9375)), (14, (3919 / 187500))]

def x7Reduce14D2K1G1 : ℕ → X7Evidence
  | 0 => x7Reduce14D2K1G1C0
  | 1 => x7Reduce14D2K1G1C0
  | 2 => x7Reduce14D2K1G1C0
  | 3 => x7Reduce14D2K1G1C1
  | 4 => x7Reduce14D2K1G1C1
  | 5 => x7Reduce14D2K1G1C2
  | 6 => x7Reduce14D2K1G1C2
  | 7 => x7Reduce14D2K1G1C3
  | 8 => x7Reduce14D2K1G1C3
  | 9 => x7Reduce14D2K1G1C4
  | 10 => x7Reduce14D2K1G1C4
  | 11 => x7Reduce14D2K1G1C5
  | _ => .floor []

def x7Reduce14D2K2G2C0 : X7Evidence := .floor [(0, (87500 / 431189)), (4, (105704 / 431189)), (6, (108495 / 431189)), (10, (2791 / 1724756))]

def x7Reduce14D2K2G2C1 : X7Evidence := .floor [(0, (902565181 / 4497753216)), (3, (69775 / 35138697)), (4, (11433799 / 46851596)), (6, (35417797 / 140554788)), (11, (69775 / 35138697))]

def x7Reduce14D2K2G2C2 : X7Evidence := .floor [(0, (342565181 / 1738143616)), (3, (69775 / 13579247)), (4, (13160597 / 54316988)), (6, (13718797 / 54316988)), (12, (69775 / 27158494))]

def x7Reduce14D2K2G2C3 : X7Evidence := .floor [(0, (467695543 / 2454821248)), (3, (209325 / 19178291)), (4, (18340991 / 76713164)), (6, (19457391 / 76713164)), (13, (69775 / 19178291))]

def x7Reduce14D2K2G2C4 : X7Evidence := .floor [(0, (62565181 / 358338816)), (3, (69775 / 2799522)), (4, (863399 / 3732696)), (6, (2869297 / 11198088)), (14, (69775 / 11198088))]

def x7Reduce14D2K2G2C5 : X7Evidence := .floor [(1, (7128215 / 20548352)), (3, (36875 / 43782)), (4, (635 / 7297)), (14, (3331 / 87564)), (15, (713 / 43782))]

def x7Reduce14D2K2G2C6 : X7Evidence := .floor [(1, (2456985 / 10878208)), (3, (480625 / 672162)), (4, (32517 / 224054)), (14, (39863 / 1344324)), (15, (3565 / 672162))]

def x7Reduce14D2K2G2C7 : X7Evidence := .floor [(1, (2456985 / 10878208)), (3, (480625 / 672162)), (4, (32517 / 224054)), (14, (39863 / 1344324)), (15, (3565 / 672162))]

def x7Reduce14D2K2G2 : ℕ → X7Evidence
  | 0 => x7Reduce14D2K2G2C0
  | 1 => x7Reduce14D2K2G2C0
  | 2 => x7Reduce14D2K2G2C0
  | 3 => x7Reduce14D2K2G2C0
  | 4 => x7Reduce14D2K2G2C0
  | 5 => x7Reduce14D2K2G2C1
  | 6 => x7Reduce14D2K2G2C2
  | 7 => x7Reduce14D2K2G2C3
  | 8 => x7Reduce14D2K2G2C4
  | 9 => x7Reduce14D2K2G2C5
  | 10 => x7Reduce14D2K2G2C6
  | 11 => x7Reduce14D2K2G2C7
  | _ => .floor []

def x7Reduce14D2K2G1C0 : X7Evidence := .floor [(0, (87500 / 431189)), (4, (105704 / 431189)), (6, (108495 / 431189)), (10, (2791 / 1724756))]

def x7Reduce14D2K2G1C1 : X7Evidence := .floor [(0, (342565181 / 1738143616)), (3, (69775 / 13579247)), (4, (13160597 / 54316988)), (6, (13718797 / 54316988)), (11, (69775 / 27158494))]

def x7Reduce14D2K2G1C2 : X7Evidence := .floor [(0, (62565181 / 358338816)), (3, (69775 / 2799522)), (4, (863399 / 3732696)), (6, (2869297 / 11198088)), (12, (69775 / 11198088))]

def x7Reduce14D2K2G1C3 : X7Evidence := .shell [(0, (89719 / 1600)), (1, (726267 / 12800)), (3, (7 / 4))] [[(1, (9259 / 28160)), (3, (1 / 4))], [(0, (45956267 / 26899008)), (3, (976850 / 420297)), (4, (7713131 / 1681188)), (5, (6031943 / 1681188)), (7, (7417561 / 840594))], [(1, (10500 / 10021)), (2, (1029 / 3644)), (5, (698 / 911)), (6, (2946 / 911)), (7, (6744 / 911))], [(1, (3000 / 5819)), (2, (147 / 1058)), (4, (1227 / 529)), (5, (2814 / 529)), (7, (720 / 529))]]

def x7Reduce14D2K2G1C4 : X7Evidence := .floor [(1, (2456985 / 10878208)), (3, (480625 / 672162)), (4, (32517 / 224054)), (12, (3619 / 112027)), (13, (3565 / 1344324))]

def x7Reduce14D2K2G1 : ℕ → X7Evidence
  | 0 => x7Reduce14D2K2G1C0
  | 1 => x7Reduce14D2K2G1C0
  | 2 => x7Reduce14D2K2G1C0
  | 3 => x7Reduce14D2K2G1C0
  | 4 => x7Reduce14D2K2G1C0
  | 5 => x7Reduce14D2K2G1C1
  | 6 => x7Reduce14D2K2G1C1
  | 7 => x7Reduce14D2K2G1C2
  | 8 => x7Reduce14D2K2G1C2
  | 9 => x7Reduce14D2K2G1C3
  | 10 => x7Reduce14D2K2G1C3
  | 11 => x7Reduce14D2K2G1C4
  | _ => .floor []

def x7Reduce14D3K1G3C0 : X7Evidence := .floor [(0, (20335 / 24)), (1, (74551 / 88)), (6, (1 / 3)), (10, (1 / 6))]

def x7Reduce14D3K1G3C1 : X7Evidence := .floor [(0, (11585 / 24)), (1, (127403 / 264)), (4, (1 / 9)), (6, (1 / 3)), (11, (1 / 9))]

def x7Reduce14D3K1G3C2 : X7Evidence := .floor [(0, (3605 / 12)), (1, (13213 / 44)), (4, (1 / 6)), (6, (1 / 3)), (12, (1 / 12))]

def x7Reduce14D3K1G3C3 : X7Evidence := .floor [(0, (4585 / 24)), (1, (16801 / 88)), (4, (1 / 5)), (6, (1 / 3)), (13, (1 / 15))]

def x7Reduce14D3K1G3C4 : X7Evidence := .floor [(0, (945 / 8)), (1, (31153 / 264)), (4, (2 / 9)), (6, (1 / 3)), (14, (1 / 18))]

def x7Reduce14D3K1G3C5 : X7Evidence := .floor [(0, (1585 / 24)), (1, (5801 / 88)), (4, (5 / 21)), (6, (1 / 3)), (15, (1 / 21))]

def x7Reduce14D3K1G3C6 : X7Evidence := .floor [(0, (1295 / 48)), (1, (4727 / 176)), (4, (1 / 4)), (6, (1 / 3)), (16, (1 / 24))]

def x7Reduce14D3K1G3C7 : X7Evidence := .floor [(1, (9266835 / 23212288)), (3, (44375 / 49458)), (4, (19661 / 98916)), (16, (1 / 24)), (17, (1267 / 49458))]

def x7Reduce14D3K1G3C8 : X7Evidence := .floor [(1, (633 / 3520)), (3, (2 / 3)), (4, (95017 / 375000)), (16, (19847 / 750000)), (17, (1267 / 93750))]

def x7Reduce14D3K1G3C9 : X7Evidence := .floor [(1, (633 / 3520)), (3, (2 / 3)), (4, (95017 / 375000)), (16, (19847 / 750000)), (17, (1267 / 93750))]

def x7Reduce14D3K1G3 : ℕ → X7Evidence
  | 0 => x7Reduce14D3K1G3C0
  | 1 => x7Reduce14D3K1G3C0
  | 2 => x7Reduce14D3K1G3C0
  | 3 => x7Reduce14D3K1G3C1
  | 4 => x7Reduce14D3K1G3C2
  | 5 => x7Reduce14D3K1G3C3
  | 6 => x7Reduce14D3K1G3C4
  | 7 => x7Reduce14D3K1G3C5
  | 8 => x7Reduce14D3K1G3C6
  | 9 => x7Reduce14D3K1G3C7
  | 10 => x7Reduce14D3K1G3C8
  | 11 => x7Reduce14D3K1G3C9
  | _ => .floor []

def x7Reduce14D3K1G1C0 : X7Evidence := .floor [(0, (11585 / 24)), (1, (127403 / 264)), (4, (1 / 9)), (6, (1 / 3)), (10, (1 / 9))]

def x7Reduce14D3K1G1C1 : X7Evidence := .floor [(0, (945 / 8)), (1, (31153 / 264)), (4, (2 / 9)), (6, (1 / 3)), (11, (1 / 18))]

def x7Reduce14D3K1G1C2 : X7Evidence := .floor [(0, (937883 / 17753736)), (3, (1116400 / 15534519)), (4, (1259793 / 5178173)), (6, (1 / 3)), (12, (699397 / 15534519))]

def x7Reduce14D3K1G1C3 : X7Evidence := .floor [(0, (150999163 / 1196584224)), (3, (6419300 / 37393257)), (4, (11065625 / 37393257)), (6, (6169846 / 37393257)), (12, (699397 / 37393257))]

def x7Reduce14D3K1G1 : ℕ → X7Evidence
  | 0 => x7Reduce14D3K1G1C0
  | 1 => x7Reduce14D3K1G1C0
  | 2 => x7Reduce14D3K1G1C0
  | 3 => x7Reduce14D3K1G1C0
  | 4 => x7Reduce14D3K1G1C1
  | 5 => x7Reduce14D3K1G1C1
  | 6 => x7Reduce14D3K1G1C1
  | 7 => x7Reduce14D3K1G1C2
  | 8 => x7Reduce14D3K1G1C2
  | 9 => x7Reduce14D3K1G1C2
  | 10 => x7Reduce14D3K1G1C3
  | 11 => x7Reduce14D3K1G1C3
  | _ => .floor []

def x7Reduce14D4K1G4C0 : X7Evidence := .floor [(0, (112937883 / 558076288)), (3, (69775 / 30519797)), (4, (30240697 / 122079188)), (6, (1 / 4)), (10, (69775 / 61039594))]

def x7Reduce14D4K1G4C1 : X7Evidence := .floor [(0, (194813649 / 970228864)), (3, (209325 / 53059391)), (4, (52501191 / 212237564)), (6, (1 / 4)), (11, (69775 / 53059391))]

def x7Reduce14D4K1G4C2 : X7Evidence := .floor [(0, (13645961 / 68692096)), (3, (69775 / 11269797)), (4, (11130247 / 45079188)), (6, (1 / 4)), (12, (69775 / 45079188))]

def x7Reduce14D4K1G4C3 : X7Evidence := .floor [(0, (26537883 / 135676288)), (3, (69775 / 7419797)), (4, (7308157 / 29679188)), (6, (1 / 4)), (13, (13955 / 7419797))]

def x7Reduce14D4K1G4C4 : X7Evidence := .floor [(0, (50813649 / 266228864)), (3, (209325 / 14559391)), (4, (14280291 / 58237564)), (6, (1 / 4)), (14, (69775 / 29118782))]

def x7Reduce14D4K1G4C5 : X7Evidence := .floor [(0, (23521727 / 128844672)), (3, (69775 / 3019797)), (4, (20580379 / 84554316)), (6, (1 / 4)), (15, (69775 / 21138579))]

def x7Reduce14D4K1G4C6 : X7Evidence := .floor [(0, (4937883 / 30076288)), (3, (69775 / 1644797)), (4, (787511 / 3289594)), (6, (1 / 4)), (16, (69775 / 13158376))]

def x7Reduce14D4K1G4C7 : X7Evidence := .floor [(1, (3559053 / 16113152)), (3, (7875 / 11444)), (4, (8819 / 45776)), (6, (59 / 2861)), (16, (2625 / 91552))]

def x7Reduce14D4K1G4C8 : X7Evidence := .floor [(1, (3559053 / 16113152)), (3, (7875 / 11444)), (4, (8819 / 45776)), (6, (59 / 2861)), (16, (2625 / 91552))]

def x7Reduce14D4K1G4C9 : X7Evidence := .floor [(1, (3559053 / 16113152)), (3, (7875 / 11444)), (4, (8819 / 45776)), (6, (59 / 2861)), (16, (2625 / 91552))]

def x7Reduce14D4K1G4 : ℕ → X7Evidence
  | 0 => x7Reduce14D4K1G4C0
  | 1 => x7Reduce14D4K1G4C0
  | 2 => x7Reduce14D4K1G4C0
  | 3 => x7Reduce14D4K1G4C1
  | 4 => x7Reduce14D4K1G4C2
  | 5 => x7Reduce14D4K1G4C3
  | 6 => x7Reduce14D4K1G4C4
  | 7 => x7Reduce14D4K1G4C5
  | 8 => x7Reduce14D4K1G4C6
  | 9 => x7Reduce14D4K1G4C7
  | 10 => x7Reduce14D4K1G4C8
  | 11 => x7Reduce14D4K1G4C9
  | _ => .floor []

def x7Reduce14D5K1G5C0 : X7Evidence := .floor [(0, (2471 / 1000)), (1, (423591 / 176000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce14D5K1G5C1 : X7Evidence := .floor [(0, (2471 / 1000)), (1, (423591 / 176000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce14D5K1G5C2 : X7Evidence := .floor [(0, (2471 / 1000)), (1, (423591 / 176000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce14D5K1G5C3 : X7Evidence := .floor [(0, (2471 / 1000)), (1, (423591 / 176000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce14D5K1G5C4 : X7Evidence := .floor [(0, (2471 / 1000)), (1, (423591 / 176000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce14D5K1G5C5 : X7Evidence := .floor [(0, (2471 / 1000)), (1, (423591 / 176000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce14D5K1G5C6 : X7Evidence := .floor [(0, (2471 / 1000)), (1, (423591 / 176000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce14D5K1G5C7 : X7Evidence := .floor [(0, (2471 / 1000)), (1, (423591 / 176000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce14D5K1G5C8 : X7Evidence := .floor [(0, (2471 / 1000)), (1, (423591 / 176000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce14D5K1G5C9 : X7Evidence := .floor [(0, (2471 / 1000)), (1, (423591 / 176000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce14D5K1G5 : ℕ → X7Evidence
  | 0 => x7Reduce14D5K1G5C0
  | 1 => x7Reduce14D5K1G5C0
  | 2 => x7Reduce14D5K1G5C0
  | 3 => x7Reduce14D5K1G5C1
  | 4 => x7Reduce14D5K1G5C2
  | 5 => x7Reduce14D5K1G5C3
  | 6 => x7Reduce14D5K1G5C4
  | 7 => x7Reduce14D5K1G5C5
  | 8 => x7Reduce14D5K1G5C6
  | 9 => x7Reduce14D5K1G5C7
  | 10 => x7Reduce14D5K1G5C8
  | 11 => x7Reduce14D5K1G5C9
  | _ => .floor []

def x7Reduce14D5K1G1C0 : X7Evidence := .floor [(0, (2471 / 1000)), (1, (423591 / 176000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce14D5K1G1C1 : X7Evidence := .floor [(0, (2471 / 1000)), (1, (423591 / 176000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce14D5K1G1C2 : X7Evidence := .floor [(0, (2471 / 1000)), (1, (423591 / 176000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce14D5K1G1 : ℕ → X7Evidence
  | 0 => x7Reduce14D5K1G1C0
  | 1 => x7Reduce14D5K1G1C0
  | 2 => x7Reduce14D5K1G1C0
  | 3 => x7Reduce14D5K1G1C0
  | 4 => x7Reduce14D5K1G1C0
  | 5 => x7Reduce14D5K1G1C0
  | 6 => x7Reduce14D5K1G1C1
  | 7 => x7Reduce14D5K1G1C1
  | 8 => x7Reduce14D5K1G1C1
  | 9 => x7Reduce14D5K1G1C1
  | 10 => x7Reduce14D5K1G1C1
  | 11 => x7Reduce14D5K1G1C2
  | _ => .floor []

def x7Reduce14Cases : X7Type → ℕ → X7Evidence
  | ⟨1, 2, 0⟩ => x7Reduce14D1K2G1
  | ⟨1, 5, 0⟩ => x7Reduce14D1K5G1
  | ⟨2, 1, 0⟩ => x7Reduce14D2K1G2
  | ⟨2, 1, 1⟩ => x7Reduce14D2K1G1
  | ⟨2, 2, 0⟩ => x7Reduce14D2K2G2
  | ⟨2, 2, 1⟩ => x7Reduce14D2K2G1
  | ⟨3, 1, 0⟩ => x7Reduce14D3K1G3
  | ⟨3, 1, 1⟩ => x7Reduce14D3K1G1
  | ⟨3, 1, 2⟩ => x7Reduce14D3K1G1
  | ⟨4, 1, 0⟩ => x7Reduce14D4K1G4
  | ⟨5, 1, 0⟩ => x7Reduce14D5K1G5
  | ⟨5, 1, 1⟩ => x7Reduce14D5K1G1
  | ⟨5, 1, 2⟩ => x7Reduce14D5K1G1
  | ⟨5, 1, 3⟩ => x7Reduce14D5K1G1
  | ⟨5, 1, 4⟩ => x7Reduce14D5K1G1
  | _ => fun _ => .floor []

theorem x7Reduce14Cases_ok : ∀ ty ∈ x7NonSurvivors, ∀ q ≤ 11,
    (x7Reduce14Cases ty q).ok x7Reduce14Cell ty q = true := by
  intro ty hty q hq
  simp only [x7NonSurvivors, List.mem_cons, List.not_mem_nil, or_false] at hty
  rcases hty with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> interval_cases q <;> decide +kernel

def x7Reduce14Strip : X7Strip x7NonSurvivors := ⟨x7Reduce14Cell, x7Reduce14Cases, x7Reduce14Cases_ok⟩

end Erdos361.Certificates.Row24Signed
