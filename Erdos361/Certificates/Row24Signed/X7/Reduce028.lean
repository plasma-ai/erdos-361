module

public import Erdos361.Certificates.Row24Signed.X7Checker
import Mathlib.Tactic.IntervalCases

/-! # Donor cuts for the lower packing reduction -/

@[expose] public section

namespace Erdos361.Certificates.Row24Signed

def x7Reduce28Cell : Cell := ⟨(107179 / 241920), (397 / 896), (-1 / 8), (1 / 2), (-2253487 / 11000000), (24192 / 34375), 0⟩

def x7Reduce28D1K2G1C0 : X7Evidence := .floor [(0, (635040 / 1482151)), (2, 1), (4, (113651 / 269482)), (6, (141771 / 269482)), (10, (3515 / 134741))]

def x7Reduce28D1K2G1C1 : X7Evidence := .floor [(0, (30105 / 22)), (1, (60201 / 44)), (2, (5 / 6)), (6, (2 / 3)), (11, (1 / 6))]

def x7Reduce28D1K2G1C2 : X7Evidence := .floor [(0, (11160 / 11)), (1, (33476 / 33)), (2, (2 / 3)), (6, (2 / 3)), (12, (1 / 6))]

def x7Reduce28D1K2G1C3 : X7Evidence := .floor [(0, (14535 / 22)), (1, (87205 / 132)), (2, (1 / 2)), (6, (2 / 3)), (13, (1 / 6))]

def x7Reduce28D1K2G1C4 : X7Evidence := .floor [(0, (3375 / 11)), (1, (6751 / 22)), (2, (1 / 3)), (6, (2 / 3)), (14, (1 / 6))]

def x7Reduce28D1K2G1C5 : X7Evidence := .floor [(1, (448 / 1023)), (2, (4 / 93)), (5, (23 / 93)), (6, (85 / 93)), (15, (9 / 31))]

def x7Reduce28D1K2G1C6 : X7Evidence := .floor [(0, (92190609 / 352873246)), (3, (14821875 / 128317544)), (4, (45488413 / 128317544)), (6, (3592787 / 32079386)), (15, (6223453 / 128317544))]

def x7Reduce28D1K2G1C7 : X7Evidence := .floor [(0, (92190609 / 352873246)), (3, (14821875 / 128317544)), (4, (45488413 / 128317544)), (6, (3592787 / 32079386)), (15, (6223453 / 128317544))]

def x7Reduce28D1K2G1 : ℕ → X7Evidence
  | 0 => x7Reduce28D1K2G1C0
  | 1 => x7Reduce28D1K2G1C0
  | 2 => x7Reduce28D1K2G1C0
  | 3 => x7Reduce28D1K2G1C0
  | 4 => x7Reduce28D1K2G1C0
  | 5 => x7Reduce28D1K2G1C1
  | 6 => x7Reduce28D1K2G1C2
  | 7 => x7Reduce28D1K2G1C3
  | 8 => x7Reduce28D1K2G1C4
  | 9 => x7Reduce28D1K2G1C5
  | 10 => x7Reduce28D1K2G1C6
  | 11 => x7Reduce28D1K2G1C7
  | _ => .floor []

def x7Reduce28D1K5G1C0 : X7Evidence := .floor [(0, (1823472 / 171875)), (1, (1803914 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce28D1K5G1C1 : X7Evidence := .floor [(0, (1823472 / 171875)), (1, (1803914 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce28D1K5G1 : ℕ → X7Evidence
  | 0 => x7Reduce28D1K5G1C0
  | 1 => x7Reduce28D1K5G1C0
  | 2 => x7Reduce28D1K5G1C0
  | 3 => x7Reduce28D1K5G1C0
  | 4 => x7Reduce28D1K5G1C0
  | 5 => x7Reduce28D1K5G1C0
  | 6 => x7Reduce28D1K5G1C0
  | 7 => x7Reduce28D1K5G1C0
  | 8 => x7Reduce28D1K5G1C0
  | 9 => x7Reduce28D1K5G1C0
  | 10 => x7Reduce28D1K5G1C0
  | 11 => x7Reduce28D1K5G1C1
  | _ => .floor []

def x7Reduce28D2K1G2C0 : X7Evidence := .floor [(0, (8235 / 2)), (1, (181161 / 44)), (2, (1 / 2)), (6, (1 / 2)), (10, (1 / 4))]

def x7Reduce28D2K1G2C1 : X7Evidence := .floor [(0, (157815 / 44)), (1, (28693 / 8)), (2, (1 / 4)), (6, (1 / 2)), (11, (1 / 4))]

def x7Reduce28D2K1G2C2 : X7Evidence := .floor [(0, (33615 / 11)), (1, (67231 / 22)), (6, (1 / 2)), (12, (1 / 4))]

def x7Reduce28D2K1G2C3 : X7Evidence := .floor [(0, (21519 / 11)), (1, (43039 / 22)), (4, (1 / 10)), (6, (1 / 2)), (13, (1 / 5))]

def x7Reduce28D2K1G2C4 : X7Evidence := .floor [(0, (13455 / 11)), (1, (26911 / 22)), (4, (1 / 6)), (6, (1 / 2)), (14, (1 / 6))]

def x7Reduce28D2K1G2C5 : X7Evidence := .floor [(0, (7695 / 11)), (1, (15391 / 22)), (4, (3 / 14)), (6, (1 / 2)), (15, (1 / 7))]

def x7Reduce28D2K1G2C6 : X7Evidence := .floor [(0, (3375 / 11)), (1, (6751 / 22)), (4, (1 / 4)), (6, (1 / 2)), (16, (1 / 8))]

def x7Reduce28D2K1G2C7 : X7Evidence := .floor [(0, (15 / 11)), (1, (31 / 22)), (4, (5 / 18)), (6, (1 / 2)), (17, (1 / 9))]

def x7Reduce28D2K1G2C8 : X7Evidence := .floor [(0, (22897014 / 92563537)), (3, (1840625 / 16829734)), (4, (63286897 / 151467606)), (6, (1095707 / 8414867)), (17, (6223453 / 151467606))]

def x7Reduce28D2K1G2C9 : X7Evidence := .floor [(0, (22897014 / 92563537)), (3, (1840625 / 16829734)), (4, (63286897 / 151467606)), (6, (1095707 / 8414867)), (17, (6223453 / 151467606))]

def x7Reduce28D2K1G2 : ℕ → X7Evidence
  | 0 => x7Reduce28D2K1G2C0
  | 1 => x7Reduce28D2K1G2C0
  | 2 => x7Reduce28D2K1G2C0
  | 3 => x7Reduce28D2K1G2C1
  | 4 => x7Reduce28D2K1G2C2
  | 5 => x7Reduce28D2K1G2C3
  | 6 => x7Reduce28D2K1G2C4
  | 7 => x7Reduce28D2K1G2C5
  | 8 => x7Reduce28D2K1G2C6
  | 9 => x7Reduce28D2K1G2C7
  | 10 => x7Reduce28D2K1G2C8
  | 11 => x7Reduce28D2K1G2C9
  | _ => .floor []

def x7Reduce28D2K1G1C0 : X7Evidence := .floor [(0, (8235 / 2)), (1, (181161 / 44)), (2, (1 / 2)), (6, (1 / 2)), (10, (1 / 4))]

def x7Reduce28D2K1G1C1 : X7Evidence := .floor [(0, (33615 / 11)), (1, (67231 / 22)), (6, (1 / 2)), (11, (1 / 4))]

def x7Reduce28D2K1G1C2 : X7Evidence := .floor [(0, (13455 / 11)), (1, (26911 / 22)), (4, (1 / 6)), (6, (1 / 2)), (12, (1 / 6))]

def x7Reduce28D2K1G1C3 : X7Evidence := .floor [(0, (3375 / 11)), (1, (6751 / 22)), (4, (1 / 4)), (6, (1 / 2)), (13, (1 / 8))]

def x7Reduce28D2K1G1C4 : X7Evidence := .shell [(0, (4456701 / 34375)), (1, (4464662 / 34375)), (3, (7 / 4))] [[(1, (9173 / 34375)), (3, (1 / 4))], [(0, (75921678 / 29433679)), (3, (6103125 / 5351578)), (4, (22368433 / 5351578)), (5, (6313699 / 5351578)), (7, (20444191 / 2675789))], [(1, (20423 / 6875)), (3, (5 / 4)), (5, 1), (6, 1)], [(1, (112 / 275)), (2, (1 / 25)), (4, (527 / 100)), (5, (427 / 100)), (7, (73 / 50))]]

def x7Reduce28D2K1G1C5 : X7Evidence := .floor [(0, (801 / 11)), (1, (4787 / 66)), (4, (13 / 30)), (6, (1 / 6)), (14, (1 / 30))]

def x7Reduce28D2K1G1 : ℕ → X7Evidence
  | 0 => x7Reduce28D2K1G1C0
  | 1 => x7Reduce28D2K1G1C0
  | 2 => x7Reduce28D2K1G1C0
  | 3 => x7Reduce28D2K1G1C1
  | 4 => x7Reduce28D2K1G1C1
  | 5 => x7Reduce28D2K1G1C2
  | 6 => x7Reduce28D2K1G1C2
  | 7 => x7Reduce28D2K1G1C3
  | 8 => x7Reduce28D2K1G1C3
  | 9 => x7Reduce28D2K1G1C4
  | 10 => x7Reduce28D2K1G1C4
  | 11 => x7Reduce28D2K1G1C5
  | _ => .floor []

def x7Reduce28D2K2G2C0 : X7Evidence := .floor [(0, (302400 / 1482151)), (4, (33476 / 134741)), (6, (33755 / 134741)), (10, (279 / 538964))]

def x7Reduce28D2K2G2C1 : X7Evidence := .floor [(0, (761422977 / 3742483679)), (3, (871875 / 1360903156)), (4, (84402541 / 340225789)), (6, (85274416 / 340225789)), (11, (871875 / 1360903156))]

def x7Reduce28D2K2G2C2 : X7Evidence := .floor [(0, (577845954 / 2853245483)), (3, (871875 / 518771906)), (4, (64192582 / 259385953)), (6, (65064457 / 259385953)), (12, (871875 / 1037543812))]

def x7Reduce28D2K2G2C3 : X7Evidence := .floor [(0, (394268931 / 1964007287)), (3, (2615625 / 714184468)), (4, (43982623 / 178546117)), (6, (44854498 / 178546117)), (13, (871875 / 714184468))]

def x7Reduce28D2K2G2C4 : X7Evidence := .floor [(0, (210691908 / 1074769091)), (3, (871875 / 97706281)), (4, (23772664 / 97706281)), (6, (24644539 / 97706281)), (14, (871875 / 390825124))]

def x7Reduce28D2K2G2C5 : X7Evidence := .floor [(0, (5422977 / 37106179)), (3, (871875 / 13493156)), (4, (712541 / 3373289)), (6, (886916 / 3373289)), (15, (174375 / 13493156))]

def x7Reduce28D2K2G2C6 : X7Evidence := .floor [(0, (124728471 / 705746492)), (3, (20053125 / 256635088)), (4, (61543147 / 256635088)), (6, (14295943 / 64158772)), (15, (871875 / 256635088))]

def x7Reduce28D2K2G2C7 : X7Evidence := .floor [(0, (124728471 / 705746492)), (3, (20053125 / 256635088)), (4, (61543147 / 256635088)), (6, (14295943 / 64158772)), (15, (871875 / 256635088))]

def x7Reduce28D2K2G2 : ℕ → X7Evidence
  | 0 => x7Reduce28D2K2G2C0
  | 1 => x7Reduce28D2K2G2C0
  | 2 => x7Reduce28D2K2G2C0
  | 3 => x7Reduce28D2K2G2C0
  | 4 => x7Reduce28D2K2G2C0
  | 5 => x7Reduce28D2K2G2C1
  | 6 => x7Reduce28D2K2G2C2
  | 7 => x7Reduce28D2K2G2C3
  | 8 => x7Reduce28D2K2G2C4
  | 9 => x7Reduce28D2K2G2C5
  | 10 => x7Reduce28D2K2G2C6
  | 11 => x7Reduce28D2K2G2C7
  | _ => .floor []

def x7Reduce28D2K2G1C0 : X7Evidence := .floor [(0, (302400 / 1482151)), (4, (33476 / 134741)), (6, (33755 / 134741)), (10, (279 / 538964))]

def x7Reduce28D2K2G1C1 : X7Evidence := .floor [(0, (577845954 / 2853245483)), (3, (871875 / 518771906)), (4, (64192582 / 259385953)), (6, (65064457 / 259385953)), (11, (871875 / 1037543812))]

def x7Reduce28D2K2G1C2 : X7Evidence := .floor [(0, (210691908 / 1074769091)), (3, (871875 / 97706281)), (4, (23772664 / 97706281)), (6, (24644539 / 97706281)), (12, (871875 / 390825124))]

def x7Reduce28D2K2G1C3 : X7Evidence := .shell [(0, (4456701 / 34375)), (1, (4464662 / 34375)), (3, (7 / 4))] [[(1, (9173 / 34375)), (3, (1 / 4))], [(0, (75921678 / 29433679)), (3, (6103125 / 5351578)), (4, (27720011 / 5351578)), (5, (22368433 / 5351578)), (7, (20444191 / 2675789))], [(1, (49 / 66)), (2, (7 / 96)), (5, (127 / 192)), (6, (641 / 192)), (7, (257 / 32))], [(1, (112 / 275)), (2, (1 / 25)), (4, (227 / 100)), (5, (527 / 100)), (7, (73 / 50))]]

def x7Reduce28D2K2G1C4 : X7Evidence := .floor [(0, (36666378 / 191367781)), (3, (1259375 / 34794142)), (4, (8553223 / 34794142)), (6, (4131299 / 17397071)), (13, (96875 / 69588284))]

def x7Reduce28D2K2G1 : ℕ → X7Evidence
  | 0 => x7Reduce28D2K2G1C0
  | 1 => x7Reduce28D2K2G1C0
  | 2 => x7Reduce28D2K2G1C0
  | 3 => x7Reduce28D2K2G1C0
  | 4 => x7Reduce28D2K2G1C0
  | 5 => x7Reduce28D2K2G1C1
  | 6 => x7Reduce28D2K2G1C1
  | 7 => x7Reduce28D2K2G1C2
  | 8 => x7Reduce28D2K2G1C2
  | 9 => x7Reduce28D2K2G1C3
  | 10 => x7Reduce28D2K2G1C3
  | 11 => x7Reduce28D2K2G1C4
  | _ => .floor []

def x7Reduce28D3K1G3C0 : X7Evidence := .floor [(0, (31320 / 11)), (1, (93956 / 33)), (6, (1 / 3)), (10, (1 / 6))]

def x7Reduce28D3K1G3C1 : X7Evidence := .floor [(0, (17880 / 11)), (1, (4876 / 3)), (4, (1 / 9)), (6, (1 / 3)), (11, (1 / 9))]

def x7Reduce28D3K1G3C2 : X7Evidence := .floor [(0, (11160 / 11)), (1, (33476 / 33)), (4, (1 / 6)), (6, (1 / 3)), (12, (1 / 12))]

def x7Reduce28D3K1G3C3 : X7Evidence := .floor [(0, 648), (1, (21380 / 33)), (4, (1 / 5)), (6, (1 / 3)), (13, (1 / 15))]

def x7Reduce28D3K1G3C4 : X7Evidence := .floor [(0, (4440 / 11)), (1, (13316 / 33)), (4, (2 / 9)), (6, (1 / 3)), (14, (1 / 18))]

def x7Reduce28D3K1G3C5 : X7Evidence := .floor [(0, (2520 / 11)), (1, (7556 / 33)), (4, (5 / 21)), (6, (1 / 3)), (15, (1 / 21))]

def x7Reduce28D3K1G3C6 : X7Evidence := .floor [(0, (1080 / 11)), (1, (3236 / 33)), (4, (1 / 4)), (6, (1 / 3)), (16, (1 / 24))]

def x7Reduce28D3K1G3C7 : X7Evidence := .floor [(0, (114772 / 1241493)), (3, (96875 / 2370123)), (4, (5336537 / 21331107)), (6, (1 / 3)), (17, (886916 / 21331107))]

def x7Reduce28D3K1G3C8 : X7Evidence := .floor [(0, (18478292 / 92563537)), (3, (2228125 / 25244601)), (4, (68638475 / 227201409)), (6, (1622401 / 8414867)), (17, (3547664 / 227201409))]

def x7Reduce28D3K1G3C9 : X7Evidence := .floor [(0, (18478292 / 92563537)), (3, (2228125 / 25244601)), (4, (68638475 / 227201409)), (6, (1622401 / 8414867)), (17, (3547664 / 227201409))]

def x7Reduce28D3K1G3 : ℕ → X7Evidence
  | 0 => x7Reduce28D3K1G3C0
  | 1 => x7Reduce28D3K1G3C0
  | 2 => x7Reduce28D3K1G3C0
  | 3 => x7Reduce28D3K1G3C1
  | 4 => x7Reduce28D3K1G3C2
  | 5 => x7Reduce28D3K1G3C3
  | 6 => x7Reduce28D3K1G3C4
  | 7 => x7Reduce28D3K1G3C5
  | 8 => x7Reduce28D3K1G3C6
  | 9 => x7Reduce28D3K1G3C7
  | 10 => x7Reduce28D3K1G3C8
  | 11 => x7Reduce28D3K1G3C9
  | _ => .floor []

def x7Reduce28D3K1G1C0 : X7Evidence := .floor [(0, (17880 / 11)), (1, (4876 / 3)), (4, (1 / 9)), (6, (1 / 3)), (10, (1 / 9))]

def x7Reduce28D3K1G1C1 : X7Evidence := .floor [(0, (4440 / 11)), (1, (13316 / 33)), (4, (2 / 9)), (6, (1 / 3)), (11, (1 / 18))]

def x7Reduce28D3K1G1C2 : X7Evidence := .floor [(0, (114772 / 1241493)), (3, (96875 / 2370123)), (4, (5336537 / 21331107)), (6, (1 / 3)), (12, (886916 / 21331107))]

def x7Reduce28D3K1G1C3 : X7Evidence := .floor [(0, (18478292 / 92563537)), (3, (2228125 / 25244601)), (4, (68638475 / 227201409)), (6, (1622401 / 8414867)), (12, (3547664 / 227201409))]

def x7Reduce28D3K1G1 : ℕ → X7Evidence
  | 0 => x7Reduce28D3K1G1C0
  | 1 => x7Reduce28D3K1G1C0
  | 2 => x7Reduce28D3K1G1C0
  | 3 => x7Reduce28D3K1G1C0
  | 4 => x7Reduce28D3K1G1C1
  | 5 => x7Reduce28D3K1G1C1
  | 6 => x7Reduce28D3K1G1C1
  | 7 => x7Reduce28D3K1G1C2
  | 8 => x7Reduce28D3K1G1C2
  | 9 => x7Reduce28D3K1G1C2
  | 10 => x7Reduce28D3K1G1C3
  | 11 => x7Reduce28D3K1G1C3
  | _ => .floor []

def x7Reduce28D4K1G4C0 : X7Evidence := .floor [(0, (1176231 / 5765012)), (3, (96875 / 132071184)), (4, (32920921 / 132071184)), (6, (1 / 4)), (10, (96875 / 264142368))]

def x7Reduce28D4K1G4C1 : X7Evidence := .floor [(0, (6086079 / 29885108)), (3, (96875 / 76071184)), (4, (28429819 / 114106776)), (6, (1 / 4)), (11, (96875 / 228213552))]

def x7Reduce28D4K1G4C2 : X7Evidence := .floor [(0, (1278693 / 6295036)), (3, (96875 / 48071184)), (4, (23938717 / 96142368)), (6, (1 / 4)), (12, (96875 / 192284736))]

def x7Reduce28D4K1G4C3 : X7Evidence := .floor [(0, (92077 / 455004)), (3, (96875 / 31271184)), (4, (3889523 / 15635592)), (6, (1 / 4)), (13, (19375 / 31271184))]

def x7Reduce28D4K1G4C4 : X7Evidence := .floor [(0, (144189 / 716828)), (3, (96875 / 20071184)), (4, (14956513 / 60213552)), (6, (1 / 4)), (14, (96875 / 120427104))]

def x7Reduce28D4K1G4C5 : X7Evidence := .floor [(0, (2200851 / 11065252)), (3, (96875 / 12071184)), (4, (10465411 / 42249144)), (6, (1 / 4)), (15, (96875 / 84498288))]

def x7Reduce28D4K1G4C6 : X7Evidence := .floor [(0, (51231 / 265012)), (3, (96875 / 6071184)), (4, (5974309 / 24284736)), (6, (1 / 4)), (16, (96875 / 48569472))]

def x7Reduce28D4K1G4C7 : X7Evidence := .floor [(0, (258237 / 1655324)), (3, (290625 / 4213552)), (4, (1483207 / 6320328)), (6, (1 / 4)), (17, (96875 / 12640656))]

def x7Reduce28D4K1G4C8 : X7Evidence := .floor [(0, (16268931 / 92563537)), (3, (2615625 / 33659468)), (4, (8221117 / 33659468)), (6, (1885748 / 8414867)), (17, (96875 / 33659468))]

def x7Reduce28D4K1G4C9 : X7Evidence := .floor [(0, (16268931 / 92563537)), (3, (2615625 / 33659468)), (4, (8221117 / 33659468)), (6, (1885748 / 8414867)), (17, (96875 / 33659468))]

def x7Reduce28D4K1G4 : ℕ → X7Evidence
  | 0 => x7Reduce28D4K1G4C0
  | 1 => x7Reduce28D4K1G4C0
  | 2 => x7Reduce28D4K1G4C0
  | 3 => x7Reduce28D4K1G4C1
  | 4 => x7Reduce28D4K1G4C2
  | 5 => x7Reduce28D4K1G4C3
  | 6 => x7Reduce28D4K1G4C4
  | 7 => x7Reduce28D4K1G4C5
  | 8 => x7Reduce28D4K1G4C6
  | 9 => x7Reduce28D4K1G4C7
  | 10 => x7Reduce28D4K1G4C8
  | 11 => x7Reduce28D4K1G4C9
  | _ => .floor []

def x7Reduce28D5K1G5C0 : X7Evidence := .floor [(0, (1823472 / 171875)), (1, (1803914 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce28D5K1G5C1 : X7Evidence := .floor [(0, (1823472 / 171875)), (1, (1803914 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce28D5K1G5C2 : X7Evidence := .floor [(0, (1823472 / 171875)), (1, (1803914 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce28D5K1G5C3 : X7Evidence := .floor [(0, (1823472 / 171875)), (1, (1803914 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce28D5K1G5C4 : X7Evidence := .floor [(0, (1823472 / 171875)), (1, (1803914 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce28D5K1G5C5 : X7Evidence := .floor [(0, (1823472 / 171875)), (1, (1803914 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce28D5K1G5C6 : X7Evidence := .floor [(0, (1823472 / 171875)), (1, (1803914 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce28D5K1G5C7 : X7Evidence := .floor [(0, (1823472 / 171875)), (1, (1803914 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce28D5K1G5C8 : X7Evidence := .floor [(0, (1823472 / 171875)), (1, (1803914 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce28D5K1G5C9 : X7Evidence := .floor [(0, (1823472 / 171875)), (1, (1803914 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce28D5K1G5 : ℕ → X7Evidence
  | 0 => x7Reduce28D5K1G5C0
  | 1 => x7Reduce28D5K1G5C0
  | 2 => x7Reduce28D5K1G5C0
  | 3 => x7Reduce28D5K1G5C1
  | 4 => x7Reduce28D5K1G5C2
  | 5 => x7Reduce28D5K1G5C3
  | 6 => x7Reduce28D5K1G5C4
  | 7 => x7Reduce28D5K1G5C5
  | 8 => x7Reduce28D5K1G5C6
  | 9 => x7Reduce28D5K1G5C7
  | 10 => x7Reduce28D5K1G5C8
  | 11 => x7Reduce28D5K1G5C9
  | _ => .floor []

def x7Reduce28D5K1G1C0 : X7Evidence := .floor [(0, (1823472 / 171875)), (1, (1803914 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce28D5K1G1C1 : X7Evidence := .floor [(0, (1823472 / 171875)), (1, (1803914 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce28D5K1G1C2 : X7Evidence := .floor [(0, (1823472 / 171875)), (1, (1803914 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce28D5K1G1 : ℕ → X7Evidence
  | 0 => x7Reduce28D5K1G1C0
  | 1 => x7Reduce28D5K1G1C0
  | 2 => x7Reduce28D5K1G1C0
  | 3 => x7Reduce28D5K1G1C0
  | 4 => x7Reduce28D5K1G1C0
  | 5 => x7Reduce28D5K1G1C0
  | 6 => x7Reduce28D5K1G1C1
  | 7 => x7Reduce28D5K1G1C1
  | 8 => x7Reduce28D5K1G1C1
  | 9 => x7Reduce28D5K1G1C1
  | 10 => x7Reduce28D5K1G1C1
  | 11 => x7Reduce28D5K1G1C2
  | _ => .floor []

def x7Reduce28Cases : X7Type → ℕ → X7Evidence
  | ⟨1, 2, 0⟩ => x7Reduce28D1K2G1
  | ⟨1, 5, 0⟩ => x7Reduce28D1K5G1
  | ⟨2, 1, 0⟩ => x7Reduce28D2K1G2
  | ⟨2, 1, 1⟩ => x7Reduce28D2K1G1
  | ⟨2, 2, 0⟩ => x7Reduce28D2K2G2
  | ⟨2, 2, 1⟩ => x7Reduce28D2K2G1
  | ⟨3, 1, 0⟩ => x7Reduce28D3K1G3
  | ⟨3, 1, 1⟩ => x7Reduce28D3K1G1
  | ⟨3, 1, 2⟩ => x7Reduce28D3K1G1
  | ⟨4, 1, 0⟩ => x7Reduce28D4K1G4
  | ⟨5, 1, 0⟩ => x7Reduce28D5K1G5
  | ⟨5, 1, 1⟩ => x7Reduce28D5K1G1
  | ⟨5, 1, 2⟩ => x7Reduce28D5K1G1
  | ⟨5, 1, 3⟩ => x7Reduce28D5K1G1
  | ⟨5, 1, 4⟩ => x7Reduce28D5K1G1
  | _ => fun _ => .floor []

theorem x7Reduce28Cases_ok : ∀ ty ∈ x7NonSurvivors, ∀ q ≤ 11,
    (x7Reduce28Cases ty q).ok x7Reduce28Cell ty q = true := by
  intro ty hty q hq
  simp only [x7NonSurvivors, List.mem_cons, List.not_mem_nil, or_false] at hty
  rcases hty with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> interval_cases q <;> decide +kernel

def x7Reduce28Strip : X7Strip x7NonSurvivors := ⟨x7Reduce28Cell, x7Reduce28Cases, x7Reduce28Cases_ok⟩

end Erdos361.Certificates.Row24Signed
