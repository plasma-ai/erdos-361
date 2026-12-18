module

public import Erdos361.Certificates.Row24Signed.X7Checker
import Mathlib.Tactic.IntervalCases

/-! # Donor cuts for the lower packing reduction -/

@[expose] public section

namespace Erdos361.Certificates.Row24Signed

def x7Reduce12Cell : Cell := ⟨(26381 / 60000), (11 / 25), (18 / 77), (-24 / 77), (-47609 / 152000), (18 / 19), 0⟩

def x7Reduce12D1K2G1C0 : X7Evidence := .floor [(1, (75 / 196)), (2, 1), (4, (83 / 196)), (6, (103 / 196)), (10, (5 / 196))]

def x7Reduce12D1K2G1C1 : X7Evidence := .floor [(0, (290800 / 1463)), (1, (874471 / 4389)), (2, (5 / 6)), (6, (2 / 3)), (11, (1 / 6))]

def x7Reduce12D1K2G1C2 : X7Evidence := .floor [(0, (216400 / 1463)), (1, (651043 / 4389)), (2, (2 / 3)), (6, (2 / 3)), (12, (1 / 6))]

def x7Reduce12D1K2G1C3 : X7Evidence := .floor [(0, (142000 / 1463)), (1, (427615 / 4389)), (2, (1 / 2)), (6, (2 / 3)), (13, (1 / 6))]

def x7Reduce12D1K2G1C4 : X7Evidence := .floor [(0, (67600 / 1463)), (1, (204187 / 4389)), (2, (1 / 3)), (6, (2 / 3)), (14, (1 / 6))]

def x7Reduce12D1K2G1C5 : X7Evidence := .floor [(1, (41715 / 17347)), (3, (24800 / 8217)), (5, (6694 / 8217)), (14, (3043 / 16434)), (15, (355 / 913))]

def x7Reduce12D1K2G1C6 : X7Evidence := .floor [(0, (310225 / 7496203)), (3, (516190 / 1183611)), (4, (121653 / 394537)), (14, (26237 / 2367222)), (15, (62497 / 1183611))]

def x7Reduce12D1K2G1C7 : X7Evidence := .floor [(0, (310225 / 7496203)), (3, (516190 / 1183611)), (4, (121653 / 394537)), (14, (26237 / 2367222)), (15, (62497 / 1183611))]

def x7Reduce12D1K2G1 : ℕ → X7Evidence
  | 0 => x7Reduce12D1K2G1C0
  | 1 => x7Reduce12D1K2G1C0
  | 2 => x7Reduce12D1K2G1C0
  | 3 => x7Reduce12D1K2G1C0
  | 4 => x7Reduce12D1K2G1C0
  | 5 => x7Reduce12D1K2G1C1
  | 6 => x7Reduce12D1K2G1C2
  | 7 => x7Reduce12D1K2G1C3
  | 8 => x7Reduce12D1K2G1C4
  | 9 => x7Reduce12D1K2G1C5
  | 10 => x7Reduce12D1K2G1C6
  | 11 => x7Reduce12D1K2G1C7
  | _ => .floor []

def x7Reduce12D1K5G1C0 : X7Evidence := .floor [(0, (483 / 418)), (1, (2279 / 2090)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce12D1K5G1C1 : X7Evidence := .floor [(0, (483 / 418)), (1, (2279 / 2090)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce12D1K5G1 : ℕ → X7Evidence
  | 0 => x7Reduce12D1K5G1C0
  | 1 => x7Reduce12D1K5G1C0
  | 2 => x7Reduce12D1K5G1C0
  | 3 => x7Reduce12D1K5G1C0
  | 4 => x7Reduce12D1K5G1C0
  | 5 => x7Reduce12D1K5G1C0
  | 6 => x7Reduce12D1K5G1C0
  | 7 => x7Reduce12D1K5G1C0
  | 8 => x7Reduce12D1K5G1C0
  | 9 => x7Reduce12D1K5G1C0
  | 10 => x7Reduce12D1K5G1C0
  | 11 => x7Reduce12D1K5G1C1
  | _ => .floor []

def x7Reduce12D2K1G2C0 : X7Evidence := .floor [(0, (865800 / 1463)), (1, (1732189 / 2926)), (2, (1 / 2)), (6, (1 / 2)), (10, (1 / 4))]

def x7Reduce12D2K1G2C1 : X7Evidence := .floor [(0, (754200 / 1463)), (1, (1508761 / 2926)), (2, (1 / 4)), (6, (1 / 2)), (11, (1 / 4))]

def x7Reduce12D2K1G2C2 : X7Evidence := .floor [(0, (91800 / 209)), (1, (183619 / 418)), (6, (1 / 2)), (12, (1 / 4))]

def x7Reduce12D2K1G2C3 : X7Evidence := .floor [(0, (58800 / 209)), (1, (117619 / 418)), (4, (1 / 10)), (6, (1 / 2)), (13, (1 / 5))]

def x7Reduce12D2K1G2C4 : X7Evidence := .floor [(0, (36800 / 209)), (1, (73619 / 418)), (4, (1 / 6)), (6, (1 / 2)), (14, (1 / 6))]

def x7Reduce12D2K1G2C5 : X7Evidence := .floor [(0, (147600 / 1463)), (1, (295333 / 2926)), (4, (3 / 14)), (6, (1 / 2)), (15, (1 / 7))]

def x7Reduce12D2K1G2C6 : X7Evidence := .floor [(0, (9300 / 209)), (1, (18619 / 418)), (4, (1 / 4)), (6, (1 / 2)), (16, (1 / 8))]

def x7Reduce12D2K1G2C7 : X7Evidence := .floor [(1, (76595 / 112651)), (3, (7100 / 5929)), (4, (10435 / 47432)), (16, (1 / 16)), (17, (919 / 11858))]

def x7Reduce12D2K1G2C8 : X7Evidence := .floor [(1, (4 / 209)), (3, (1 / 2)), (4, (33919 / 88000)), (16, (2729 / 176000)), (17, (919 / 22000))]

def x7Reduce12D2K1G2C9 : X7Evidence := .floor [(1, (4 / 209)), (3, (1 / 2)), (4, (33919 / 88000)), (16, (2729 / 176000)), (17, (919 / 22000))]

def x7Reduce12D2K1G2 : ℕ → X7Evidence
  | 0 => x7Reduce12D2K1G2C0
  | 1 => x7Reduce12D2K1G2C0
  | 2 => x7Reduce12D2K1G2C0
  | 3 => x7Reduce12D2K1G2C1
  | 4 => x7Reduce12D2K1G2C2
  | 5 => x7Reduce12D2K1G2C3
  | 6 => x7Reduce12D2K1G2C4
  | 7 => x7Reduce12D2K1G2C5
  | 8 => x7Reduce12D2K1G2C6
  | 9 => x7Reduce12D2K1G2C7
  | 10 => x7Reduce12D2K1G2C8
  | 11 => x7Reduce12D2K1G2C9
  | _ => .floor []

def x7Reduce12D2K1G1C0 : X7Evidence := .floor [(0, (865800 / 1463)), (1, (1732189 / 2926)), (2, (1 / 2)), (6, (1 / 2)), (10, (1 / 4))]

def x7Reduce12D2K1G1C1 : X7Evidence := .floor [(0, (91800 / 209)), (1, (183619 / 418)), (6, (1 / 2)), (11, (1 / 4))]

def x7Reduce12D2K1G1C2 : X7Evidence := .floor [(0, (36800 / 209)), (1, (73619 / 418)), (4, (1 / 6)), (6, (1 / 2)), (12, (1 / 6))]

def x7Reduce12D2K1G1C3 : X7Evidence := .floor [(0, (9300 / 209)), (1, (18619 / 418)), (4, (1 / 4)), (6, (1 / 2)), (13, (1 / 8))]

def x7Reduce12D2K1G1C4 : X7Evidence := .shell [(0, (4155 / 152)), (1, (4255 / 152)), (3, (7 / 4))] [[(1, (137 / 418)), (3, (1 / 4))], [(0, (470505 / 281998)), (3, (17997 / 7421)), (4, (105005 / 29684)), (5, (15953 / 29684)), (7, (132467 / 14842))], [(1, (1369 / 418)), (3, (5 / 4)), (5, 1), (6, 1)], [(1, (25 / 48)), (2, (7 / 48)), (4, (511 / 96)), (5, (415 / 96)), (7, (65 / 48))]]

def x7Reduce12D2K1G1C5 : X7Evidence := .floor [(1, (4 / 209)), (3, (1 / 2)), (4, (33919 / 88000)), (13, (1281 / 35200)), (14, (919 / 44000))]

def x7Reduce12D2K1G1 : ℕ → X7Evidence
  | 0 => x7Reduce12D2K1G1C0
  | 1 => x7Reduce12D2K1G1C0
  | 2 => x7Reduce12D2K1G1C0
  | 3 => x7Reduce12D2K1G1C1
  | 4 => x7Reduce12D2K1G1C1
  | 5 => x7Reduce12D2K1G1C2
  | 6 => x7Reduce12D2K1G1C2
  | 7 => x7Reduce12D2K1G1C3
  | 8 => x7Reduce12D2K1G1C3
  | 9 => x7Reduce12D2K1G1C4
  | 10 => x7Reduce12D2K1G1C4
  | 11 => x7Reduce12D2K1G1C5
  | _ => .floor []

def x7Reduce12D2K2G2C0 : X7Evidence := .floor [(0, (75000 / 369809)), (4, (90524 / 369809)), (6, (93095 / 369809)), (10, (2571 / 1479236))]

def x7Reduce12D2K2G2C1 : X7Evidence := .floor [(0, (9187215 / 45845404)), (3, (2571 / 1206458)), (4, (587803 / 2412916)), (6, (608371 / 2412916)), (11, (2571 / 1206458))]

def x7Reduce12D2K2G2C2 : X7Evidence := .floor [(0, (697443 / 3547984)), (3, (2571 / 466840)), (4, (225707 / 933680)), (6, (235991 / 933680)), (12, (2571 / 933680))]

def x7Reduce12D2K2G2C3 : X7Evidence := .floor [(0, (4761645 / 25114276)), (3, (7713 / 660902)), (4, (315025 / 1321804)), (6, (335593 / 1321804)), (13, (2571 / 660902))]

def x7Reduce12D2K2G2C4 : X7Evidence := .floor [(0, (637215 / 3687178)), (3, (2571 / 97031)), (4, (44659 / 194062)), (6, (49801 / 194062)), (14, (2571 / 388124))]

def x7Reduce12D2K2G2C5 : X7Evidence := .floor [(1, (33505 / 100529)), (3, (400 / 481)), (4, (485 / 5291)), (14, (801 / 21164)), (15, (79 / 5291))]

def x7Reduce12D2K2G2C6 : X7Evidence := .floor [(1, (333955 / 1498739)), (3, (56400 / 78881)), (4, (11438 / 78881)), (14, (9463 / 315524)), (15, (395 / 78881))]

def x7Reduce12D2K2G2C7 : X7Evidence := .floor [(1, (333955 / 1498739)), (3, (56400 / 78881)), (4, (11438 / 78881)), (14, (9463 / 315524)), (15, (395 / 78881))]

def x7Reduce12D2K2G2 : ℕ → X7Evidence
  | 0 => x7Reduce12D2K2G2C0
  | 1 => x7Reduce12D2K2G2C0
  | 2 => x7Reduce12D2K2G2C0
  | 3 => x7Reduce12D2K2G2C0
  | 4 => x7Reduce12D2K2G2C0
  | 5 => x7Reduce12D2K2G2C1
  | 6 => x7Reduce12D2K2G2C2
  | 7 => x7Reduce12D2K2G2C3
  | 8 => x7Reduce12D2K2G2C4
  | 9 => x7Reduce12D2K2G2C5
  | 10 => x7Reduce12D2K2G2C6
  | 11 => x7Reduce12D2K2G2C7
  | _ => .floor []

def x7Reduce12D2K2G1C0 : X7Evidence := .floor [(0, (75000 / 369809)), (4, (90524 / 369809)), (6, (93095 / 369809)), (10, (2571 / 1479236))]

def x7Reduce12D2K2G1C1 : X7Evidence := .floor [(0, (697443 / 3547984)), (3, (2571 / 466840)), (4, (225707 / 933680)), (6, (235991 / 933680)), (11, (2571 / 933680))]

def x7Reduce12D2K2G1C2 : X7Evidence := .floor [(0, (637215 / 3687178)), (3, (2571 / 97031)), (4, (44659 / 194062)), (6, (49801 / 194062)), (12, (2571 / 388124))]

def x7Reduce12D2K2G1C3 : X7Evidence := .shell [(0, (4155 / 152)), (1, (4255 / 152)), (3, (7 / 4))] [[(1, (137 / 418)), (3, (1 / 4))], [(0, (470505 / 281998)), (3, (17997 / 7421)), (4, (134689 / 29684)), (5, (105005 / 29684)), (7, (132467 / 14842))], [(1, (175 / 164)), (2, (49 / 164)), (5, (127 / 164)), (6, (529 / 164)), (7, (603 / 82))], [(1, (25 / 48)), (2, (7 / 48)), (4, (223 / 96)), (5, (511 / 96)), (7, (65 / 48))]]

def x7Reduce12D2K2G1C4 : X7Evidence := .floor [(1, (333955 / 1498739)), (3, (56400 / 78881)), (4, (11438 / 78881)), (12, (10253 / 315524)), (13, (395 / 157762))]

def x7Reduce12D2K2G1 : ℕ → X7Evidence
  | 0 => x7Reduce12D2K2G1C0
  | 1 => x7Reduce12D2K2G1C0
  | 2 => x7Reduce12D2K2G1C0
  | 3 => x7Reduce12D2K2G1C0
  | 4 => x7Reduce12D2K2G1C0
  | 5 => x7Reduce12D2K2G1C1
  | 6 => x7Reduce12D2K2G1C1
  | 7 => x7Reduce12D2K2G1C2
  | 8 => x7Reduce12D2K2G1C2
  | 9 => x7Reduce12D2K2G1C3
  | 10 => x7Reduce12D2K2G1C3
  | 11 => x7Reduce12D2K2G1C4
  | _ => .floor []

def x7Reduce12D3K1G3C0 : X7Evidence := .floor [(0, (85200 / 209)), (1, (255524 / 627)), (6, (1 / 3)), (10, (1 / 6))]

def x7Reduce12D3K1G3C1 : X7Evidence := .floor [(0, (145600 / 627)), (1, (48508 / 209)), (4, (1 / 9)), (6, (1 / 3)), (11, (1 / 9))]

def x7Reduce12D3K1G3C2 : X7Evidence := .floor [(0, (30200 / 209)), (1, (90524 / 627)), (4, (1 / 6)), (6, (1 / 3)), (12, (1 / 12))]

def x7Reduce12D3K1G3C3 : X7Evidence := .floor [(0, (19200 / 209)), (1, (57524 / 627)), (4, (1 / 5)), (6, (1 / 3)), (13, (1 / 15))]

def x7Reduce12D3K1G3C4 : X7Evidence := .floor [(0, (35600 / 627)), (1, (35524 / 627)), (4, (2 / 9)), (6, (1 / 3)), (14, (1 / 18))]

def x7Reduce12D3K1G3C5 : X7Evidence := .floor [(0, (46400 / 1463)), (1, (138668 / 4389)), (4, (5 / 21)), (6, (1 / 3)), (15, (1 / 21))]

def x7Reduce12D3K1G3C6 : X7Evidence := .floor [(0, (2700 / 209)), (1, (8024 / 627)), (4, (1 / 4)), (6, (1 / 3)), (16, (1 / 24))]

def x7Reduce12D3K1G3C7 : X7Evidence := .floor [(1, (43595 / 112651)), (3, (15800 / 17787)), (4, (4761 / 23716)), (16, (1 / 24)), (17, (146 / 5929))]

def x7Reduce12D3K1G3C8 : X7Evidence := .floor [(1, (37 / 209)), (3, (2 / 3)), (4, (5573 / 22000)), (16, (3529 / 132000)), (17, (73 / 5500))]

def x7Reduce12D3K1G3C9 : X7Evidence := .floor [(1, (37 / 209)), (3, (2 / 3)), (4, (5573 / 22000)), (16, (3529 / 132000)), (17, (73 / 5500))]

def x7Reduce12D3K1G3 : ℕ → X7Evidence
  | 0 => x7Reduce12D3K1G3C0
  | 1 => x7Reduce12D3K1G3C0
  | 2 => x7Reduce12D3K1G3C0
  | 3 => x7Reduce12D3K1G3C1
  | 4 => x7Reduce12D3K1G3C2
  | 5 => x7Reduce12D3K1G3C3
  | 6 => x7Reduce12D3K1G3C4
  | 7 => x7Reduce12D3K1G3C5
  | 8 => x7Reduce12D3K1G3C6
  | 9 => x7Reduce12D3K1G3C7
  | 10 => x7Reduce12D3K1G3C8
  | 11 => x7Reduce12D3K1G3C9
  | _ => .floor []

def x7Reduce12D3K1G1C0 : X7Evidence := .floor [(0, (145600 / 627)), (1, (48508 / 209)), (4, (1 / 9)), (6, (1 / 3)), (10, (1 / 9))]

def x7Reduce12D3K1G1C1 : X7Evidence := .floor [(0, (35600 / 627)), (1, (35524 / 627)), (4, (2 / 9)), (6, (1 / 3)), (11, (1 / 18))]

def x7Reduce12D3K1G1C2 : X7Evidence := .floor [(0, (89620 / 1757481)), (3, (6856 / 92499)), (4, (67373 / 277497)), (6, (1 / 3)), (12, (12563 / 277497))]

def x7Reduce12D3K1G1C3 : X7Evidence := .floor [(0, (103063 / 839553)), (3, (39422 / 220935)), (4, (195809 / 662805)), (6, (35956 / 220935)), (12, (12563 / 662805))]

def x7Reduce12D3K1G1 : ℕ → X7Evidence
  | 0 => x7Reduce12D3K1G1C0
  | 1 => x7Reduce12D3K1G1C0
  | 2 => x7Reduce12D3K1G1C0
  | 3 => x7Reduce12D3K1G1C0
  | 4 => x7Reduce12D3K1G1C1
  | 5 => x7Reduce12D3K1G1C1
  | 6 => x7Reduce12D3K1G1C1
  | 7 => x7Reduce12D3K1G1C2
  | 8 => x7Reduce12D3K1G1C2
  | 9 => x7Reduce12D3K1G1C2
  | 10 => x7Reduce12D3K1G1C3
  | 11 => x7Reduce12D3K1G1C3
  | _ => .floor []

def x7Reduce12D4K1G4C0 : X7Evidence := .floor [(0, (27095 / 133988)), (3, (857 / 349074)), (4, (172823 / 698148)), (6, (1 / 4)), (10, (857 / 698148))]

def x7Reduce12D4K1G4C1 : X7Evidence := .floor [(0, (4627215 / 23074436)), (3, (2571 / 607222)), (4, (300183 / 1214444)), (6, (1 / 4)), (11, (857 / 607222))]

def x7Reduce12D4K1G4C2 : X7Evidence := .floor [(0, (972405 / 4904812)), (3, (857 / 129074)), (4, (15920 / 64537)), (6, (1 / 4)), (12, (857 / 516296))]

def x7Reduce12D4K1G4C3 : X7Evidence := .floor [(0, (210135 / 1077604)), (3, (857 / 85074)), (4, (209257 / 850740)), (6, (1 / 4)), (13, (857 / 425370))]

def x7Reduce12D4K1G4C4 : X7Evidence := .floor [(0, (1207215 / 6354436)), (3, (2571 / 167222)), (4, (81897 / 334444)), (6, (1 / 4)), (14, (857 / 334444))]

def x7Reduce12D4K1G4C5 : X7Evidence := .floor [(0, (1676835 / 9253684)), (3, (5999 / 243518)), (4, (118331 / 487036)), (6, (1 / 4)), (15, (857 / 243518))]

def x7Reduce12D4K1G4C6 : X7Evidence := .floor [(0, (39135 / 241604)), (3, (857 / 19074)), (4, (18217 / 76296)), (6, (1 / 4)), (16, (857 / 152592))]

def x7Reduce12D4K1G4C7 : X7Evidence := .floor [(1, (5557 / 27588)), (3, (80 / 121)), (4, (283 / 1452)), (6, (43 / 1452)), (16, (10 / 363))]

def x7Reduce12D4K1G4C8 : X7Evidence := .floor [(1, (5557 / 27588)), (3, (80 / 121)), (4, (283 / 1452)), (6, (43 / 1452)), (16, (10 / 363))]

def x7Reduce12D4K1G4C9 : X7Evidence := .floor [(1, (5557 / 27588)), (3, (80 / 121)), (4, (283 / 1452)), (6, (43 / 1452)), (16, (10 / 363))]

def x7Reduce12D4K1G4 : ℕ → X7Evidence
  | 0 => x7Reduce12D4K1G4C0
  | 1 => x7Reduce12D4K1G4C0
  | 2 => x7Reduce12D4K1G4C0
  | 3 => x7Reduce12D4K1G4C1
  | 4 => x7Reduce12D4K1G4C2
  | 5 => x7Reduce12D4K1G4C3
  | 6 => x7Reduce12D4K1G4C4
  | 7 => x7Reduce12D4K1G4C5
  | 8 => x7Reduce12D4K1G4C6
  | 9 => x7Reduce12D4K1G4C7
  | 10 => x7Reduce12D4K1G4C8
  | 11 => x7Reduce12D4K1G4C9
  | _ => .floor []

def x7Reduce12D5K1G5C0 : X7Evidence := .floor [(0, (483 / 418)), (1, (2279 / 2090)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce12D5K1G5C1 : X7Evidence := .floor [(0, (483 / 418)), (1, (2279 / 2090)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce12D5K1G5C2 : X7Evidence := .floor [(0, (483 / 418)), (1, (2279 / 2090)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce12D5K1G5C3 : X7Evidence := .floor [(0, (483 / 418)), (1, (2279 / 2090)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce12D5K1G5C4 : X7Evidence := .floor [(0, (483 / 418)), (1, (2279 / 2090)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce12D5K1G5C5 : X7Evidence := .floor [(0, (483 / 418)), (1, (2279 / 2090)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce12D5K1G5C6 : X7Evidence := .floor [(0, (483 / 418)), (1, (2279 / 2090)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce12D5K1G5C7 : X7Evidence := .floor [(0, (483 / 418)), (1, (2279 / 2090)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce12D5K1G5C8 : X7Evidence := .floor [(0, (483 / 418)), (1, (2279 / 2090)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce12D5K1G5C9 : X7Evidence := .floor [(0, (483 / 418)), (1, (2279 / 2090)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce12D5K1G5 : ℕ → X7Evidence
  | 0 => x7Reduce12D5K1G5C0
  | 1 => x7Reduce12D5K1G5C0
  | 2 => x7Reduce12D5K1G5C0
  | 3 => x7Reduce12D5K1G5C1
  | 4 => x7Reduce12D5K1G5C2
  | 5 => x7Reduce12D5K1G5C3
  | 6 => x7Reduce12D5K1G5C4
  | 7 => x7Reduce12D5K1G5C5
  | 8 => x7Reduce12D5K1G5C6
  | 9 => x7Reduce12D5K1G5C7
  | 10 => x7Reduce12D5K1G5C8
  | 11 => x7Reduce12D5K1G5C9
  | _ => .floor []

def x7Reduce12D5K1G1C0 : X7Evidence := .floor [(0, (483 / 418)), (1, (2279 / 2090)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce12D5K1G1C1 : X7Evidence := .floor [(0, (483 / 418)), (1, (2279 / 2090)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce12D5K1G1C2 : X7Evidence := .floor [(0, (483 / 418)), (1, (2279 / 2090)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce12D5K1G1 : ℕ → X7Evidence
  | 0 => x7Reduce12D5K1G1C0
  | 1 => x7Reduce12D5K1G1C0
  | 2 => x7Reduce12D5K1G1C0
  | 3 => x7Reduce12D5K1G1C0
  | 4 => x7Reduce12D5K1G1C0
  | 5 => x7Reduce12D5K1G1C0
  | 6 => x7Reduce12D5K1G1C1
  | 7 => x7Reduce12D5K1G1C1
  | 8 => x7Reduce12D5K1G1C1
  | 9 => x7Reduce12D5K1G1C1
  | 10 => x7Reduce12D5K1G1C1
  | 11 => x7Reduce12D5K1G1C2
  | _ => .floor []

def x7Reduce12Cases : X7Type → ℕ → X7Evidence
  | ⟨1, 2, 0⟩ => x7Reduce12D1K2G1
  | ⟨1, 5, 0⟩ => x7Reduce12D1K5G1
  | ⟨2, 1, 0⟩ => x7Reduce12D2K1G2
  | ⟨2, 1, 1⟩ => x7Reduce12D2K1G1
  | ⟨2, 2, 0⟩ => x7Reduce12D2K2G2
  | ⟨2, 2, 1⟩ => x7Reduce12D2K2G1
  | ⟨3, 1, 0⟩ => x7Reduce12D3K1G3
  | ⟨3, 1, 1⟩ => x7Reduce12D3K1G1
  | ⟨3, 1, 2⟩ => x7Reduce12D3K1G1
  | ⟨4, 1, 0⟩ => x7Reduce12D4K1G4
  | ⟨5, 1, 0⟩ => x7Reduce12D5K1G5
  | ⟨5, 1, 1⟩ => x7Reduce12D5K1G1
  | ⟨5, 1, 2⟩ => x7Reduce12D5K1G1
  | ⟨5, 1, 3⟩ => x7Reduce12D5K1G1
  | ⟨5, 1, 4⟩ => x7Reduce12D5K1G1
  | _ => fun _ => .floor []

theorem x7Reduce12Cases_ok : ∀ ty ∈ x7NonSurvivors, ∀ q ≤ 11,
    (x7Reduce12Cases ty q).ok x7Reduce12Cell ty q = true := by
  intro ty hty q hq
  simp only [x7NonSurvivors, List.mem_cons, List.not_mem_nil, or_false] at hty
  rcases hty with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> interval_cases q <;> decide +kernel

def x7Reduce12Strip : X7Strip x7NonSurvivors := ⟨x7Reduce12Cell, x7Reduce12Cases, x7Reduce12Cases_ok⟩

end Erdos361.Certificates.Row24Signed
