module

public import Erdos361.Certificates.Row24Signed.X7Checker
import Mathlib.Tactic.IntervalCases

/-! # Donor cuts for the lower packing reduction -/

@[expose] public section

namespace Erdos361.Certificates.Row24Signed

def x7Reduce27Cell : Cell := ⟨(3349 / 7560), (107179 / 241920), (-1 / 8), (1 / 2), (-107303 / 500000), (2268 / 3125), 0⟩

def x7Reduce27D1K2G1C0 : X7Evidence := .floor [(0, (19845 / 46321)), (2, 1), (4, (3551 / 8422)), (6, (4431 / 8422)), (10, (110 / 4211))]

def x7Reduce27D1K2G1C1 : X7Evidence := .floor [(0, (60201 / 44)), (1, 1368), (2, (5 / 6)), (6, (2 / 3)), (11, (1 / 6))]

def x7Reduce27D1K2G1C2 : X7Evidence := .floor [(0, (33476 / 33)), (1, (33472 / 33)), (2, (2 / 3)), (6, (2 / 3)), (12, (1 / 6))]

def x7Reduce27D1K2G1C3 : X7Evidence := .floor [(0, (87205 / 132)), (1, (21800 / 33)), (2, (1 / 2)), (6, (2 / 3)), (13, (1 / 6))]

def x7Reduce27D1K2G1C4 : X7Evidence := .floor [(0, (6751 / 22)), (1, (3376 / 11)), (2, (1 / 3)), (6, (2 / 3)), (14, (1 / 6))]

def x7Reduce27D1K2G1C5 : X7Evidence := .floor [(1, (8064 / 18535)), (2, (372 / 8425)), (5, (6193 / 25275)), (6, (7681 / 8425)), (15, (7309 / 25275))]

def x7Reduce27D1K2G1C6 : X7Evidence := .floor [(0, (45647091 / 177258334)), (3, (956250 / 8057197)), (4, (5705863 / 16114394)), (6, (1786973 / 16114394)), (15, (391889 / 8057197))]

def x7Reduce27D1K2G1C7 : X7Evidence := .floor [(0, (45647091 / 177258334)), (3, (956250 / 8057197)), (4, (5705863 / 16114394)), (6, (1786973 / 16114394)), (15, (391889 / 8057197))]

def x7Reduce27D1K2G1 : ℕ → X7Evidence
  | 0 => x7Reduce27D1K2G1C0
  | 1 => x7Reduce27D1K2G1C0
  | 2 => x7Reduce27D1K2G1C0
  | 3 => x7Reduce27D1K2G1C0
  | 4 => x7Reduce27D1K2G1C0
  | 5 => x7Reduce27D1K2G1C1
  | 6 => x7Reduce27D1K2G1C2
  | 7 => x7Reduce27D1K2G1C3
  | 8 => x7Reduce27D1K2G1C4
  | 9 => x7Reduce27D1K2G1C5
  | 10 => x7Reduce27D1K2G1C6
  | 11 => x7Reduce27D1K2G1C7
  | _ => .floor []

def x7Reduce27D1K5G1C0 : X7Evidence := .floor [(0, (1803914 / 171875)), (1, (1785112 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce27D1K5G1C1 : X7Evidence := .floor [(0, (1803914 / 171875)), (1, (1785112 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce27D1K5G1 : ℕ → X7Evidence
  | 0 => x7Reduce27D1K5G1C0
  | 1 => x7Reduce27D1K5G1C0
  | 2 => x7Reduce27D1K5G1C0
  | 3 => x7Reduce27D1K5G1C0
  | 4 => x7Reduce27D1K5G1C0
  | 5 => x7Reduce27D1K5G1C0
  | 6 => x7Reduce27D1K5G1C0
  | 7 => x7Reduce27D1K5G1C0
  | 8 => x7Reduce27D1K5G1C0
  | 9 => x7Reduce27D1K5G1C0
  | 10 => x7Reduce27D1K5G1C0
  | 11 => x7Reduce27D1K5G1C1
  | _ => .floor []

def x7Reduce27D2K1G2C0 : X7Evidence := .floor [(0, (181161 / 44)), (1, (45288 / 11)), (2, (1 / 2)), (6, (1 / 2)), (10, (1 / 4))]

def x7Reduce27D2K1G2C1 : X7Evidence := .floor [(0, (28693 / 8)), (1, (39452 / 11)), (2, (1 / 4)), (6, (1 / 2)), (11, (1 / 4))]

def x7Reduce27D2K1G2C2 : X7Evidence := .floor [(0, (67231 / 22)), (1, 3056), (6, (1 / 2)), (12, (1 / 4))]

def x7Reduce27D2K1G2C3 : X7Evidence := .floor [(0, (43039 / 22)), (1, (21520 / 11)), (4, (1 / 10)), (6, (1 / 2)), (13, (1 / 5))]

def x7Reduce27D2K1G2C4 : X7Evidence := .floor [(0, (26911 / 22)), (1, (13456 / 11)), (4, (1 / 6)), (6, (1 / 2)), (14, (1 / 6))]

def x7Reduce27D2K1G2C5 : X7Evidence := .floor [(0, (15391 / 22)), (1, (7696 / 11)), (4, (3 / 14)), (6, (1 / 2)), (15, (1 / 7))]

def x7Reduce27D2K1G2C6 : X7Evidence := .floor [(0, (6751 / 22)), (1, (3376 / 11)), (4, (1 / 4)), (6, (1 / 2)), (16, (1 / 8))]

def x7Reduce27D2K1G2C7 : X7Evidence := .floor [(0, (31 / 22)), (1, (16 / 11)), (4, (5 / 18)), (6, (1 / 2)), (17, (1 / 9))]

def x7Reduce27D2K1G2C8 : X7Evidence := .floor [(0, (5668593 / 23252174)), (3, (118750 / 1056917)), (4, (7944697 / 19024506)), (6, (273139 / 2113834)), (17, (391889 / 9512253))]

def x7Reduce27D2K1G2C9 : X7Evidence := .floor [(0, (5668593 / 23252174)), (3, (118750 / 1056917)), (4, (7944697 / 19024506)), (6, (273139 / 2113834)), (17, (391889 / 9512253))]

def x7Reduce27D2K1G2 : ℕ → X7Evidence
  | 0 => x7Reduce27D2K1G2C0
  | 1 => x7Reduce27D2K1G2C0
  | 2 => x7Reduce27D2K1G2C0
  | 3 => x7Reduce27D2K1G2C1
  | 4 => x7Reduce27D2K1G2C2
  | 5 => x7Reduce27D2K1G2C3
  | 6 => x7Reduce27D2K1G2C4
  | 7 => x7Reduce27D2K1G2C5
  | 8 => x7Reduce27D2K1G2C6
  | 9 => x7Reduce27D2K1G2C7
  | 10 => x7Reduce27D2K1G2C8
  | 11 => x7Reduce27D2K1G2C9
  | _ => .floor []

def x7Reduce27D2K1G1C0 : X7Evidence := .floor [(0, (181161 / 44)), (1, (45288 / 11)), (2, (1 / 2)), (6, (1 / 2)), (10, (1 / 4))]

def x7Reduce27D2K1G1C1 : X7Evidence := .floor [(0, (67231 / 22)), (1, 3056), (6, (1 / 2)), (11, (1 / 4))]

def x7Reduce27D2K1G1C2 : X7Evidence := .floor [(0, (26911 / 22)), (1, (13456 / 11)), (4, (1 / 6)), (6, (1 / 2)), (12, (1 / 6))]

def x7Reduce27D2K1G1C3 : X7Evidence := .floor [(0, (6751 / 22)), (1, (3376 / 11)), (4, (1 / 4)), (6, (1 / 2)), (13, (1 / 8))]

def x7Reduce27D2K1G1C4 : X7Evidence := .shell [(0, (4464662 / 34375)), (1, (4473946 / 34375)), (3, (7 / 4))] [[(1, (9362 / 34375)), (3, (1 / 4))], [(0, (18795861 / 7384058)), (3, (393750 / 335639)), (4, (5589641 / 1342556)), (5, (1561973 / 1342556)), (7, (5150807 / 671278))], [(1, (20612 / 6875)), (3, (5 / 4)), (5, 1), (6, 1)], [(1, (30240 / 74261)), (2, (279 / 6751)), (4, (142329 / 27004)), (5, (115325 / 27004)), (7, (19695 / 13502))]]

def x7Reduce27D2K1G1C5 : X7Evidence := .floor [(0, (4787 / 66)), (1, (2384 / 33)), (4, (13 / 30)), (6, (1 / 6)), (14, (1 / 30))]

def x7Reduce27D2K1G1 : ℕ → X7Evidence
  | 0 => x7Reduce27D2K1G1C0
  | 1 => x7Reduce27D2K1G1C0
  | 2 => x7Reduce27D2K1G1C0
  | 3 => x7Reduce27D2K1G1C1
  | 4 => x7Reduce27D2K1G1C1
  | 5 => x7Reduce27D2K1G1C2
  | 6 => x7Reduce27D2K1G1C2
  | 7 => x7Reduce27D2K1G1C3
  | 8 => x7Reduce27D2K1G1C3
  | 9 => x7Reduce27D2K1G1C4
  | 10 => x7Reduce27D2K1G1C4
  | 11 => x7Reduce27D2K1G1C5
  | _ => .floor []

def x7Reduce27D2K2G2C0 : X7Evidence := .floor [(0, (9450 / 46321)), (4, (1046 / 4211)), (6, (1055 / 4211)), (10, (9 / 16844))]

def x7Reduce27D2K2G2C1 : X7Evidence := .floor [(0, (380685123 / 1871568116)), (3, (28125 / 42535639)), (4, (42198139 / 170142556)), (6, (42648139 / 170142556)), (11, (28125 / 42535639))]

def x7Reduce27D2K2G2C2 : X7Evidence := .floor [(0, (144435123 / 713543116)), (3, (28125 / 16216889)), (4, (16048139 / 64867556)), (6, (16273139 / 64867556)), (12, (28125 / 32433778))]

def x7Reduce27D2K2G2C3 : X7Evidence := .floor [(0, (197055369 / 982604348)), (3, (84375 / 22331917)), (4, (21994417 / 89327668)), (6, (22444417 / 89327668)), (13, (28125 / 22331917))]

def x7Reduce27D2K2G2C4 : X7Evidence := .floor [(0, (26310123 / 134530616)), (3, (28125 / 3057514)), (4, (2973139 / 12230056)), (6, (3085639 / 12230056)), (14, (28125 / 12230056))]

def x7Reduce27D2K2G2C5 : X7Evidence := .floor [(0, (2685123 / 18728116)), (3, (28125 / 425639)), (4, (358139 / 1702556)), (6, (448139 / 1702556)), (15, (5625 / 425639))]

def x7Reduce27D2K2G2C6 : X7Evidence := .floor [(0, (61757829 / 354516668)), (3, (646875 / 8057197)), (4, (7719697 / 32228788)), (6, (7157197 / 32228788)), (15, (28125 / 8057197))]

def x7Reduce27D2K2G2C7 : X7Evidence := .floor [(0, (61757829 / 354516668)), (3, (646875 / 8057197)), (4, (7719697 / 32228788)), (6, (7157197 / 32228788)), (15, (28125 / 8057197))]

def x7Reduce27D2K2G2 : ℕ → X7Evidence
  | 0 => x7Reduce27D2K2G2C0
  | 1 => x7Reduce27D2K2G2C0
  | 2 => x7Reduce27D2K2G2C0
  | 3 => x7Reduce27D2K2G2C0
  | 4 => x7Reduce27D2K2G2C0
  | 5 => x7Reduce27D2K2G2C1
  | 6 => x7Reduce27D2K2G2C2
  | 7 => x7Reduce27D2K2G2C3
  | 8 => x7Reduce27D2K2G2C4
  | 9 => x7Reduce27D2K2G2C5
  | 10 => x7Reduce27D2K2G2C6
  | 11 => x7Reduce27D2K2G2C7
  | _ => .floor []

def x7Reduce27D2K2G1C0 : X7Evidence := .floor [(0, (9450 / 46321)), (4, (1046 / 4211)), (6, (1055 / 4211)), (10, (9 / 16844))]

def x7Reduce27D2K2G1C1 : X7Evidence := .floor [(0, (144435123 / 713543116)), (3, (28125 / 16216889)), (4, (16048139 / 64867556)), (6, (16273139 / 64867556)), (11, (28125 / 32433778))]

def x7Reduce27D2K2G1C2 : X7Evidence := .floor [(0, (26310123 / 134530616)), (3, (28125 / 3057514)), (4, (2973139 / 12230056)), (6, (3085639 / 12230056)), (12, (28125 / 12230056))]

def x7Reduce27D2K2G1C3 : X7Evidence := .shell [(0, (4464662 / 34375)), (1, (4473946 / 34375)), (3, (7 / 4))] [[(1, (9362 / 34375)), (3, (1 / 4))], [(0, (18795861 / 7384058)), (3, (393750 / 335639)), (4, (6932197 / 1342556)), (5, (5589641 / 1342556)), (7, (5150807 / 671278))], [(1, (6615 / 8899)), (2, (1953 / 25888)), (5, (34313 / 51776)), (6, (172791 / 51776)), (7, (207717 / 25888))], [(1, (30240 / 74261)), (2, (279 / 6751)), (4, (61317 / 27004)), (5, (142329 / 27004)), (7, (19695 / 13502))]]

def x7Reduce27D2K2G1C4 : X7Evidence := .floor [(0, (9128511 / 47945612)), (3, (3125 / 83821)), (4, (1070923 / 4358692)), (6, (1033423 / 4358692)), (13, (3125 / 2179346))]

def x7Reduce27D2K2G1 : ℕ → X7Evidence
  | 0 => x7Reduce27D2K2G1C0
  | 1 => x7Reduce27D2K2G1C0
  | 2 => x7Reduce27D2K2G1C0
  | 3 => x7Reduce27D2K2G1C0
  | 4 => x7Reduce27D2K2G1C0
  | 5 => x7Reduce27D2K2G1C1
  | 6 => x7Reduce27D2K2G1C1
  | 7 => x7Reduce27D2K2G1C2
  | 8 => x7Reduce27D2K2G1C2
  | 9 => x7Reduce27D2K2G1C3
  | 10 => x7Reduce27D2K2G1C3
  | 11 => x7Reduce27D2K2G1C4
  | _ => .floor []

def x7Reduce27D3K1G3C0 : X7Evidence := .floor [(0, (93956 / 33)), (1, (93952 / 33)), (6, (1 / 3)), (10, (1 / 6))]

def x7Reduce27D3K1G3C1 : X7Evidence := .floor [(0, (4876 / 3)), (1, (53632 / 33)), (4, (1 / 9)), (6, (1 / 3)), (11, (1 / 9))]

def x7Reduce27D3K1G3C2 : X7Evidence := .floor [(0, (33476 / 33)), (1, (33472 / 33)), (4, (1 / 6)), (6, (1 / 3)), (12, (1 / 12))]

def x7Reduce27D3K1G3C3 : X7Evidence := .floor [(0, (21380 / 33)), (1, (21376 / 33)), (4, (1 / 5)), (6, (1 / 3)), (13, (1 / 15))]

def x7Reduce27D3K1G3C4 : X7Evidence := .floor [(0, (13316 / 33)), (1, (13312 / 33)), (4, (2 / 9)), (6, (1 / 3)), (14, (1 / 18))]

def x7Reduce27D3K1G3C5 : X7Evidence := .floor [(0, (7556 / 33)), (1, (7552 / 33)), (4, (5 / 21)), (6, (1 / 3)), (15, (1 / 21))]

def x7Reduce27D3K1G3C6 : X7Evidence := .floor [(0, (3236 / 33)), (1, (3232 / 33)), (4, (1 / 4)), (6, (1 / 3)), (16, (1 / 24))]

def x7Reduce27D3K1G3C7 : X7Evidence := .floor [(0, (56828 / 625647)), (3, (50000 / 1194417)), (4, (2686973 / 10749753)), (6, (1 / 3)), (17, (448139 / 10749753))]

def x7Reduce27D3K1G3C8 : X7Evidence := .floor [(0, (2287327 / 11626087)), (3, (287500 / 3170751)), (4, (8615975 / 28536759)), (6, (202926 / 1056917)), (17, (448139 / 28536759))]

def x7Reduce27D3K1G3C9 : X7Evidence := .floor [(0, (2287327 / 11626087)), (3, (287500 / 3170751)), (4, (8615975 / 28536759)), (6, (202926 / 1056917)), (17, (448139 / 28536759))]

def x7Reduce27D3K1G3 : ℕ → X7Evidence
  | 0 => x7Reduce27D3K1G3C0
  | 1 => x7Reduce27D3K1G3C0
  | 2 => x7Reduce27D3K1G3C0
  | 3 => x7Reduce27D3K1G3C1
  | 4 => x7Reduce27D3K1G3C2
  | 5 => x7Reduce27D3K1G3C3
  | 6 => x7Reduce27D3K1G3C4
  | 7 => x7Reduce27D3K1G3C5
  | 8 => x7Reduce27D3K1G3C6
  | 9 => x7Reduce27D3K1G3C7
  | 10 => x7Reduce27D3K1G3C8
  | 11 => x7Reduce27D3K1G3C9
  | _ => .floor []

def x7Reduce27D3K1G1C0 : X7Evidence := .floor [(0, (4876 / 3)), (1, (53632 / 33)), (4, (1 / 9)), (6, (1 / 3)), (10, (1 / 9))]

def x7Reduce27D3K1G1C1 : X7Evidence := .floor [(0, (13316 / 33)), (1, (13312 / 33)), (4, (2 / 9)), (6, (1 / 3)), (11, (1 / 18))]

def x7Reduce27D3K1G1C2 : X7Evidence := .floor [(0, (56828 / 625647)), (3, (50000 / 1194417)), (4, (2686973 / 10749753)), (6, (1 / 3)), (12, (448139 / 10749753))]

def x7Reduce27D3K1G1C3 : X7Evidence := .floor [(0, (2287327 / 11626087)), (3, (287500 / 3170751)), (4, (8615975 / 28536759)), (6, (202926 / 1056917)), (12, (448139 / 28536759))]

def x7Reduce27D3K1G1 : ℕ → X7Evidence
  | 0 => x7Reduce27D3K1G1C0
  | 1 => x7Reduce27D3K1G1C0
  | 2 => x7Reduce27D3K1G1C0
  | 3 => x7Reduce27D3K1G1C0
  | 4 => x7Reduce27D3K1G1C1
  | 5 => x7Reduce27D3K1G1C1
  | 6 => x7Reduce27D3K1G1C1
  | 7 => x7Reduce27D3K1G1C2
  | 8 => x7Reduce27D3K1G1C2
  | 9 => x7Reduce27D3K1G1C2
  | 10 => x7Reduce27D3K1G1C3
  | 11 => x7Reduce27D3K1G1C3
  | _ => .floor []

def x7Reduce27D4K1G4C0 : X7Evidence := .floor [(0, (196023 / 960916)), (3, (3125 / 4127571)), (4, (4115071 / 16510284)), (6, (1 / 4)), (10, (3125 / 8255142))]

def x7Reduce27D4K1G4C1 : X7Evidence := .floor [(0, (3042621 / 14944732)), (3, (3125 / 2377571)), (4, (7107713 / 28530852)), (6, (1 / 4)), (11, (3125 / 7132713))]

def x7Reduce27D4K1G4C2 : X7Evidence := .floor [(0, (639207 / 3148244)), (3, (3125 / 1502571)), (4, (1496321 / 6010284)), (6, (1 / 4)), (12, (3125 / 6010284))]

def x7Reduce27D4K1G4C3 : X7Evidence := .floor [(0, (138069 / 682748)), (3, (3125 / 977571)), (4, (972571 / 3910284)), (6, (1 / 4)), (13, (625 / 977571))]

def x7Reduce27D4K1G4C4 : X7Evidence := .floor [(0, (792621 / 3944732)), (3, (3125 / 627571)), (4, (1870213 / 7530852)), (6, (1 / 4)), (14, (3125 / 3765426))]

def x7Reduce27D4K1G4C5 : X7Evidence := .floor [(0, (1099449 / 5537708)), (3, (3125 / 377571)), (4, (2617997 / 10571988)), (6, (1 / 4)), (15, (3125 / 2642997))]

def x7Reduce27D4K1G4C6 : X7Evidence := .floor [(0, (25569 / 132748)), (3, (3125 / 190071)), (4, (93473 / 380142)), (6, (1 / 4)), (16, (3125 / 1520568))]

def x7Reduce27D4K1G4C7 : X7Evidence := .floor [(0, (127863 / 834196)), (3, (9375 / 132713)), (4, (373139 / 1592556)), (6, (1 / 4)), (17, (3125 / 398139))]

def x7Reduce27D4K1G4C8 : X7Evidence := .floor [(0, (8055369 / 46504348)), (3, (84375 / 1056917)), (4, (1031917 / 4227668)), (6, (944417 / 4227668)), (17, (3125 / 1056917))]

def x7Reduce27D4K1G4C9 : X7Evidence := .floor [(0, (8055369 / 46504348)), (3, (84375 / 1056917)), (4, (1031917 / 4227668)), (6, (944417 / 4227668)), (17, (3125 / 1056917))]

def x7Reduce27D4K1G4 : ℕ → X7Evidence
  | 0 => x7Reduce27D4K1G4C0
  | 1 => x7Reduce27D4K1G4C0
  | 2 => x7Reduce27D4K1G4C0
  | 3 => x7Reduce27D4K1G4C1
  | 4 => x7Reduce27D4K1G4C2
  | 5 => x7Reduce27D4K1G4C3
  | 6 => x7Reduce27D4K1G4C4
  | 7 => x7Reduce27D4K1G4C5
  | 8 => x7Reduce27D4K1G4C6
  | 9 => x7Reduce27D4K1G4C7
  | 10 => x7Reduce27D4K1G4C8
  | 11 => x7Reduce27D4K1G4C9
  | _ => .floor []

def x7Reduce27D5K1G5C0 : X7Evidence := .floor [(0, (1803914 / 171875)), (1, (1785112 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce27D5K1G5C1 : X7Evidence := .floor [(0, (1803914 / 171875)), (1, (1785112 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce27D5K1G5C2 : X7Evidence := .floor [(0, (1803914 / 171875)), (1, (1785112 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce27D5K1G5C3 : X7Evidence := .floor [(0, (1803914 / 171875)), (1, (1785112 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce27D5K1G5C4 : X7Evidence := .floor [(0, (1803914 / 171875)), (1, (1785112 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce27D5K1G5C5 : X7Evidence := .floor [(0, (1803914 / 171875)), (1, (1785112 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce27D5K1G5C6 : X7Evidence := .floor [(0, (1803914 / 171875)), (1, (1785112 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce27D5K1G5C7 : X7Evidence := .floor [(0, (1803914 / 171875)), (1, (1785112 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce27D5K1G5C8 : X7Evidence := .floor [(0, (1803914 / 171875)), (1, (1785112 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce27D5K1G5C9 : X7Evidence := .floor [(0, (1803914 / 171875)), (1, (1785112 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce27D5K1G5 : ℕ → X7Evidence
  | 0 => x7Reduce27D5K1G5C0
  | 1 => x7Reduce27D5K1G5C0
  | 2 => x7Reduce27D5K1G5C0
  | 3 => x7Reduce27D5K1G5C1
  | 4 => x7Reduce27D5K1G5C2
  | 5 => x7Reduce27D5K1G5C3
  | 6 => x7Reduce27D5K1G5C4
  | 7 => x7Reduce27D5K1G5C5
  | 8 => x7Reduce27D5K1G5C6
  | 9 => x7Reduce27D5K1G5C7
  | 10 => x7Reduce27D5K1G5C8
  | 11 => x7Reduce27D5K1G5C9
  | _ => .floor []

def x7Reduce27D5K1G1C0 : X7Evidence := .floor [(0, (1803914 / 171875)), (1, (1785112 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce27D5K1G1C1 : X7Evidence := .floor [(0, (1803914 / 171875)), (1, (1785112 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce27D5K1G1C2 : X7Evidence := .floor [(0, (1803914 / 171875)), (1, (1785112 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce27D5K1G1 : ℕ → X7Evidence
  | 0 => x7Reduce27D5K1G1C0
  | 1 => x7Reduce27D5K1G1C0
  | 2 => x7Reduce27D5K1G1C0
  | 3 => x7Reduce27D5K1G1C0
  | 4 => x7Reduce27D5K1G1C0
  | 5 => x7Reduce27D5K1G1C0
  | 6 => x7Reduce27D5K1G1C1
  | 7 => x7Reduce27D5K1G1C1
  | 8 => x7Reduce27D5K1G1C1
  | 9 => x7Reduce27D5K1G1C1
  | 10 => x7Reduce27D5K1G1C1
  | 11 => x7Reduce27D5K1G1C2
  | _ => .floor []

def x7Reduce27Cases : X7Type → ℕ → X7Evidence
  | ⟨1, 2, 0⟩ => x7Reduce27D1K2G1
  | ⟨1, 5, 0⟩ => x7Reduce27D1K5G1
  | ⟨2, 1, 0⟩ => x7Reduce27D2K1G2
  | ⟨2, 1, 1⟩ => x7Reduce27D2K1G1
  | ⟨2, 2, 0⟩ => x7Reduce27D2K2G2
  | ⟨2, 2, 1⟩ => x7Reduce27D2K2G1
  | ⟨3, 1, 0⟩ => x7Reduce27D3K1G3
  | ⟨3, 1, 1⟩ => x7Reduce27D3K1G1
  | ⟨3, 1, 2⟩ => x7Reduce27D3K1G1
  | ⟨4, 1, 0⟩ => x7Reduce27D4K1G4
  | ⟨5, 1, 0⟩ => x7Reduce27D5K1G5
  | ⟨5, 1, 1⟩ => x7Reduce27D5K1G1
  | ⟨5, 1, 2⟩ => x7Reduce27D5K1G1
  | ⟨5, 1, 3⟩ => x7Reduce27D5K1G1
  | ⟨5, 1, 4⟩ => x7Reduce27D5K1G1
  | _ => fun _ => .floor []

theorem x7Reduce27Cases_ok : ∀ ty ∈ x7NonSurvivors, ∀ q ≤ 11,
    (x7Reduce27Cases ty q).ok x7Reduce27Cell ty q = true := by
  intro ty hty q hq
  simp only [x7NonSurvivors, List.mem_cons, List.not_mem_nil, or_false] at hty
  rcases hty with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> interval_cases q <;> decide +kernel

def x7Reduce27Strip : X7Strip x7NonSurvivors := ⟨x7Reduce27Cell, x7Reduce27Cases, x7Reduce27Cases_ok⟩

end Erdos361.Certificates.Row24Signed
