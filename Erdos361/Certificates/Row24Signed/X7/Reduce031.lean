module

public import Erdos361.Certificates.Row24Signed.X7Checker
import Mathlib.Tactic.IntervalCases

/-! # Donor cuts for the lower packing reduction -/

@[expose] public section

namespace Erdos361.Certificates.Row24Signed

def x7Reduce31Cell : Cell := ⟨(4469 / 10080), (6709 / 15120), (-1 / 8), (1 / 2), (-1153541 / 5500000), (4914 / 6875), 0⟩

def x7Reduce31D1K2G1C0 : X7Evidence := .floor [(0, (26460 / 61721)), (2, 1), (4, (4741 / 11222)), (6, (5901 / 11222)), (10, (145 / 5611))]

def x7Reduce31D1K2G1C1 : X7Evidence := .floor [(0, (3771 / 22)), (1, (7533 / 44)), (2, (5 / 6)), (6, (2 / 3)), (11, (1 / 6))]

def x7Reduce31D1K2G1C2 : X7Evidence := .floor [(0, (4192 / 33)), (1, (1396 / 11)), (2, (2 / 3)), (6, (2 / 3)), (12, (1 / 6))]

def x7Reduce31D1K2G1C3 : X7Evidence := .floor [(0, (5455 / 66)), (1, (3635 / 44)), (2, (1 / 2)), (6, (2 / 3)), (13, (1 / 6))]

def x7Reduce31D1K2G1C4 : X7Evidence := .floor [(0, (421 / 11)), (1, (843 / 22)), (2, (1 / 3)), (6, (2 / 3)), (14, (1 / 6))]

def x7Reduce31D1K2G1C5 : X7Evidence := .floor [(1, (504 / 1045)), (2, (12 / 475)), (5, (403 / 1425)), (6, (451 / 475)), (15, (439 / 1425))]

def x7Reduce31D1K2G1C6 : X7Evidence := .floor [(0, (15292809 / 56958638)), (3, (478125 / 5178058)), (4, (925633 / 2589029)), (6, (621661 / 5178058)), (15, (245921 / 5178058))]

def x7Reduce31D1K2G1C7 : X7Evidence := .floor [(0, (15292809 / 56958638)), (3, (478125 / 5178058)), (4, (925633 / 2589029)), (6, (621661 / 5178058)), (15, (245921 / 5178058))]

def x7Reduce31D1K2G1 : ℕ → X7Evidence
  | 0 => x7Reduce31D1K2G1C0
  | 1 => x7Reduce31D1K2G1C0
  | 2 => x7Reduce31D1K2G1C0
  | 3 => x7Reduce31D1K2G1C0
  | 4 => x7Reduce31D1K2G1C0
  | 5 => x7Reduce31D1K2G1C1
  | 6 => x7Reduce31D1K2G1C2
  | 7 => x7Reduce31D1K2G1C3
  | 8 => x7Reduce31D1K2G1C4
  | 9 => x7Reduce31D1K2G1C5
  | 10 => x7Reduce31D1K2G1C6
  | 11 => x7Reduce31D1K2G1C7
  | _ => .floor []

def x7Reduce31D1K5G1C0 : X7Evidence := .floor [(0, (261499 / 171875)), (1, (22029 / 15625)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce31D1K5G1C1 : X7Evidence := .floor [(0, (261499 / 171875)), (1, (22029 / 15625)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce31D1K5G1 : ℕ → X7Evidence
  | 0 => x7Reduce31D1K5G1C0
  | 1 => x7Reduce31D1K5G1C0
  | 2 => x7Reduce31D1K5G1C0
  | 3 => x7Reduce31D1K5G1C0
  | 4 => x7Reduce31D1K5G1C0
  | 5 => x7Reduce31D1K5G1C0
  | 6 => x7Reduce31D1K5G1C0
  | 7 => x7Reduce31D1K5G1C0
  | 8 => x7Reduce31D1K5G1C0
  | 9 => x7Reduce31D1K5G1C0
  | 10 => x7Reduce31D1K5G1C0
  | 11 => x7Reduce31D1K5G1C1
  | _ => .floor []

def x7Reduce31D2K1G2C0 : X7Evidence := .floor [(0, (11331 / 22)), (1, (22653 / 44)), (2, (1 / 2)), (6, (1 / 2)), (10, (1 / 4))]

def x7Reduce31D2K1G2C1 : X7Evidence := .floor [(0, (19733 / 44)), (1, (39459 / 88)), (2, (1 / 4)), (6, (1 / 2)), (11, (1 / 4))]

def x7Reduce31D2K1G2C2 : X7Evidence := .floor [(0, (4201 / 11)), (1, (8403 / 22)), (6, (1 / 2)), (12, (1 / 4))]

def x7Reduce31D2K1G2C3 : X7Evidence := .floor [(0, (2689 / 11)), (1, (489 / 2)), (4, (1 / 10)), (6, (1 / 2)), (13, (1 / 5))]

def x7Reduce31D2K1G2C4 : X7Evidence := .floor [(0, (1681 / 11)), (1, (3363 / 22)), (4, (1 / 6)), (6, (1 / 2)), (14, (1 / 6))]

def x7Reduce31D2K1G2C5 : X7Evidence := .floor [(0, (961 / 11)), (1, (1923 / 22)), (4, (3 / 14)), (6, (1 / 2)), (15, (1 / 7))]

def x7Reduce31D2K1G2C6 : X7Evidence := .floor [(0, (421 / 11)), (1, (843 / 22)), (4, (1 / 4)), (6, (1 / 2)), (16, (1 / 8))]

def x7Reduce31D2K1G2C7 : X7Evidence := .floor [(0, (1 / 11)), (1, (3 / 22)), (4, (5 / 18)), (6, (1 / 2)), (17, (1 / 9))]

def x7Reduce31D2K1G2C8 : X7Evidence := .floor [(0, (1899107 / 7462268)), (3, (59375 / 678388)), (4, (640226 / 1526373)), (6, (93273 / 678388)), (17, (245921 / 6105492))]

def x7Reduce31D2K1G2C9 : X7Evidence := .floor [(0, (1899107 / 7462268)), (3, (59375 / 678388)), (4, (640226 / 1526373)), (6, (93273 / 678388)), (17, (245921 / 6105492))]

def x7Reduce31D2K1G2 : ℕ → X7Evidence
  | 0 => x7Reduce31D2K1G2C0
  | 1 => x7Reduce31D2K1G2C0
  | 2 => x7Reduce31D2K1G2C0
  | 3 => x7Reduce31D2K1G2C1
  | 4 => x7Reduce31D2K1G2C2
  | 5 => x7Reduce31D2K1G2C3
  | 6 => x7Reduce31D2K1G2C4
  | 7 => x7Reduce31D2K1G2C5
  | 8 => x7Reduce31D2K1G2C6
  | 9 => x7Reduce31D2K1G2C7
  | 10 => x7Reduce31D2K1G2C8
  | 11 => x7Reduce31D2K1G2C9
  | _ => .floor []

def x7Reduce31D2K1G1C0 : X7Evidence := .floor [(0, (11331 / 22)), (1, (22653 / 44)), (2, (1 / 2)), (6, (1 / 2)), (10, (1 / 4))]

def x7Reduce31D2K1G1C1 : X7Evidence := .floor [(0, (4201 / 11)), (1, (8403 / 22)), (6, (1 / 2)), (11, (1 / 4))]

def x7Reduce31D2K1G1C2 : X7Evidence := .floor [(0, (1681 / 11)), (1, (3363 / 22)), (4, (1 / 6)), (6, (1 / 2)), (12, (1 / 6))]

def x7Reduce31D2K1G1C3 : X7Evidence := .floor [(0, (421 / 11)), (1, (843 / 22)), (4, (1 / 4)), (6, (1 / 2)), (13, (1 / 8))]

def x7Reduce31D2K1G1C4 : X7Evidence := .shell [(0, (2167993 / 137500)), (1, (2202483 / 137500)), (3, (7 / 4))] [[(1, (337 / 1250)), (3, (1 / 4))], [(0, (6297039 / 2395756)), (3, (196875 / 217796)), (4, (1872187 / 435592)), (5, (565411 / 435592)), (7, (1612549 / 217796))], [(1, (8207 / 2750)), (3, (5 / 4)), (5, 1), (6, 1)], [(1, (1890 / 4631)), (2, (9 / 421)), (4, (8859 / 1684)), (5, (7175 / 1684)), (7, (1245 / 842))]]

def x7Reduce31D2K1G1C5 : X7Evidence := .floor [(0, (317 / 33)), (1, (205 / 22)), (4, (13 / 30)), (6, (1 / 6)), (14, (1 / 30))]

def x7Reduce31D2K1G1 : ℕ → X7Evidence
  | 0 => x7Reduce31D2K1G1C0
  | 1 => x7Reduce31D2K1G1C0
  | 2 => x7Reduce31D2K1G1C0
  | 3 => x7Reduce31D2K1G1C1
  | 4 => x7Reduce31D2K1G1C1
  | 5 => x7Reduce31D2K1G1C2
  | 6 => x7Reduce31D2K1G1C2
  | 7 => x7Reduce31D2K1G1C3
  | 8 => x7Reduce31D2K1G1C3
  | 9 => x7Reduce31D2K1G1C4
  | 10 => x7Reduce31D2K1G1C4
  | 11 => x7Reduce31D2K1G1C5
  | _ => .floor []

def x7Reduce31D2K2G2C0 : X7Evidence := .floor [(0, (12600 / 61721)), (4, (1396 / 5611)), (6, (1405 / 5611)), (10, (9 / 22444))]

def x7Reduce31D2K2G2C1 : X7Evidence := .floor [(0, (126899577 / 622991512)), (3, (28125 / 56635592)), (4, (14074523 / 56635592)), (6, (14187023 / 56635592)), (11, (28125 / 56635592))]

def x7Reduce31D2K2G2C2 : X7Evidence := .floor [(0, (48149577 / 237235262)), (3, (28125 / 21566842)), (4, (5349523 / 21566842)), (6, (5405773 / 21566842)), (12, (28125 / 43133684))]

def x7Reduce31D2K2G2C3 : X7Evidence := .floor [(0, (65698731 / 325949536)), (3, (84375 / 29631776)), (4, (7323569 / 29631776)), (6, (7436069 / 29631776)), (13, (28125 / 29631776))]

def x7Reduce31D2K2G2C4 : X7Evidence := .floor [(0, (8774577 / 44357137)), (3, (28125 / 4032467)), (4, (987023 / 4032467)), (6, (1015148 / 4032467)), (14, (28125 / 16129868))]

def x7Reduce31D2K2G2C5 : X7Evidence := .floor [(0, (899577 / 5781512)), (3, (28125 / 525592)), (4, (114523 / 525592)), (6, (137023 / 525592)), (15, (5625 / 525592))]

def x7Reduce31D2K2G2C6 : X7Evidence := .floor [(0, (20690271 / 113917276)), (3, (646875 / 10356116)), (4, (1252327 / 5178058)), (6, (2364029 / 10356116)), (15, (28125 / 10356116))]

def x7Reduce31D2K2G2C7 : X7Evidence := .floor [(0, (20690271 / 113917276)), (3, (646875 / 10356116)), (4, (1252327 / 5178058)), (6, (2364029 / 10356116)), (15, (28125 / 10356116))]

def x7Reduce31D2K2G2 : ℕ → X7Evidence
  | 0 => x7Reduce31D2K2G2C0
  | 1 => x7Reduce31D2K2G2C0
  | 2 => x7Reduce31D2K2G2C0
  | 3 => x7Reduce31D2K2G2C0
  | 4 => x7Reduce31D2K2G2C0
  | 5 => x7Reduce31D2K2G2C1
  | 6 => x7Reduce31D2K2G2C2
  | 7 => x7Reduce31D2K2G2C3
  | 8 => x7Reduce31D2K2G2C4
  | 9 => x7Reduce31D2K2G2C5
  | 10 => x7Reduce31D2K2G2C6
  | 11 => x7Reduce31D2K2G2C7
  | _ => .floor []

def x7Reduce31D2K2G1C0 : X7Evidence := .floor [(0, (12600 / 61721)), (4, (1396 / 5611)), (6, (1405 / 5611)), (10, (9 / 22444))]

def x7Reduce31D2K2G1C1 : X7Evidence := .floor [(0, (48149577 / 237235262)), (3, (28125 / 21566842)), (4, (5349523 / 21566842)), (6, (5405773 / 21566842)), (11, (28125 / 43133684))]

def x7Reduce31D2K2G1C2 : X7Evidence := .floor [(0, (8774577 / 44357137)), (3, (28125 / 4032467)), (4, (987023 / 4032467)), (6, (1015148 / 4032467)), (12, (28125 / 16129868))]

def x7Reduce31D2K2G1C3 : X7Evidence := .shell [(0, (2167993 / 137500)), (1, (2202483 / 137500)), (3, (7 / 4))] [[(1, (337 / 1250)), (3, (1 / 4))], [(0, (6297039 / 2395756)), (3, (196875 / 217796)), (4, (2307779 / 435592)), (5, (1872187 / 435592)), (7, (1612549 / 217796))], [(1, (6615 / 9064)), (2, (63 / 1648)), (5, (2123 / 3296)), (6, (11061 / 3296)), (7, (13407 / 1648))], [(1, (1890 / 4631)), (2, (9 / 421)), (4, (3807 / 1684)), (5, (8859 / 1684)), (7, (1245 / 842))]]

def x7Reduce31D2K2G1C4 : X7Evidence := .floor [(0, (3049389 / 15713434)), (3, (40625 / 1428494)), (4, (176218 / 714247)), (6, (343061 / 1428494)), (13, (3125 / 2856988))]

def x7Reduce31D2K2G1 : ℕ → X7Evidence
  | 0 => x7Reduce31D2K2G1C0
  | 1 => x7Reduce31D2K2G1C0
  | 2 => x7Reduce31D2K2G1C0
  | 3 => x7Reduce31D2K2G1C0
  | 4 => x7Reduce31D2K2G1C0
  | 5 => x7Reduce31D2K2G1C1
  | 6 => x7Reduce31D2K2G1C1
  | 7 => x7Reduce31D2K2G1C2
  | 8 => x7Reduce31D2K2G1C2
  | 9 => x7Reduce31D2K2G1C3
  | 10 => x7Reduce31D2K2G1C3
  | 11 => x7Reduce31D2K2G1C4
  | _ => .floor []

def x7Reduce31D3K1G3C0 : X7Evidence := .floor [(0, (11752 / 33)), (1, 356), (6, (1 / 3)), (10, (1 / 6))]

def x7Reduce31D3K1G3C1 : X7Evidence := .floor [(0, (6712 / 33)), (1, (2236 / 11)), (4, (1 / 9)), (6, (1 / 3)), (11, (1 / 9))]

def x7Reduce31D3K1G3C2 : X7Evidence := .floor [(0, (4192 / 33)), (1, (1396 / 11)), (4, (1 / 6)), (6, (1 / 3)), (12, (1 / 12))]

def x7Reduce31D3K1G3C3 : X7Evidence := .floor [(0, (2680 / 33)), (1, (892 / 11)), (4, (1 / 5)), (6, (1 / 3)), (13, (1 / 15))]

def x7Reduce31D3K1G3C4 : X7Evidence := .floor [(0, (152 / 3)), (1, (556 / 11)), (4, (2 / 9)), (6, (1 / 3)), (14, (1 / 18))]

def x7Reduce31D3K1G3C5 : X7Evidence := .floor [(0, (952 / 33)), (1, (316 / 11)), (4, (5 / 21)), (6, (1 / 3)), (15, (1 / 21))]

def x7Reduce31D3K1G3C6 : X7Evidence := .floor [(0, (412 / 33)), (1, (136 / 11)), (4, (1 / 4)), (6, (1 / 3)), (16, (1 / 24))]

def x7Reduce31D3K1G3C7 : X7Evidence := .floor [(0, (57116 / 587037)), (3, (12500 / 373569)), (4, (846661 / 3362121)), (6, (1 / 3)), (17, (137023 / 3362121))]

def x7Reduce31D3K1G3C8 : X7Evidence := .floor [(0, (2298919 / 11193402)), (3, (71875 / 1017582)), (4, (1389350 / 4579119)), (6, (202171 / 1017582)), (17, (137023 / 9158238))]

def x7Reduce31D3K1G3C9 : X7Evidence := .floor [(0, (2298919 / 11193402)), (3, (71875 / 1017582)), (4, (1389350 / 4579119)), (6, (202171 / 1017582)), (17, (137023 / 9158238))]

def x7Reduce31D3K1G3 : ℕ → X7Evidence
  | 0 => x7Reduce31D3K1G3C0
  | 1 => x7Reduce31D3K1G3C0
  | 2 => x7Reduce31D3K1G3C0
  | 3 => x7Reduce31D3K1G3C1
  | 4 => x7Reduce31D3K1G3C2
  | 5 => x7Reduce31D3K1G3C3
  | 6 => x7Reduce31D3K1G3C4
  | 7 => x7Reduce31D3K1G3C5
  | 8 => x7Reduce31D3K1G3C6
  | 9 => x7Reduce31D3K1G3C7
  | 10 => x7Reduce31D3K1G3C8
  | 11 => x7Reduce31D3K1G3C9
  | _ => .floor []

def x7Reduce31D3K1G1C0 : X7Evidence := .floor [(0, (6712 / 33)), (1, (2236 / 11)), (4, (1 / 9)), (6, (1 / 3)), (10, (1 / 9))]

def x7Reduce31D3K1G1C1 : X7Evidence := .floor [(0, (152 / 3)), (1, (556 / 11)), (4, (2 / 9)), (6, (1 / 3)), (11, (1 / 18))]

def x7Reduce31D3K1G1C2 : X7Evidence := .floor [(0, (57116 / 587037)), (3, (12500 / 373569)), (4, (846661 / 3362121)), (6, (1 / 3)), (12, (137023 / 3362121))]

def x7Reduce31D3K1G1C3 : X7Evidence := .floor [(0, (2298919 / 11193402)), (3, (71875 / 1017582)), (4, (1389350 / 4579119)), (6, (202171 / 1017582)), (12, (137023 / 9158238))]

def x7Reduce31D3K1G1 : ℕ → X7Evidence
  | 0 => x7Reduce31D3K1G1C0
  | 1 => x7Reduce31D3K1G1C0
  | 2 => x7Reduce31D3K1G1C0
  | 3 => x7Reduce31D3K1G1C0
  | 4 => x7Reduce31D3K1G1C1
  | 5 => x7Reduce31D3K1G1C1
  | 6 => x7Reduce31D3K1G1C1
  | 7 => x7Reduce31D3K1G1C2
  | 8 => x7Reduce31D3K1G1C2
  | 9 => x7Reduce31D3K1G1C2
  | 10 => x7Reduce31D3K1G1C3
  | 11 => x7Reduce31D3K1G1C3
  | _ => .floor []

def x7Reduce31D4K1G4C0 : X7Evidence := .floor [(0, (160389 / 785684)), (3, (3125 / 5499788)), (4, (685911 / 2749894)), (6, (1 / 4)), (10, (3125 / 10999576))]

def x7Reduce31D4K1G4C1 : X7Evidence := .floor [(0, (3042837 / 14927572)), (3, (9375 / 9499364)), (4, (2368591 / 9499364)), (6, (1 / 4)), (11, (3125 / 9499364))]

def x7Reduce31D4K1G4C2 : X7Evidence := .floor [(0, (213093 / 1047508)), (3, (3125 / 1999788)), (4, (996769 / 3999576)), (6, (1 / 4)), (12, (3125 / 7999152))]

def x7Reduce31D4K1G4C3 : X7Evidence := .floor [(0, (414279 / 2042524)), (3, (3125 / 1299788)), (4, (323697 / 1299788)), (6, (1 / 4)), (13, (625 / 1299788))]

def x7Reduce31D4K1G4C4 : X7Evidence := .floor [(0, (792837 / 3927572)), (3, (9375 / 2499364)), (4, (155429 / 624841)), (6, (1 / 4)), (14, (3125 / 4998728))]

def x7Reduce31D4K1G4C5 : X7Evidence := .floor [(0, (122217 / 610852)), (3, (3125 / 499788)), (4, (868379 / 3498516)), (6, (1 / 4)), (15, (3125 / 3498516))]

def x7Reduce31D4K1G4C6 : X7Evidence := .floor [(0, (76779 / 392524)), (3, (3125 / 249788)), (4, (246663 / 999152)), (6, (1 / 4)), (16, (3125 / 1998304))]

def x7Reduce31D4K1G4C7 : X7Evidence := .floor [(0, (128511 / 782716)), (3, (28125 / 498092)), (4, (118273 / 498092)), (6, (1 / 4)), (17, (3125 / 498092))]

def x7Reduce31D4K1G4C8 : X7Evidence := .floor [(0, (2698731 / 14924536)), (3, (84375 / 1356776)), (4, (41618 / 169597)), (6, (311069 / 1356776)), (17, (3125 / 1356776))]

def x7Reduce31D4K1G4C9 : X7Evidence := .floor [(0, (2698731 / 14924536)), (3, (84375 / 1356776)), (4, (41618 / 169597)), (6, (311069 / 1356776)), (17, (3125 / 1356776))]

def x7Reduce31D4K1G4 : ℕ → X7Evidence
  | 0 => x7Reduce31D4K1G4C0
  | 1 => x7Reduce31D4K1G4C0
  | 2 => x7Reduce31D4K1G4C0
  | 3 => x7Reduce31D4K1G4C1
  | 4 => x7Reduce31D4K1G4C2
  | 5 => x7Reduce31D4K1G4C3
  | 6 => x7Reduce31D4K1G4C4
  | 7 => x7Reduce31D4K1G4C5
  | 8 => x7Reduce31D4K1G4C6
  | 9 => x7Reduce31D4K1G4C7
  | 10 => x7Reduce31D4K1G4C8
  | 11 => x7Reduce31D4K1G4C9
  | _ => .floor []

def x7Reduce31D5K1G5C0 : X7Evidence := .floor [(0, (261499 / 171875)), (1, (22029 / 15625)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce31D5K1G5C1 : X7Evidence := .floor [(0, (261499 / 171875)), (1, (22029 / 15625)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce31D5K1G5C2 : X7Evidence := .floor [(0, (261499 / 171875)), (1, (22029 / 15625)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce31D5K1G5C3 : X7Evidence := .floor [(0, (261499 / 171875)), (1, (22029 / 15625)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce31D5K1G5C4 : X7Evidence := .floor [(0, (261499 / 171875)), (1, (22029 / 15625)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce31D5K1G5C5 : X7Evidence := .floor [(0, (261499 / 171875)), (1, (22029 / 15625)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce31D5K1G5C6 : X7Evidence := .floor [(0, (261499 / 171875)), (1, (22029 / 15625)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce31D5K1G5C7 : X7Evidence := .floor [(0, (261499 / 171875)), (1, (22029 / 15625)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce31D5K1G5C8 : X7Evidence := .floor [(0, (261499 / 171875)), (1, (22029 / 15625)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce31D5K1G5C9 : X7Evidence := .floor [(0, (261499 / 171875)), (1, (22029 / 15625)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce31D5K1G5 : ℕ → X7Evidence
  | 0 => x7Reduce31D5K1G5C0
  | 1 => x7Reduce31D5K1G5C0
  | 2 => x7Reduce31D5K1G5C0
  | 3 => x7Reduce31D5K1G5C1
  | 4 => x7Reduce31D5K1G5C2
  | 5 => x7Reduce31D5K1G5C3
  | 6 => x7Reduce31D5K1G5C4
  | 7 => x7Reduce31D5K1G5C5
  | 8 => x7Reduce31D5K1G5C6
  | 9 => x7Reduce31D5K1G5C7
  | 10 => x7Reduce31D5K1G5C8
  | 11 => x7Reduce31D5K1G5C9
  | _ => .floor []

def x7Reduce31D5K1G1C0 : X7Evidence := .floor [(0, (261499 / 171875)), (1, (22029 / 15625)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce31D5K1G1C1 : X7Evidence := .floor [(0, (261499 / 171875)), (1, (22029 / 15625)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce31D5K1G1C2 : X7Evidence := .floor [(0, (261499 / 171875)), (1, (22029 / 15625)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce31D5K1G1 : ℕ → X7Evidence
  | 0 => x7Reduce31D5K1G1C0
  | 1 => x7Reduce31D5K1G1C0
  | 2 => x7Reduce31D5K1G1C0
  | 3 => x7Reduce31D5K1G1C0
  | 4 => x7Reduce31D5K1G1C0
  | 5 => x7Reduce31D5K1G1C0
  | 6 => x7Reduce31D5K1G1C1
  | 7 => x7Reduce31D5K1G1C1
  | 8 => x7Reduce31D5K1G1C1
  | 9 => x7Reduce31D5K1G1C1
  | 10 => x7Reduce31D5K1G1C1
  | 11 => x7Reduce31D5K1G1C2
  | _ => .floor []

def x7Reduce31Cases : X7Type → ℕ → X7Evidence
  | ⟨1, 2, 0⟩ => x7Reduce31D1K2G1
  | ⟨1, 5, 0⟩ => x7Reduce31D1K5G1
  | ⟨2, 1, 0⟩ => x7Reduce31D2K1G2
  | ⟨2, 1, 1⟩ => x7Reduce31D2K1G1
  | ⟨2, 2, 0⟩ => x7Reduce31D2K2G2
  | ⟨2, 2, 1⟩ => x7Reduce31D2K2G1
  | ⟨3, 1, 0⟩ => x7Reduce31D3K1G3
  | ⟨3, 1, 1⟩ => x7Reduce31D3K1G1
  | ⟨3, 1, 2⟩ => x7Reduce31D3K1G1
  | ⟨4, 1, 0⟩ => x7Reduce31D4K1G4
  | ⟨5, 1, 0⟩ => x7Reduce31D5K1G5
  | ⟨5, 1, 1⟩ => x7Reduce31D5K1G1
  | ⟨5, 1, 2⟩ => x7Reduce31D5K1G1
  | ⟨5, 1, 3⟩ => x7Reduce31D5K1G1
  | ⟨5, 1, 4⟩ => x7Reduce31D5K1G1
  | _ => fun _ => .floor []

theorem x7Reduce31Cases_ok : ∀ ty ∈ x7NonSurvivors, ∀ q ≤ 11,
    (x7Reduce31Cases ty q).ok x7Reduce31Cell ty q = true := by
  intro ty hty q hq
  simp only [x7NonSurvivors, List.mem_cons, List.not_mem_nil, or_false] at hty
  rcases hty with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> interval_cases q <;> decide +kernel

def x7Reduce31Strip : X7Strip x7NonSurvivors := ⟨x7Reduce31Cell, x7Reduce31Cases, x7Reduce31Cases_ok⟩

end Erdos361.Certificates.Row24Signed
