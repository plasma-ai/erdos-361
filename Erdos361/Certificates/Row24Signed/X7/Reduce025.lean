module

public import Erdos361.Certificates.Row24Signed.X7Checker
import Mathlib.Tactic.IntervalCases

/-! # Donor cuts for the lower packing reduction -/

@[expose] public section

namespace Erdos361.Certificates.Row24Signed

def x7Reduce25Cell : Cell := ⟨(743 / 1680), (2677 / 6048), (-1 / 8), (1 / 2), (-2293697 / 11000000), (48951 / 68750), 0⟩

def x7Reduce25D1K2G1C0 : X7Evidence := .floor [(0, (4410 / 10307)), (2, 1), (4, (787 / 1874)), (6, (987 / 1874)), (10, (25 / 937))]

def x7Reduce25D1K2G1C1 : X7Evidence := .floor [(0, (7515 / 44)), (1, (3753 / 22)), (2, (5 / 6)), (6, (2 / 3)), (11, (1 / 6))]

def x7Reduce25D1K2G1C2 : X7Evidence := .floor [(0, (380 / 3)), (1, (1392 / 11)), (2, (2 / 3)), (6, (2 / 3)), (12, (1 / 6))]

def x7Reduce25D1K2G1C3 : X7Evidence := .floor [(0, (10895 / 132)), (1, (165 / 2)), (2, (1 / 2)), (6, (2 / 3)), (13, (1 / 6))]

def x7Reduce25D1K2G1C4 : X7Evidence := .floor [(0, (845 / 22)), (1, (423 / 11)), (2, (1 / 3)), (6, (2 / 3)), (14, (1 / 6))]

def x7Reduce25D1K2G1C5 : X7Evidence := .floor [(1, (1008 / 2453)), (2, (12 / 223)), (5, (151 / 669)), (6, (199 / 223)), (15, (187 / 669))]

def x7Reduce25D1K2G1C6 : X7Evidence := .floor [(0, (600663 / 2483338)), (3, (18750 / 112879)), (4, (78541 / 225758)), (6, (21311 / 225758)), (15, (5723 / 112879))]

def x7Reduce25D1K2G1C7 : X7Evidence := .floor [(0, (600663 / 2483338)), (3, (18750 / 112879)), (4, (78541 / 225758)), (6, (21311 / 225758)), (15, (5723 / 112879))]

def x7Reduce25D1K2G1 : ℕ → X7Evidence
  | 0 => x7Reduce25D1K2G1C0
  | 1 => x7Reduce25D1K2G1C0
  | 2 => x7Reduce25D1K2G1C0
  | 3 => x7Reduce25D1K2G1C0
  | 4 => x7Reduce25D1K2G1C0
  | 5 => x7Reduce25D1K2G1C1
  | 6 => x7Reduce25D1K2G1C2
  | 7 => x7Reduce25D1K2G1C3
  | 8 => x7Reduce25D1K2G1C4
  | 9 => x7Reduce25D1K2G1C5
  | 10 => x7Reduce25D1K2G1C6
  | 11 => x7Reduce25D1K2G1C7
  | _ => .floor []

def x7Reduce25D1K5G1C0 : X7Evidence := .floor [(0, (203959 / 171875)), (1, (33579 / 31250)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce25D1K5G1C1 : X7Evidence := .floor [(0, (203959 / 171875)), (1, (33579 / 31250)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce25D1K5G1 : ℕ → X7Evidence
  | 0 => x7Reduce25D1K5G1C0
  | 1 => x7Reduce25D1K5G1C0
  | 2 => x7Reduce25D1K5G1C0
  | 3 => x7Reduce25D1K5G1C0
  | 4 => x7Reduce25D1K5G1C0
  | 5 => x7Reduce25D1K5G1C0
  | 6 => x7Reduce25D1K5G1C0
  | 7 => x7Reduce25D1K5G1C0
  | 8 => x7Reduce25D1K5G1C0
  | 9 => x7Reduce25D1K5G1C0
  | 10 => x7Reduce25D1K5G1C0
  | 11 => x7Reduce25D1K5G1C1
  | _ => .floor []

def x7Reduce25D2K1G2C0 : X7Evidence := .floor [(0, (22635 / 44)), (1, (11313 / 22)), (2, (1 / 2)), (6, (1 / 2)), (10, (1 / 4))]

def x7Reduce25D2K1G2C1 : X7Evidence := .floor [(0, (39445 / 88)), (1, (19719 / 44)), (2, (1 / 4)), (6, (1 / 2)), (11, (1 / 4))]

def x7Reduce25D2K1G2C2 : X7Evidence := .floor [(0, (8405 / 22)), (1, (4203 / 11)), (6, (1 / 2)), (12, (1 / 4))]

def x7Reduce25D2K1G2C3 : X7Evidence := .floor [(0, (5381 / 22)), (1, (2691 / 11)), (4, (1 / 10)), (6, (1 / 2)), (13, (1 / 5))]

def x7Reduce25D2K1G2C4 : X7Evidence := .floor [(0, (3365 / 22)), (1, 153), (4, (1 / 6)), (6, (1 / 2)), (14, (1 / 6))]

def x7Reduce25D2K1G2C5 : X7Evidence := .floor [(0, (175 / 2)), (1, (963 / 11)), (4, (3 / 14)), (6, (1 / 2)), (15, (1 / 7))]

def x7Reduce25D2K1G2C6 : X7Evidence := .floor [(0, (845 / 22)), (1, (423 / 11)), (4, (1 / 4)), (6, (1 / 2)), (16, (1 / 8))]

def x7Reduce25D2K1G2C7 : X7Evidence := .floor [(0, (5 / 22)), (1, (3 / 11)), (4, (5 / 18)), (6, (1 / 2)), (17, (1 / 9))]

def x7Reduce25D2K1G2C8 : X7Evidence := .floor [(0, (3804199 / 16651118)), (3, (118750 / 756869)), (4, (1881443 / 4541214)), (6, (173123 / 1513738)), (17, (97291 / 2270607))]

def x7Reduce25D2K1G2C9 : X7Evidence := .floor [(0, (3804199 / 16651118)), (3, (118750 / 756869)), (4, (1881443 / 4541214)), (6, (173123 / 1513738)), (17, (97291 / 2270607))]

def x7Reduce25D2K1G2 : ℕ → X7Evidence
  | 0 => x7Reduce25D2K1G2C0
  | 1 => x7Reduce25D2K1G2C0
  | 2 => x7Reduce25D2K1G2C0
  | 3 => x7Reduce25D2K1G2C1
  | 4 => x7Reduce25D2K1G2C2
  | 5 => x7Reduce25D2K1G2C3
  | 6 => x7Reduce25D2K1G2C4
  | 7 => x7Reduce25D2K1G2C5
  | 8 => x7Reduce25D2K1G2C6
  | 9 => x7Reduce25D2K1G2C7
  | 10 => x7Reduce25D2K1G2C8
  | 11 => x7Reduce25D2K1G2C9
  | _ => .floor []

def x7Reduce25D2K1G1C0 : X7Evidence := .floor [(0, (22635 / 44)), (1, (11313 / 22)), (2, (1 / 2)), (6, (1 / 2)), (10, (1 / 4))]

def x7Reduce25D2K1G1C1 : X7Evidence := .floor [(0, (8405 / 22)), (1, (4203 / 11)), (6, (1 / 2)), (11, (1 / 4))]

def x7Reduce25D2K1G1C2 : X7Evidence := .floor [(0, (3365 / 22)), (1, 153), (4, (1 / 6)), (6, (1 / 2)), (12, (1 / 6))]

def x7Reduce25D2K1G1C3 : X7Evidence := .floor [(0, (845 / 22)), (1, (423 / 11)), (4, (1 / 4)), (6, (1 / 2)), (13, (1 / 8))]

def x7Reduce25D2K1G1C4 : X7Evidence := .shell [(0, (2271463 / 137500)), (1, (4610583 / 275000)), (3, (7 / 4))] [[(1, (73951 / 275000)), (3, (1 / 4))], [(0, (4204641 / 1727902)), (3, (131250 / 78541)), (4, (1229779 / 314164)), (5, (287287 / 314164)), (7, (1283533 / 157082))], [(1, (163951 / 55000)), (3, (5 / 4)), (5, 1), (6, 1)], [(1, (756 / 1859)), (2, (9 / 169)), (4, (3567 / 676)), (5, (2891 / 676)), (7, (489 / 338))]]

def x7Reduce25D2K1G1C5 : X7Evidence := .floor [(0, (577 / 66)), (1, (93 / 11)), (4, (13 / 30)), (6, (1 / 6)), (14, (1 / 30))]

def x7Reduce25D2K1G1 : ℕ → X7Evidence
  | 0 => x7Reduce25D2K1G1C0
  | 1 => x7Reduce25D2K1G1C0
  | 2 => x7Reduce25D2K1G1C0
  | 3 => x7Reduce25D2K1G1C1
  | 4 => x7Reduce25D2K1G1C1
  | 5 => x7Reduce25D2K1G1C2
  | 6 => x7Reduce25D2K1G1C2
  | 7 => x7Reduce25D2K1G1C3
  | 8 => x7Reduce25D2K1G1C3
  | 9 => x7Reduce25D2K1G1C4
  | 10 => x7Reduce25D2K1G1C4
  | 11 => x7Reduce25D2K1G1C5
  | _ => .floor []

def x7Reduce25D2K2G2C0 : X7Evidence := .floor [(0, (2100 / 10307)), (4, (232 / 937)), (6, (235 / 937)), (10, (3 / 3748))]

def x7Reduce25D2K2G2C1 : X7Evidence := .floor [(0, (84600663 / 417055804)), (3, (9375 / 9478541)), (4, (9366041 / 37914164)), (6, (9516041 / 37914164)), (11, (9375 / 9478541))]

def x7Reduce25D2K2G2C2 : X7Evidence := .floor [(0, (32100663 / 159380804)), (3, (9375 / 3622291)), (4, (3566041 / 14489164)), (6, (3641041 / 14489164)), (12, (9375 / 7244582))]

def x7Reduce25D2K2G2C3 : X7Evidence := .floor [(0, (3981999 / 20042492)), (3, (28125 / 5010623)), (4, (4898123 / 20042492)), (6, (5048123 / 20042492)), (13, (9375 / 5010623))]

def x7Reduce25D2K2G2C4 : X7Evidence := .floor [(0, (5850663 / 30543304)), (3, (9375 / 694166)), (4, (666041 / 2776664)), (6, (703541 / 2776664)), (14, (9375 / 2776664))]

def x7Reduce25D2K2G2C5 : X7Evidence := .floor [(0, (600663 / 4775804)), (3, (9375 / 108541)), (4, (86041 / 434164)), (6, (116041 / 434164)), (15, (1875 / 108541))]

def x7Reduce25D2K2G2C6 : X7Evidence := .floor [(0, (13815249 / 84433492)), (3, (215625 / 1918943)), (4, (1806443 / 7675772)), (6, (1618943 / 7675772)), (15, (9375 / 1918943))]

def x7Reduce25D2K2G2C7 : X7Evidence := .floor [(0, (13815249 / 84433492)), (3, (215625 / 1918943)), (4, (1806443 / 7675772)), (6, (1618943 / 7675772)), (15, (9375 / 1918943))]

def x7Reduce25D2K2G2 : ℕ → X7Evidence
  | 0 => x7Reduce25D2K2G2C0
  | 1 => x7Reduce25D2K2G2C0
  | 2 => x7Reduce25D2K2G2C0
  | 3 => x7Reduce25D2K2G2C0
  | 4 => x7Reduce25D2K2G2C0
  | 5 => x7Reduce25D2K2G2C1
  | 6 => x7Reduce25D2K2G2C2
  | 7 => x7Reduce25D2K2G2C3
  | 8 => x7Reduce25D2K2G2C4
  | 9 => x7Reduce25D2K2G2C5
  | 10 => x7Reduce25D2K2G2C6
  | 11 => x7Reduce25D2K2G2C7
  | _ => .floor []

def x7Reduce25D2K2G1C0 : X7Evidence := .floor [(0, (2100 / 10307)), (4, (232 / 937)), (6, (235 / 937)), (10, (3 / 3748))]

def x7Reduce25D2K2G1C1 : X7Evidence := .floor [(0, (32100663 / 159380804)), (3, (9375 / 3622291)), (4, (3566041 / 14489164)), (6, (3641041 / 14489164)), (11, (9375 / 7244582))]

def x7Reduce25D2K2G1C2 : X7Evidence := .floor [(0, (5850663 / 30543304)), (3, (9375 / 694166)), (4, (666041 / 2776664)), (6, (703541 / 2776664)), (12, (9375 / 2776664))]

def x7Reduce25D2K2G1C3 : X7Evidence := .shell [(0, (2271463 / 137500)), (1, (4610583 / 275000)), (3, (7 / 4))] [[(1, (73951 / 275000)), (3, (1 / 4))], [(0, (4204641 / 1727902)), (3, (131250 / 78541)), (4, (1543943 / 314164)), (5, (1229779 / 314164)), (7, (1283533 / 157082))], [(1, (1323 / 1760)), (2, (63 / 640)), (5, (863 / 1280)), (6, (4257 / 1280)), (7, (5091 / 640))], [(1, (756 / 1859)), (2, (9 / 169)), (4, (1539 / 676)), (5, (3567 / 676)), (7, (489 / 338))]]

def x7Reduce25D2K2G1C4 : X7Evidence := .floor [(0, (6102873 / 33033484)), (3, (40625 / 750761)), (4, (732011 / 3003044)), (6, (694511 / 3003044)), (13, (3125 / 1501522))]

def x7Reduce25D2K2G1 : ℕ → X7Evidence
  | 0 => x7Reduce25D2K2G1C0
  | 1 => x7Reduce25D2K2G1C0
  | 2 => x7Reduce25D2K2G1C0
  | 3 => x7Reduce25D2K2G1C0
  | 4 => x7Reduce25D2K2G1C0
  | 5 => x7Reduce25D2K2G1C1
  | 6 => x7Reduce25D2K2G1C1
  | 7 => x7Reduce25D2K2G1C2
  | 8 => x7Reduce25D2K2G1C2
  | 9 => x7Reduce25D2K2G1C3
  | 10 => x7Reduce25D2K2G1C3
  | 11 => x7Reduce25D2K2G1C4
  | _ => .floor []

def x7Reduce25D3K1G3C0 : X7Evidence := .floor [(0, (11740 / 33)), (1, (3912 / 11)), (6, (1 / 3)), (10, (1 / 6))]

def x7Reduce25D3K1G3C1 : X7Evidence := .floor [(0, (6700 / 33)), (1, (2232 / 11)), (4, (1 / 9)), (6, (1 / 3)), (11, (1 / 9))]

def x7Reduce25D3K1G3C2 : X7Evidence := .floor [(0, (380 / 3)), (1, (1392 / 11)), (4, (1 / 6)), (6, (1 / 3)), (12, (1 / 12))]

def x7Reduce25D3K1G3C3 : X7Evidence := .floor [(0, (2668 / 33)), (1, (888 / 11)), (4, (1 / 5)), (6, (1 / 3)), (13, (1 / 15))]

def x7Reduce25D3K1G3C4 : X7Evidence := .floor [(0, (1660 / 33)), (1, (552 / 11)), (4, (2 / 9)), (6, (1 / 3)), (14, (1 / 18))]

def x7Reduce25D3K1G3C5 : X7Evidence := .floor [(0, (940 / 33)), (1, (312 / 11)), (4, (5 / 21)), (6, (1 / 3)), (15, (1 / 21))]

def x7Reduce25D3K1G3C6 : X7Evidence := .floor [(0, (400 / 33)), (1, 12), (4, (1 / 4)), (6, (1 / 3)), (16, (1 / 24))]

def x7Reduce25D3K1G3C7 : X7Evidence := .floor [(0, (114412 / 1405437)), (3, (50000 / 894369)), (4, (662287 / 2683107)), (6, (1 / 3)), (17, (116041 / 2683107))]

def x7Reduce25D3K1G3C8 : X7Evidence := .floor [(0, (4605083 / 24976677)), (3, (287500 / 2270607)), (4, (2038525 / 6811821)), (6, (408746 / 2270607)), (17, (116041 / 6811821))]

def x7Reduce25D3K1G3C9 : X7Evidence := .floor [(0, (4605083 / 24976677)), (3, (287500 / 2270607)), (4, (2038525 / 6811821)), (6, (408746 / 2270607)), (17, (116041 / 6811821))]

def x7Reduce25D3K1G3 : ℕ → X7Evidence
  | 0 => x7Reduce25D3K1G3C0
  | 1 => x7Reduce25D3K1G3C0
  | 2 => x7Reduce25D3K1G3C0
  | 3 => x7Reduce25D3K1G3C1
  | 4 => x7Reduce25D3K1G3C2
  | 5 => x7Reduce25D3K1G3C3
  | 6 => x7Reduce25D3K1G3C4
  | 7 => x7Reduce25D3K1G3C5
  | 8 => x7Reduce25D3K1G3C6
  | 9 => x7Reduce25D3K1G3C7
  | 10 => x7Reduce25D3K1G3C8
  | 11 => x7Reduce25D3K1G3C9
  | _ => .floor []

def x7Reduce25D3K1G1C0 : X7Evidence := .floor [(0, (6700 / 33)), (1, (2232 / 11)), (4, (1 / 9)), (6, (1 / 3)), (10, (1 / 9))]

def x7Reduce25D3K1G1C1 : X7Evidence := .floor [(0, (1660 / 33)), (1, (552 / 11)), (4, (2 / 9)), (6, (1 / 3)), (11, (1 / 18))]

def x7Reduce25D3K1G1C2 : X7Evidence := .floor [(0, (114412 / 1405437)), (3, (50000 / 894369)), (4, (662287 / 2683107)), (6, (1 / 3)), (12, (116041 / 2683107))]

def x7Reduce25D3K1G1C3 : X7Evidence := .floor [(0, (4605083 / 24976677)), (3, (287500 / 2270607)), (4, (2038525 / 6811821)), (6, (408746 / 2270607)), (12, (116041 / 6811821))]

def x7Reduce25D3K1G1 : ℕ → X7Evidence
  | 0 => x7Reduce25D3K1G1C0
  | 1 => x7Reduce25D3K1G1C0
  | 2 => x7Reduce25D3K1G1C0
  | 3 => x7Reduce25D3K1G1C0
  | 4 => x7Reduce25D3K1G1C1
  | 5 => x7Reduce25D3K1G1C1
  | 6 => x7Reduce25D3K1G1C1
  | 7 => x7Reduce25D3K1G1C2
  | 8 => x7Reduce25D3K1G1C2
  | 9 => x7Reduce25D3K1G1C2
  | 10 => x7Reduce25D3K1G1C3
  | 11 => x7Reduce25D3K1G1C3
  | _ => .floor []

def x7Reduce25D4K1G4C0 : X7Evidence := .floor [(0, (1176201 / 5773108)), (3, (3125 / 2755347)), (4, (2742847 / 11021388)), (6, (1 / 4)), (10, (3125 / 5510694))]

def x7Reduce25D4K1G4C1 : X7Evidence := .floor [(0, (6085809 / 29957972)), (3, (9375 / 4766041)), (4, (4741041 / 19064164)), (6, (1 / 4)), (11, (3125 / 4766041))]

def x7Reduce25D4K1G4C2 : X7Evidence := .floor [(0, (1278603 / 6319324)), (3, (3125 / 1005347)), (4, (999097 / 4021388)), (6, (1 / 4)), (12, (3125 / 4021388))]

def x7Reduce25D4K1G4C3 : X7Evidence := .floor [(0, (276201 / 1373108)), (3, (3125 / 655347)), (4, (650347 / 2621388)), (6, (1 / 4)), (13, (625 / 655347))]

def x7Reduce25D4K1G4C4 : X7Evidence := .floor [(0, (1585809 / 7957972)), (3, (9375 / 1266041)), (4, (1253541 / 5064164)), (6, (1 / 4)), (14, (3125 / 2532082))]

def x7Reduce25D4K1G4C5 : X7Evidence := .floor [(0, (2200221 / 11235268)), (3, (3125 / 255347)), (4, (1762429 / 7149716)), (6, (1 / 4)), (15, (3125 / 1787429))]

def x7Reduce25D4K1G4C6 : X7Evidence := .floor [(0, (17067 / 91036)), (3, (3125 / 130347)), (4, (63611 / 260694)), (6, (1 / 4)), (16, (3125 / 1042776))]

def x7Reduce25D4K1G4C7 : X7Evidence := .floor [(0, (257427 / 1873916)), (3, (28125 / 298123)), (4, (273123 / 1192492)), (6, (1 / 4)), (17, (3125 / 298123))]

def x7Reduce25D4K1G4C8 : X7Evidence := .floor [(0, (5405967 / 33302236)), (3, (84375 / 756869)), (4, (731869 / 3027476)), (6, (644369 / 3027476)), (17, (3125 / 756869))]

def x7Reduce25D4K1G4C9 : X7Evidence := .floor [(0, (5405967 / 33302236)), (3, (84375 / 756869)), (4, (731869 / 3027476)), (6, (644369 / 3027476)), (17, (3125 / 756869))]

def x7Reduce25D4K1G4 : ℕ → X7Evidence
  | 0 => x7Reduce25D4K1G4C0
  | 1 => x7Reduce25D4K1G4C0
  | 2 => x7Reduce25D4K1G4C0
  | 3 => x7Reduce25D4K1G4C1
  | 4 => x7Reduce25D4K1G4C2
  | 5 => x7Reduce25D4K1G4C3
  | 6 => x7Reduce25D4K1G4C4
  | 7 => x7Reduce25D4K1G4C5
  | 8 => x7Reduce25D4K1G4C6
  | 9 => x7Reduce25D4K1G4C7
  | 10 => x7Reduce25D4K1G4C8
  | 11 => x7Reduce25D4K1G4C9
  | _ => .floor []

def x7Reduce25D5K1G5C0 : X7Evidence := .floor [(0, (203959 / 171875)), (1, (33579 / 31250)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce25D5K1G5C1 : X7Evidence := .floor [(0, (203959 / 171875)), (1, (33579 / 31250)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce25D5K1G5C2 : X7Evidence := .floor [(0, (203959 / 171875)), (1, (33579 / 31250)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce25D5K1G5C3 : X7Evidence := .floor [(0, (203959 / 171875)), (1, (33579 / 31250)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce25D5K1G5C4 : X7Evidence := .floor [(0, (203959 / 171875)), (1, (33579 / 31250)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce25D5K1G5C5 : X7Evidence := .floor [(0, (203959 / 171875)), (1, (33579 / 31250)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce25D5K1G5C6 : X7Evidence := .floor [(0, (203959 / 171875)), (1, (33579 / 31250)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce25D5K1G5C7 : X7Evidence := .floor [(0, (203959 / 171875)), (1, (33579 / 31250)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce25D5K1G5C8 : X7Evidence := .floor [(0, (203959 / 171875)), (1, (33579 / 31250)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce25D5K1G5C9 : X7Evidence := .floor [(0, (203959 / 171875)), (1, (33579 / 31250)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce25D5K1G5 : ℕ → X7Evidence
  | 0 => x7Reduce25D5K1G5C0
  | 1 => x7Reduce25D5K1G5C0
  | 2 => x7Reduce25D5K1G5C0
  | 3 => x7Reduce25D5K1G5C1
  | 4 => x7Reduce25D5K1G5C2
  | 5 => x7Reduce25D5K1G5C3
  | 6 => x7Reduce25D5K1G5C4
  | 7 => x7Reduce25D5K1G5C5
  | 8 => x7Reduce25D5K1G5C6
  | 9 => x7Reduce25D5K1G5C7
  | 10 => x7Reduce25D5K1G5C8
  | 11 => x7Reduce25D5K1G5C9
  | _ => .floor []

def x7Reduce25D5K1G1C0 : X7Evidence := .floor [(0, (203959 / 171875)), (1, (33579 / 31250)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce25D5K1G1C1 : X7Evidence := .floor [(0, (203959 / 171875)), (1, (33579 / 31250)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce25D5K1G1C2 : X7Evidence := .floor [(0, (203959 / 171875)), (1, (33579 / 31250)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce25D5K1G1 : ℕ → X7Evidence
  | 0 => x7Reduce25D5K1G1C0
  | 1 => x7Reduce25D5K1G1C0
  | 2 => x7Reduce25D5K1G1C0
  | 3 => x7Reduce25D5K1G1C0
  | 4 => x7Reduce25D5K1G1C0
  | 5 => x7Reduce25D5K1G1C0
  | 6 => x7Reduce25D5K1G1C1
  | 7 => x7Reduce25D5K1G1C1
  | 8 => x7Reduce25D5K1G1C1
  | 9 => x7Reduce25D5K1G1C1
  | 10 => x7Reduce25D5K1G1C1
  | 11 => x7Reduce25D5K1G1C2
  | _ => .floor []

def x7Reduce25Cases : X7Type → ℕ → X7Evidence
  | ⟨1, 2, 0⟩ => x7Reduce25D1K2G1
  | ⟨1, 5, 0⟩ => x7Reduce25D1K5G1
  | ⟨2, 1, 0⟩ => x7Reduce25D2K1G2
  | ⟨2, 1, 1⟩ => x7Reduce25D2K1G1
  | ⟨2, 2, 0⟩ => x7Reduce25D2K2G2
  | ⟨2, 2, 1⟩ => x7Reduce25D2K2G1
  | ⟨3, 1, 0⟩ => x7Reduce25D3K1G3
  | ⟨3, 1, 1⟩ => x7Reduce25D3K1G1
  | ⟨3, 1, 2⟩ => x7Reduce25D3K1G1
  | ⟨4, 1, 0⟩ => x7Reduce25D4K1G4
  | ⟨5, 1, 0⟩ => x7Reduce25D5K1G5
  | ⟨5, 1, 1⟩ => x7Reduce25D5K1G1
  | ⟨5, 1, 2⟩ => x7Reduce25D5K1G1
  | ⟨5, 1, 3⟩ => x7Reduce25D5K1G1
  | ⟨5, 1, 4⟩ => x7Reduce25D5K1G1
  | _ => fun _ => .floor []

theorem x7Reduce25Cases_ok : ∀ ty ∈ x7NonSurvivors, ∀ q ≤ 11,
    (x7Reduce25Cases ty q).ok x7Reduce25Cell ty q = true := by
  intro ty hty q hq
  simp only [x7NonSurvivors, List.mem_cons, List.not_mem_nil, or_false] at hty
  rcases hty with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> interval_cases q <;> decide +kernel

def x7Reduce25Strip : X7Strip x7NonSurvivors := ⟨x7Reduce25Cell, x7Reduce25Cases, x7Reduce25Cases_ok⟩

end Erdos361.Certificates.Row24Signed
