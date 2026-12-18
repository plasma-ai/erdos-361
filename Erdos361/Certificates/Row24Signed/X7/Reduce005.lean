module

public import Erdos361.Certificates.Row24Signed.X7Checker
import Mathlib.Tactic.IntervalCases

/-! # Donor cuts for the lower packing reduction -/

@[expose] public section

namespace Erdos361.Certificates.Row24Signed

def x7Reduce5Cell : Cell := ⟨(13231 / 30240), (2207 / 5040), (18 / 77), (-24 / 77), (-3450571 / 11000000), (13041 / 13750), 0⟩

def x7Reduce5D1K2G1C0 : X7Evidence := .floor [(1, (1080 / 2833)), (2, 1), (4, (8483 / 19831)), (6, (10393 / 19831)), (10, (955 / 39662))]

def x7Reduce5D1K2G1C1 : X7Evidence := .floor [(0, (13534 / 77)), (1, (3701 / 21)), (2, (5 / 6)), (6, (2 / 3)), (11, (1 / 6))]

def x7Reduce5D1K2G1C2 : X7Evidence := .floor [(0, (10102 / 77)), (1, (30403 / 231)), (2, (2 / 3)), (6, (2 / 3)), (12, (1 / 6))]

def x7Reduce5D1K2G1C3 : X7Evidence := .floor [(0, (6670 / 77)), (1, (20095 / 231)), (2, (1 / 2)), (6, (2 / 3)), (13, (1 / 6))]

def x7Reduce5D1K2G1C4 : X7Evidence := .floor [(0, (3238 / 77)), (1, (9787 / 231)), (2, (1 / 3)), (6, (2 / 3)), (14, (1 / 6))]

def x7Reduce5D1K2G1C5 : X7Evidence := .floor [(1, (824305 / 759539)), (3, (7062500 / 4350087)), (5, (989434 / 4350087)), (14, (972373 / 8700174)), (15, (81505 / 483343))]

def x7Reduce5D1K2G1C6 : X7Evidence := .floor [(0, (134535 / 3295292)), (3, (37046875 / 84928662)), (4, (8737321 / 28309554)), (14, (875317 / 84928662)), (15, (648877 / 12132666))]

def x7Reduce5D1K2G1C7 : X7Evidence := .floor [(0, (134535 / 3295292)), (3, (37046875 / 84928662)), (4, (8737321 / 28309554)), (14, (875317 / 84928662)), (15, (648877 / 12132666))]

def x7Reduce5D1K2G1 : ℕ → X7Evidence
  | 0 => x7Reduce5D1K2G1C0
  | 1 => x7Reduce5D1K2G1C0
  | 2 => x7Reduce5D1K2G1C0
  | 3 => x7Reduce5D1K2G1C0
  | 4 => x7Reduce5D1K2G1C0
  | 5 => x7Reduce5D1K2G1C1
  | 6 => x7Reduce5D1K2G1C2
  | 7 => x7Reduce5D1K2G1C3
  | 8 => x7Reduce5D1K2G1C4
  | 9 => x7Reduce5D1K2G1C5
  | 10 => x7Reduce5D1K2G1C6
  | 11 => x7Reduce5D1K2G1C7
  | _ => .floor []

def x7Reduce5D1K5G1C0 : X7Evidence := .floor [(0, (217119 / 343750)), (1, (97412 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce5D1K5G1C1 : X7Evidence := .floor [(0, (217119 / 343750)), (1, (97412 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce5D1K5G1 : ℕ → X7Evidence
  | 0 => x7Reduce5D1K5G1C0
  | 1 => x7Reduce5D1K5G1C0
  | 2 => x7Reduce5D1K5G1C0
  | 3 => x7Reduce5D1K5G1C0
  | 4 => x7Reduce5D1K5G1C0
  | 5 => x7Reduce5D1K5G1C0
  | 6 => x7Reduce5D1K5G1C0
  | 7 => x7Reduce5D1K5G1C0
  | 8 => x7Reduce5D1K5G1C0
  | 9 => x7Reduce5D1K5G1C0
  | 10 => x7Reduce5D1K5G1C0
  | 11 => x7Reduce5D1K5G1C1
  | _ => .floor []

def x7Reduce5D2K1G2C0 : X7Evidence := .floor [(0, (39759 / 77)), (1, (79549 / 154)), (2, (1 / 2)), (6, (1 / 2)), (10, (1 / 4))]

def x7Reduce5D2K1G2C1 : X7Evidence := .floor [(0, (34611 / 77)), (1, (69241 / 154)), (2, (1 / 4)), (6, (1 / 2)), (11, (1 / 4))]

def x7Reduce5D2K1G2C2 : X7Evidence := .floor [(0, (4209 / 11)), (1, (8419 / 22)), (6, (1 / 2)), (12, (1 / 4))]

def x7Reduce5D2K1G2C3 : X7Evidence := .floor [(0, (2697 / 11)), (1, (5395 / 22)), (4, (1 / 10)), (6, (1 / 2)), (13, (1 / 5))]

def x7Reduce5D2K1G2C4 : X7Evidence := .floor [(0, (1689 / 11)), (1, (3379 / 22)), (4, (1 / 6)), (6, (1 / 2)), (14, (1 / 6))]

def x7Reduce5D2K1G2C5 : X7Evidence := .floor [(0, (969 / 11)), (1, (1939 / 22)), (4, (3 / 14)), (6, (1 / 2)), (15, (1 / 7))]

def x7Reduce5D2K1G2C6 : X7Evidence := .floor [(0, 39), (1, (859 / 22)), (4, (1 / 4)), (6, (1 / 2)), (16, (1 / 8))]

def x7Reduce5D2K1G2C7 : X7Evidence := .floor [(1, (504805 / 938729)), (3, (625000 / 597373)), (4, (10908055 / 43010856)), (16, (1 / 16)), (17, (652627 / 10752714))]

def x7Reduce5D2K1G2C8 : X7Evidence := .floor [(1, (541 / 27500)), (3, (1 / 2)), (4, (24277627 / 63000000)), (16, (222373 / 14000000)), (17, (652627 / 15750000))]

def x7Reduce5D2K1G2C9 : X7Evidence := .floor [(1, (541 / 27500)), (3, (1 / 2)), (4, (24277627 / 63000000)), (16, (222373 / 14000000)), (17, (652627 / 15750000))]

def x7Reduce5D2K1G2 : ℕ → X7Evidence
  | 0 => x7Reduce5D2K1G2C0
  | 1 => x7Reduce5D2K1G2C0
  | 2 => x7Reduce5D2K1G2C0
  | 3 => x7Reduce5D2K1G2C1
  | 4 => x7Reduce5D2K1G2C2
  | 5 => x7Reduce5D2K1G2C3
  | 6 => x7Reduce5D2K1G2C4
  | 7 => x7Reduce5D2K1G2C5
  | 8 => x7Reduce5D2K1G2C6
  | 9 => x7Reduce5D2K1G2C7
  | 10 => x7Reduce5D2K1G2C8
  | 11 => x7Reduce5D2K1G2C9
  | _ => .floor []

def x7Reduce5D2K1G1C0 : X7Evidence := .floor [(0, (39759 / 77)), (1, (79549 / 154)), (2, (1 / 2)), (6, (1 / 2)), (10, (1 / 4))]

def x7Reduce5D2K1G1C1 : X7Evidence := .floor [(0, (4209 / 11)), (1, (8419 / 22)), (6, (1 / 2)), (11, (1 / 4))]

def x7Reduce5D2K1G1C2 : X7Evidence := .floor [(0, (1689 / 11)), (1, (3379 / 22)), (4, (1 / 6)), (6, (1 / 2)), (12, (1 / 6))]

def x7Reduce5D2K1G1C3 : X7Evidence := .floor [(0, 39), (1, (859 / 22)), (4, (1 / 4)), (6, (1 / 2)), (13, (1 / 8))]

def x7Reduce5D2K1G1C4 : X7Evidence := .shell [(0, (7594833 / 275000)), (1, (1944067 / 68750)), (3, (7 / 4))] [[(1, (18041 / 55000)), (3, (1 / 4))], [(0, (38961027 / 27798628)), (3, (3740625 / 1263574)), (4, (2065832 / 631787)), (5, (170471 / 631787)), (7, (5976928 / 631787))], [(1, (36041 / 11000)), (3, (5 / 4)), (5, 1), (6, 1)], [(1, (2520 / 4213)), (2, (189 / 766)), (4, (2058 / 383)), (5, (1675 / 383)), (7, (480 / 383))]]

def x7Reduce5D2K1G1C5 : X7Evidence := .floor [(1, (541 / 27500)), (3, (1 / 2)), (4, (24277627 / 63000000)), (13, (922373 / 25200000)), (14, (652627 / 31500000))]

def x7Reduce5D2K1G1 : ℕ → X7Evidence
  | 0 => x7Reduce5D2K1G1C0
  | 1 => x7Reduce5D2K1G1C0
  | 2 => x7Reduce5D2K1G1C0
  | 3 => x7Reduce5D2K1G1C1
  | 4 => x7Reduce5D2K1G1C1
  | 5 => x7Reduce5D2K1G1C2
  | 6 => x7Reduce5D2K1G1C2
  | 7 => x7Reduce5D2K1G1C3
  | 8 => x7Reduce5D2K1G1C3
  | 9 => x7Reduce5D2K1G1C4
  | 10 => x7Reduce5D2K1G1C4
  | 11 => x7Reduce5D2K1G1C5
  | _ => .floor []

def x7Reduce5D2K2G2C0 : X7Evidence := .floor [(0, (37800 / 187099)), (4, (4124 / 17009)), (6, (4295 / 17009)), (10, (171 / 68036))]

def x7Reduce5D2K2G2C1 : X7Evidence := .floor [(0, (761565861 / 3835197256)), (3, (534375 / 174327148)), (4, (20989331 / 87163574)), (6, (22058081 / 87163574)), (11, (534375 / 174327148))]

def x7Reduce5D2K2G2C2 : X7Evidence := .floor [(0, (289065861 / 1496459756)), (3, (534375 / 68020898)), (4, (8101831 / 34010449)), (6, (8636206 / 34010449)), (12, (534375 / 136041796))]

def x7Reduce5D2K2G2C3 : X7Evidence := .floor [(0, (20773557 / 113191672)), (3, (84375 / 5145076)), (4, (600947 / 2572538)), (6, (657197 / 2572538)), (13, (28125 / 5145076))]

def x7Reduce5D2K2G2C4 : X7Evidence := .floor [(0, (52815861 / 327091006)), (3, (534375 / 14867773)), (4, (3316162 / 14867773)), (6, (3850537 / 14867773)), (14, (534375 / 59471092))]

def x7Reduce5D2K2G2C5 : X7Evidence := .floor [(1, (220945 / 902891)), (3, (3812500 / 5171103)), (4, (228955 / 1723701)), (14, (747373 / 20684412)), (15, (2161 / 738729))]

def x7Reduce5D2K2G2C6 : X7Evidence := .floor [(1, (244955 / 1098009)), (3, (40437500 / 56597373)), (4, (2705918 / 18865791)), (14, (7739579 / 226389492)), (15, (10805 / 8085339))]

def x7Reduce5D2K2G2C7 : X7Evidence := .floor [(1, (244955 / 1098009)), (3, (40437500 / 56597373)), (4, (2705918 / 18865791)), (14, (7739579 / 226389492)), (15, (10805 / 8085339))]

def x7Reduce5D2K2G2 : ℕ → X7Evidence
  | 0 => x7Reduce5D2K2G2C0
  | 1 => x7Reduce5D2K2G2C0
  | 2 => x7Reduce5D2K2G2C0
  | 3 => x7Reduce5D2K2G2C0
  | 4 => x7Reduce5D2K2G2C0
  | 5 => x7Reduce5D2K2G2C1
  | 6 => x7Reduce5D2K2G2C2
  | 7 => x7Reduce5D2K2G2C3
  | 8 => x7Reduce5D2K2G2C4
  | 9 => x7Reduce5D2K2G2C5
  | 10 => x7Reduce5D2K2G2C6
  | 11 => x7Reduce5D2K2G2C7
  | _ => .floor []

def x7Reduce5D2K2G1C0 : X7Evidence := .floor [(0, (37800 / 187099)), (4, (4124 / 17009)), (6, (4295 / 17009)), (10, (171 / 68036))]

def x7Reduce5D2K2G1C1 : X7Evidence := .floor [(0, (289065861 / 1496459756)), (3, (534375 / 68020898)), (4, (8101831 / 34010449)), (6, (8636206 / 34010449)), (11, (534375 / 136041796))]

def x7Reduce5D2K2G1C2 : X7Evidence := .floor [(0, (52815861 / 327091006)), (3, (534375 / 14867773)), (4, (3316162 / 14867773)), (6, (3850537 / 14867773)), (12, (534375 / 59471092))]

def x7Reduce5D2K2G1C3 : X7Evidence := .shell [(0, (7594833 / 275000)), (1, (1944067 / 68750)), (3, (7 / 4))] [[(1, (18041 / 55000)), (3, (1 / 4))], [(0, (38961027 / 27798628)), (3, (3740625 / 1263574)), (4, (2697619 / 631787)), (5, (2065832 / 631787)), (7, (5976928 / 631787))], [(1, (8820 / 6347)), (2, (1323 / 2308)), (5, (526 / 577)), (6, (1782 / 577)), (7, (3768 / 577))], [(1, (2520 / 4213)), (2, (189 / 766)), (4, (909 / 383)), (5, (2058 / 383)), (7, (480 / 383))]]

def x7Reduce5D2K2G1C4 : X7Evidence := .floor [(1, (244955 / 1098009)), (3, (40437500 / 56597373)), (4, (2705918 / 18865791)), (12, (876761 / 25154388)), (13, (10805 / 16170678))]

def x7Reduce5D2K2G1 : ℕ → X7Evidence
  | 0 => x7Reduce5D2K2G1C0
  | 1 => x7Reduce5D2K2G1C0
  | 2 => x7Reduce5D2K2G1C0
  | 3 => x7Reduce5D2K2G1C0
  | 4 => x7Reduce5D2K2G1C0
  | 5 => x7Reduce5D2K2G1C1
  | 6 => x7Reduce5D2K2G1C1
  | 7 => x7Reduce5D2K2G1C2
  | 8 => x7Reduce5D2K2G1C2
  | 9 => x7Reduce5D2K2G1C3
  | 10 => x7Reduce5D2K2G1C3
  | 11 => x7Reduce5D2K2G1C4
  | _ => .floor []

def x7Reduce5D3K1G3C0 : X7Evidence := .floor [(0, (3896 / 11)), (1, (11684 / 33)), (6, (1 / 3)), (10, (1 / 6))]

def x7Reduce5D3K1G3C1 : X7Evidence := .floor [(0, (2216 / 11)), (1, (604 / 3)), (4, (1 / 9)), (6, (1 / 3)), (11, (1 / 9))]

def x7Reduce5D3K1G3C2 : X7Evidence := .floor [(0, (1376 / 11)), (1, (4124 / 33)), (4, (1 / 6)), (6, (1 / 3)), (12, (1 / 12))]

def x7Reduce5D3K1G3C3 : X7Evidence := .floor [(0, (872 / 11)), (1, (2612 / 33)), (4, (1 / 5)), (6, (1 / 3)), (13, (1 / 15))]

def x7Reduce5D3K1G3C4 : X7Evidence := .floor [(0, (536 / 11)), (1, (1604 / 33)), (4, (2 / 9)), (6, (1 / 3)), (14, (1 / 18))]

def x7Reduce5D3K1G3C5 : X7Evidence := .floor [(0, (296 / 11)), (1, (884 / 33)), (4, (5 / 21)), (6, (1 / 3)), (15, (1 / 21))]

def x7Reduce5D3K1G3C6 : X7Evidence := .floor [(0, (116 / 11)), (1, (344 / 33)), (4, (1 / 4)), (6, (1 / 3)), (16, (1 / 24))]

def x7Reduce5D3K1G3C7 : X7Evidence := .floor [(1, (287455 / 938729)), (3, (1437500 / 1792119)), (4, (4729013 / 21505428)), (16, (1 / 24)), (17, (80918 / 5376357))]

def x7Reduce5D3K1G3C8 : X7Evidence := .floor [(1, (1222 / 6875)), (3, (2 / 3)), (4, (3977959 / 15750000)), (16, (316123 / 10500000)), (17, (40459 / 3937500))]

def x7Reduce5D3K1G3C9 : X7Evidence := .floor [(1, (1222 / 6875)), (3, (2 / 3)), (4, (3977959 / 15750000)), (16, (316123 / 10500000)), (17, (40459 / 3937500))]

def x7Reduce5D3K1G3 : ℕ → X7Evidence
  | 0 => x7Reduce5D3K1G3C0
  | 1 => x7Reduce5D3K1G3C0
  | 2 => x7Reduce5D3K1G3C0
  | 3 => x7Reduce5D3K1G3C1
  | 4 => x7Reduce5D3K1G3C2
  | 5 => x7Reduce5D3K1G3C3
  | 6 => x7Reduce5D3K1G3C4
  | 7 => x7Reduce5D3K1G3C5
  | 8 => x7Reduce5D3K1G3C6
  | 9 => x7Reduce5D3K1G3C7
  | 10 => x7Reduce5D3K1G3C8
  | 11 => x7Reduce5D3K1G3C9
  | _ => .floor []

def x7Reduce5D3K1G1C0 : X7Evidence := .floor [(0, (2216 / 11)), (1, (604 / 3)), (4, (1 / 9)), (6, (1 / 3)), (10, (1 / 9))]

def x7Reduce5D3K1G1C1 : X7Evidence := .floor [(0, (536 / 11)), (1, (1604 / 33)), (4, (2 / 9)), (6, (1 / 3)), (11, (1 / 18))]

def x7Reduce5D3K1G1C2 : X7Evidence := .floor [(0, (29449 / 729663)), (3, (118750 / 1392993)), (4, (3012817 / 12536937)), (6, (1 / 3)), (12, (583081 / 12536937))]

def x7Reduce5D3K1G1C3 : X7Evidence := .floor [(0, (4741289 / 46922942)), (3, (1365625 / 6398583)), (4, (16863425 / 57587247)), (6, (322233 / 2132861)), (12, (1166162 / 57587247))]

def x7Reduce5D3K1G1 : ℕ → X7Evidence
  | 0 => x7Reduce5D3K1G1C0
  | 1 => x7Reduce5D3K1G1C0
  | 2 => x7Reduce5D3K1G1C0
  | 3 => x7Reduce5D3K1G1C0
  | 4 => x7Reduce5D3K1G1C1
  | 5 => x7Reduce5D3K1G1C1
  | 6 => x7Reduce5D3K1G1C1
  | 7 => x7Reduce5D3K1G1C2
  | 8 => x7Reduce5D3K1G1C2
  | 9 => x7Reduce5D3K1G1C2
  | 10 => x7Reduce5D3K1G1C3
  | 11 => x7Reduce5D3K1G1C3
  | _ => .floor []

def x7Reduce5D4K1G4C0 : X7Evidence := .floor [(0, (320859 / 1594864)), (3, (59375 / 16746072)), (4, (4127143 / 16746072)), (6, (1 / 4)), (10, (59375 / 33492144))]

def x7Reduce5D4K1G4C1 : X7Evidence := .floor [(0, (6088347 / 30630512)), (3, (59375 / 9746072)), (4, (1797701 / 7309554)), (6, (1 / 4)), (11, (59375 / 29238216))]

def x7Reduce5D4K1G4C2 : X7Evidence := .floor [(0, (47387 / 242352)), (3, (59375 / 6246072)), (4, (3063661 / 12492144)), (6, (1 / 4)), (12, (59375 / 24984288))]

def x7Reduce5D4K1G4C3 : X7Evidence := .floor [(0, (36063 / 188848)), (3, (59375 / 4146072)), (4, (126596 / 518259)), (6, (1 / 4)), (13, (11875 / 4146072))]

def x7Reduce5D4K1G4C4 : X7Evidence := .floor [(0, (1588347 / 8630512)), (3, (59375 / 2746072)), (4, (2000179 / 8238216)), (6, (1 / 4)), (14, (59375 / 16476432))]

def x7Reduce5D4K1G4C5 : X7Evidence := .floor [(0, (735381 / 4268176)), (3, (59375 / 1746072)), (4, (734219 / 3055626)), (6, (1 / 4)), (15, (59375 / 12222504))]

def x7Reduce5D4K1G4C6 : X7Evidence := .floor [(0, (154449 / 1043504)), (3, (59375 / 996072)), (4, (936697 / 3984288)), (6, (1 / 4)), (16, (59375 / 7968576))]

def x7Reduce5D4K1G4C7 : X7Evidence := .floor [(1, (2309139 / 22203236)), (3, (253125 / 504619)), (4, (105061 / 504619)), (6, (167119 / 2018476)), (16, (84375 / 4036952))]

def x7Reduce5D4K1G4C8 : X7Evidence := .floor [(1, (2309139 / 22203236)), (3, (253125 / 504619)), (4, (105061 / 504619)), (6, (167119 / 2018476)), (16, (84375 / 4036952))]

def x7Reduce5D4K1G4C9 : X7Evidence := .floor [(1, (2309139 / 22203236)), (3, (253125 / 504619)), (4, (105061 / 504619)), (6, (167119 / 2018476)), (16, (84375 / 4036952))]

def x7Reduce5D4K1G4 : ℕ → X7Evidence
  | 0 => x7Reduce5D4K1G4C0
  | 1 => x7Reduce5D4K1G4C0
  | 2 => x7Reduce5D4K1G4C0
  | 3 => x7Reduce5D4K1G4C1
  | 4 => x7Reduce5D4K1G4C2
  | 5 => x7Reduce5D4K1G4C3
  | 6 => x7Reduce5D4K1G4C4
  | 7 => x7Reduce5D4K1G4C5
  | 8 => x7Reduce5D4K1G4C6
  | 9 => x7Reduce5D4K1G4C7
  | 10 => x7Reduce5D4K1G4C8
  | 11 => x7Reduce5D4K1G4C9
  | _ => .floor []

def x7Reduce5D5K1G5C0 : X7Evidence := .floor [(0, (217119 / 343750)), (1, (97412 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce5D5K1G5C1 : X7Evidence := .floor [(0, (217119 / 343750)), (1, (97412 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce5D5K1G5C2 : X7Evidence := .floor [(0, (217119 / 343750)), (1, (97412 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce5D5K1G5C3 : X7Evidence := .floor [(0, (217119 / 343750)), (1, (97412 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce5D5K1G5C4 : X7Evidence := .floor [(0, (217119 / 343750)), (1, (97412 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce5D5K1G5C5 : X7Evidence := .floor [(0, (217119 / 343750)), (1, (97412 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce5D5K1G5C6 : X7Evidence := .floor [(0, (217119 / 343750)), (1, (97412 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce5D5K1G5C7 : X7Evidence := .floor [(0, (217119 / 343750)), (1, (97412 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce5D5K1G5C8 : X7Evidence := .floor [(0, (217119 / 343750)), (1, (97412 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce5D5K1G5C9 : X7Evidence := .floor [(0, (217119 / 343750)), (1, (97412 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce5D5K1G5 : ℕ → X7Evidence
  | 0 => x7Reduce5D5K1G5C0
  | 1 => x7Reduce5D5K1G5C0
  | 2 => x7Reduce5D5K1G5C0
  | 3 => x7Reduce5D5K1G5C1
  | 4 => x7Reduce5D5K1G5C2
  | 5 => x7Reduce5D5K1G5C3
  | 6 => x7Reduce5D5K1G5C4
  | 7 => x7Reduce5D5K1G5C5
  | 8 => x7Reduce5D5K1G5C6
  | 9 => x7Reduce5D5K1G5C7
  | 10 => x7Reduce5D5K1G5C8
  | 11 => x7Reduce5D5K1G5C9
  | _ => .floor []

def x7Reduce5D5K1G1C0 : X7Evidence := .floor [(0, (217119 / 343750)), (1, (97412 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce5D5K1G1C1 : X7Evidence := .floor [(0, (217119 / 343750)), (1, (97412 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce5D5K1G1C2 : X7Evidence := .floor [(0, (217119 / 343750)), (1, (97412 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce5D5K1G1 : ℕ → X7Evidence
  | 0 => x7Reduce5D5K1G1C0
  | 1 => x7Reduce5D5K1G1C0
  | 2 => x7Reduce5D5K1G1C0
  | 3 => x7Reduce5D5K1G1C0
  | 4 => x7Reduce5D5K1G1C0
  | 5 => x7Reduce5D5K1G1C0
  | 6 => x7Reduce5D5K1G1C1
  | 7 => x7Reduce5D5K1G1C1
  | 8 => x7Reduce5D5K1G1C1
  | 9 => x7Reduce5D5K1G1C1
  | 10 => x7Reduce5D5K1G1C1
  | 11 => x7Reduce5D5K1G1C2
  | _ => .floor []

def x7Reduce5Cases : X7Type → ℕ → X7Evidence
  | ⟨1, 2, 0⟩ => x7Reduce5D1K2G1
  | ⟨1, 5, 0⟩ => x7Reduce5D1K5G1
  | ⟨2, 1, 0⟩ => x7Reduce5D2K1G2
  | ⟨2, 1, 1⟩ => x7Reduce5D2K1G1
  | ⟨2, 2, 0⟩ => x7Reduce5D2K2G2
  | ⟨2, 2, 1⟩ => x7Reduce5D2K2G1
  | ⟨3, 1, 0⟩ => x7Reduce5D3K1G3
  | ⟨3, 1, 1⟩ => x7Reduce5D3K1G1
  | ⟨3, 1, 2⟩ => x7Reduce5D3K1G1
  | ⟨4, 1, 0⟩ => x7Reduce5D4K1G4
  | ⟨5, 1, 0⟩ => x7Reduce5D5K1G5
  | ⟨5, 1, 1⟩ => x7Reduce5D5K1G1
  | ⟨5, 1, 2⟩ => x7Reduce5D5K1G1
  | ⟨5, 1, 3⟩ => x7Reduce5D5K1G1
  | ⟨5, 1, 4⟩ => x7Reduce5D5K1G1
  | _ => fun _ => .floor []

theorem x7Reduce5Cases_ok : ∀ ty ∈ x7NonSurvivors, ∀ q ≤ 11,
    (x7Reduce5Cases ty q).ok x7Reduce5Cell ty q = true := by
  intro ty hty q hq
  simp only [x7NonSurvivors, List.mem_cons, List.not_mem_nil, or_false] at hty
  rcases hty with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> interval_cases q <;> decide +kernel

def x7Reduce5Strip : X7Strip x7NonSurvivors := ⟨x7Reduce5Cell, x7Reduce5Cases, x7Reduce5Cases_ok⟩

end Erdos361.Certificates.Row24Signed
