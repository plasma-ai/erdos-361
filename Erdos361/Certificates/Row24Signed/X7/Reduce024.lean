module

public import Erdos361.Certificates.Row24Signed.X7Checker
import Mathlib.Tactic.IntervalCases

/-! # Donor cuts for the lower packing reduction -/

@[expose] public section

namespace Erdos361.Certificates.Row24Signed

def x7Reduce24Cell : Cell := ⟨(221 / 500), (743 / 1680), (-1 / 8), (1 / 2), (-2321931 / 11000000), (987 / 1375), 0⟩

def x7Reduce24D1K2G1C0 : X7Evidence := .floor [(0, (875 / 2046)), (2, 1), (4, (13 / 31)), (6, (49 / 93)), (10, (5 / 186))]

def x7Reduce24D1K2G1C1 : X7Evidence := .floor [(0, (10425 / 44)), (1, (2604 / 11)), (2, (5 / 6)), (6, (2 / 3)), (11, (1 / 6))]

def x7Reduce24D1K2G1C2 : X7Evidence := .floor [(0, (5800 / 33)), (1, (1932 / 11)), (2, (2 / 3)), (6, (2 / 3)), (12, (1 / 6))]

def x7Reduce24D1K2G1C3 : X7Evidence := .floor [(0, (1375 / 12)), (1, (1260 / 11)), (2, (1 / 2)), (6, (2 / 3)), (13, (1 / 6))]

def x7Reduce24D1K2G1C4 : X7Evidence := .floor [(0, (1175 / 22)), (1, (588 / 11)), (2, (1 / 3)), (6, (2 / 3)), (14, (1 / 6))]

def x7Reduce24D1K2G1C5 : X7Evidence := .floor [(1, (56 / 143)), (2, (4 / 65)), (5, (41 / 195)), (6, (57 / 65)), (15, (53 / 195))]

def x7Reduce24D1K2G1C6 : X7Evidence := .floor [(0, (484313 / 2059354)), (3, (17000 / 93607)), (4, (64753 / 187214)), (6, (16663 / 187214)), (15, (4809 / 93607))]

def x7Reduce24D1K2G1C7 : X7Evidence := .floor [(0, (484313 / 2059354)), (3, (17000 / 93607)), (4, (64753 / 187214)), (6, (16663 / 187214)), (15, (4809 / 93607))]

def x7Reduce24D1K2G1 : ℕ → X7Evidence
  | 0 => x7Reduce24D1K2G1C0
  | 1 => x7Reduce24D1K2G1C0
  | 2 => x7Reduce24D1K2G1C0
  | 3 => x7Reduce24D1K2G1C0
  | 4 => x7Reduce24D1K2G1C0
  | 5 => x7Reduce24D1K2G1C1
  | 6 => x7Reduce24D1K2G1C2
  | 7 => x7Reduce24D1K2G1C3
  | 8 => x7Reduce24D1K2G1C4
  | 9 => x7Reduce24D1K2G1C5
  | 10 => x7Reduce24D1K2G1C6
  | 11 => x7Reduce24D1K2G1C7
  | _ => .floor []

def x7Reduce24D1K5G1C0 : X7Evidence := .floor [(0, (3731 / 2500)), (1, (37989 / 27500)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce24D1K5G1C1 : X7Evidence := .floor [(0, (3731 / 2500)), (1, (37989 / 27500)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce24D1K5G1 : ℕ → X7Evidence
  | 0 => x7Reduce24D1K5G1C0
  | 1 => x7Reduce24D1K5G1C0
  | 2 => x7Reduce24D1K5G1C0
  | 3 => x7Reduce24D1K5G1C0
  | 4 => x7Reduce24D1K5G1C0
  | 5 => x7Reduce24D1K5G1C0
  | 6 => x7Reduce24D1K5G1C0
  | 7 => x7Reduce24D1K5G1C0
  | 8 => x7Reduce24D1K5G1C0
  | 9 => x7Reduce24D1K5G1C0
  | 10 => x7Reduce24D1K5G1C0
  | 11 => x7Reduce24D1K5G1C1
  | _ => .floor []

def x7Reduce24D2K1G2C0 : X7Evidence := .floor [(0, (31425 / 44)), (1, 714), (2, (1 / 2)), (6, (1 / 2)), (10, (1 / 4))]

def x7Reduce24D2K1G2C1 : X7Evidence := .floor [(0, (54775 / 88)), (1, (6846 / 11)), (2, (1 / 4)), (6, (1 / 2)), (11, (1 / 4))]

def x7Reduce24D2K1G2C2 : X7Evidence := .floor [(0, (11675 / 22)), (1, (5838 / 11)), (6, (1 / 2)), (12, (1 / 4))]

def x7Reduce24D2K1G2C3 : X7Evidence := .floor [(0, (7475 / 22)), (1, (3738 / 11)), (4, (1 / 10)), (6, (1 / 2)), (13, (1 / 5))]

def x7Reduce24D2K1G2C4 : X7Evidence := .floor [(0, (425 / 2)), (1, (2338 / 11)), (4, (1 / 6)), (6, (1 / 2)), (14, (1 / 6))]

def x7Reduce24D2K1G2C5 : X7Evidence := .floor [(0, (2675 / 22)), (1, (1338 / 11)), (4, (3 / 14)), (6, (1 / 2)), (15, (1 / 7))]

def x7Reduce24D2K1G2C6 : X7Evidence := .floor [(0, (1175 / 22)), (1, (588 / 11)), (4, (1 / 4)), (6, (1 / 2)), (16, (1 / 8))]

def x7Reduce24D2K1G2C7 : X7Evidence := .floor [(0, (25 / 66)), (1, (14 / 33)), (4, (5 / 18)), (6, (1 / 2)), (17, (1 / 9))]

def x7Reduce24D2K1G2C8 : X7Evidence := .floor [(0, (541291 / 2438546)), (3, (19000 / 110843)), (4, (91607 / 221686)), (6, (24281 / 221686)), (17, (4809 / 110843))]

def x7Reduce24D2K1G2C9 : X7Evidence := .floor [(0, (541291 / 2438546)), (3, (19000 / 110843)), (4, (91607 / 221686)), (6, (24281 / 221686)), (17, (4809 / 110843))]

def x7Reduce24D2K1G2 : ℕ → X7Evidence
  | 0 => x7Reduce24D2K1G2C0
  | 1 => x7Reduce24D2K1G2C0
  | 2 => x7Reduce24D2K1G2C0
  | 3 => x7Reduce24D2K1G2C1
  | 4 => x7Reduce24D2K1G2C2
  | 5 => x7Reduce24D2K1G2C3
  | 6 => x7Reduce24D2K1G2C4
  | 7 => x7Reduce24D2K1G2C5
  | 8 => x7Reduce24D2K1G2C6
  | 9 => x7Reduce24D2K1G2C7
  | 10 => x7Reduce24D2K1G2C8
  | 11 => x7Reduce24D2K1G2C9
  | _ => .floor []

def x7Reduce24D2K1G1C0 : X7Evidence := .floor [(0, (31425 / 44)), (1, 714), (2, (1 / 2)), (6, (1 / 2)), (10, (1 / 4))]

def x7Reduce24D2K1G1C1 : X7Evidence := .floor [(0, (11675 / 22)), (1, (5838 / 11)), (6, (1 / 2)), (11, (1 / 4))]

def x7Reduce24D2K1G1C2 : X7Evidence := .floor [(0, (425 / 2)), (1, (2338 / 11)), (4, (1 / 6)), (6, (1 / 2)), (12, (1 / 6))]

def x7Reduce24D2K1G1C3 : X7Evidence := .floor [(0, (1175 / 22)), (1, (588 / 11)), (4, (1 / 4)), (6, (1 / 2)), (13, (1 / 8))]

def x7Reduce24D2K1G1C4 : X7Evidence := .shell [(0, (512287 / 22000)), (1, (517923 / 22000)), (3, (7 / 4))] [[(1, (1487 / 5500)), (3, (1 / 4))], [(0, (199423 / 83798)), (3, (7000 / 3809)), (4, (58371 / 15236)), (5, (12663 / 15236)), (7, (63517 / 7618))], [(1, (3287 / 1100)), (3, (5 / 4)), (5, 1), (6, 1)], [(1, (210 / 517)), (2, (3 / 47)), (4, (993 / 188)), (5, (805 / 188)), (7, (135 / 94))]]

def x7Reduce24D2K1G1C5 : X7Evidence := .floor [(0, (775 / 66)), (1, (126 / 11)), (4, (13 / 30)), (6, (1 / 6)), (14, (1 / 30))]

def x7Reduce24D2K1G1 : ℕ → X7Evidence
  | 0 => x7Reduce24D2K1G1C0
  | 1 => x7Reduce24D2K1G1C0
  | 2 => x7Reduce24D2K1G1C0
  | 3 => x7Reduce24D2K1G1C1
  | 4 => x7Reduce24D2K1G1C1
  | 5 => x7Reduce24D2K1G1C2
  | 6 => x7Reduce24D2K1G1C2
  | 7 => x7Reduce24D2K1G1C3
  | 8 => x7Reduce24D2K1G1C3
  | 9 => x7Reduce24D2K1G1C4
  | 10 => x7Reduce24D2K1G1C4
  | 11 => x7Reduce24D2K1G1C5
  | _ => .floor []

def x7Reduce24D2K2G2C0 : X7Evidence := .floor [(0, (625 / 3069)), (4, (23 / 93)), (6, (70 / 279)), (10, (1 / 1116))]

def x7Reduce24D2K2G2C1 : X7Evidence := .floor [(0, (4028489 / 19879596)), (3, (500 / 451809)), (4, (148603 / 602412)), (6, (453809 / 1807236)), (11, (500 / 451809))]

def x7Reduce24D2K2G2C2 : X7Evidence := .floor [(0, (1528489 / 7603596)), (3, (500 / 172809)), (4, (56603 / 230412)), (6, (173809 / 691236)), (12, (250 / 172809))]

def x7Reduce24D2K2G2C3 : X7Evidence := .floor [(0, (2085467 / 10534788)), (3, (500 / 79809)), (4, (77809 / 319236)), (6, (241427 / 957708)), (13, (500 / 239427))]

def x7Reduce24D2K2G2C4 : X7Evidence := .floor [(0, (278489 / 1465596)), (3, (500 / 33309)), (4, (10603 / 44412)), (6, (33809 / 133236)), (14, (125 / 33309))]

def x7Reduce24D2K2G2C5 : X7Evidence := .floor [(0, (28489 / 237996)), (3, (500 / 5409)), (4, (1403 / 7212)), (6, (5809 / 21636)), (15, (100 / 5409))]

def x7Reduce24D2K2G2C6 : X7Evidence := .floor [(0, (655247 / 4118708)), (3, (11500 / 93607)), (4, (87607 / 374428)), (6, (77607 / 374428)), (15, (500 / 93607))]

def x7Reduce24D2K2G2C7 : X7Evidence := .floor [(0, (655247 / 4118708)), (3, (11500 / 93607)), (4, (87607 / 374428)), (6, (77607 / 374428)), (15, (500 / 93607))]

def x7Reduce24D2K2G2 : ℕ → X7Evidence
  | 0 => x7Reduce24D2K2G2C0
  | 1 => x7Reduce24D2K2G2C0
  | 2 => x7Reduce24D2K2G2C0
  | 3 => x7Reduce24D2K2G2C0
  | 4 => x7Reduce24D2K2G2C0
  | 5 => x7Reduce24D2K2G2C1
  | 6 => x7Reduce24D2K2G2C2
  | 7 => x7Reduce24D2K2G2C3
  | 8 => x7Reduce24D2K2G2C4
  | 9 => x7Reduce24D2K2G2C5
  | 10 => x7Reduce24D2K2G2C6
  | 11 => x7Reduce24D2K2G2C7
  | _ => .floor []

def x7Reduce24D2K2G1C0 : X7Evidence := .floor [(0, (625 / 3069)), (4, (23 / 93)), (6, (70 / 279)), (10, (1 / 1116))]

def x7Reduce24D2K2G1C1 : X7Evidence := .floor [(0, (1528489 / 7603596)), (3, (500 / 172809)), (4, (56603 / 230412)), (6, (173809 / 691236)), (11, (250 / 172809))]

def x7Reduce24D2K2G1C2 : X7Evidence := .floor [(0, (278489 / 1465596)), (3, (500 / 33309)), (4, (10603 / 44412)), (6, (33809 / 133236)), (12, (125 / 33309))]

def x7Reduce24D2K2G1C3 : X7Evidence := .shell [(0, (512287 / 22000)), (1, (517923 / 22000)), (3, (7 / 4))] [[(1, (1487 / 5500)), (3, (1 / 4))], [(0, (199423 / 83798)), (3, (7000 / 3809)), (4, (73607 / 15236)), (5, (58371 / 15236)), (7, (63517 / 7618))], [(1, (735 / 968)), (2, (21 / 176)), (5, (241 / 352)), (6, (1167 / 352)), (7, (1389 / 176))], [(1, (210 / 517)), (2, (3 / 47)), (4, (429 / 188)), (5, (993 / 188)), (7, (135 / 94))]]

def x7Reduce24D2K2G1C4 : X7Evidence := .floor [(0, (870357 / 4774748)), (3, (6500 / 108517)), (4, (105517 / 434068)), (6, (99517 / 434068)), (13, (250 / 108517))]

def x7Reduce24D2K2G1 : ℕ → X7Evidence
  | 0 => x7Reduce24D2K2G1C0
  | 1 => x7Reduce24D2K2G1C0
  | 2 => x7Reduce24D2K2G1C0
  | 3 => x7Reduce24D2K2G1C0
  | 4 => x7Reduce24D2K2G1C0
  | 5 => x7Reduce24D2K2G1C1
  | 6 => x7Reduce24D2K2G1C1
  | 7 => x7Reduce24D2K2G1C2
  | 8 => x7Reduce24D2K2G1C2
  | 9 => x7Reduce24D2K2G1C3
  | 10 => x7Reduce24D2K2G1C3
  | 11 => x7Reduce24D2K2G1C4
  | _ => .floor []

def x7Reduce24D3K1G3C0 : X7Evidence := .floor [(0, (16300 / 33)), (1, (5432 / 11)), (6, (1 / 3)), (10, (1 / 6))]

def x7Reduce24D3K1G3C1 : X7Evidence := .floor [(0, (3100 / 11)), (1, (9296 / 33)), (4, (1 / 9)), (6, (1 / 3)), (11, (1 / 9))]

def x7Reduce24D3K1G3C2 : X7Evidence := .floor [(0, (5800 / 33)), (1, (1932 / 11)), (4, (1 / 6)), (6, (1 / 3)), (12, (1 / 12))]

def x7Reduce24D3K1G3C3 : X7Evidence := .floor [(0, (3700 / 33)), (1, 112), (4, (1 / 5)), (6, (1 / 3)), (13, (1 / 15))]

def x7Reduce24D3K1G3C4 : X7Evidence := .floor [(0, (2300 / 33)), (1, (2296 / 33)), (4, (2 / 9)), (6, (1 / 3)), (14, (1 / 18))]

def x7Reduce24D3K1G3C5 : X7Evidence := .floor [(0, (1300 / 33)), (1, (432 / 11)), (4, (5 / 21)), (6, (1 / 3)), (15, (1 / 21))]

def x7Reduce24D3K1G3C6 : X7Evidence := .floor [(0, (50 / 3)), (1, (182 / 11)), (4, (1 / 4)), (6, (1 / 3)), (16, (1 / 24))]

def x7Reduce24D3K1G3C7 : X7Evidence := .floor [(0, (113956 / 1461273)), (3, (8000 / 132843)), (4, (32663 / 132843)), (6, (1 / 3)), (17, (5809 / 132843))]

def x7Reduce24D3K1G3C8 : X7Evidence := .floor [(0, (655247 / 3657819)), (3, (46000 / 332529)), (4, (33075 / 110843)), (6, (58562 / 332529)), (17, (5809 / 332529))]

def x7Reduce24D3K1G3C9 : X7Evidence := .floor [(0, (655247 / 3657819)), (3, (46000 / 332529)), (4, (33075 / 110843)), (6, (58562 / 332529)), (17, (5809 / 332529))]

def x7Reduce24D3K1G3 : ℕ → X7Evidence
  | 0 => x7Reduce24D3K1G3C0
  | 1 => x7Reduce24D3K1G3C0
  | 2 => x7Reduce24D3K1G3C0
  | 3 => x7Reduce24D3K1G3C1
  | 4 => x7Reduce24D3K1G3C2
  | 5 => x7Reduce24D3K1G3C3
  | 6 => x7Reduce24D3K1G3C4
  | 7 => x7Reduce24D3K1G3C5
  | 8 => x7Reduce24D3K1G3C6
  | 9 => x7Reduce24D3K1G3C7
  | 10 => x7Reduce24D3K1G3C8
  | 11 => x7Reduce24D3K1G3C9
  | _ => .floor []

def x7Reduce24D3K1G1C0 : X7Evidence := .floor [(0, (3100 / 11)), (1, (9296 / 33)), (4, (1 / 9)), (6, (1 / 3)), (10, (1 / 9))]

def x7Reduce24D3K1G1C1 : X7Evidence := .floor [(0, (2300 / 33)), (1, (2296 / 33)), (4, (2 / 9)), (6, (1 / 3)), (11, (1 / 18))]

def x7Reduce24D3K1G1C2 : X7Evidence := .floor [(0, (113956 / 1461273)), (3, (8000 / 132843)), (4, (32663 / 132843)), (6, (1 / 3)), (12, (5809 / 132843))]

def x7Reduce24D3K1G1C3 : X7Evidence := .floor [(0, (655247 / 3657819)), (3, (46000 / 332529)), (4, (33075 / 110843)), (6, (58562 / 332529)), (12, (5809 / 332529))]

def x7Reduce24D3K1G1 : ℕ → X7Evidence
  | 0 => x7Reduce24D3K1G1C0
  | 1 => x7Reduce24D3K1G1C0
  | 2 => x7Reduce24D3K1G1C0
  | 3 => x7Reduce24D3K1G1C0
  | 4 => x7Reduce24D3K1G1C1
  | 5 => x7Reduce24D3K1G1C1
  | 6 => x7Reduce24D3K1G1C1
  | 7 => x7Reduce24D3K1G1C2
  | 8 => x7Reduce24D3K1G1C2
  | 9 => x7Reduce24D3K1G1C2
  | 10 => x7Reduce24D3K1G1C3
  | 11 => x7Reduce24D3K1G1C3
  | _ => .floor []

def x7Reduce24D4K1G4C0 : X7Evidence := .floor [(0, (3528489 / 17327596)), (3, (500 / 393809)), (4, (391809 / 1575236)), (6, (1 / 4)), (10, (250 / 393809))]

def x7Reduce24D4K1G4C1 : X7Evidence := .floor [(0, (6085467 / 29982788)), (3, (1500 / 681427)), (4, (677427 / 2725708)), (6, (1 / 4)), (11, (500 / 681427))]

def x7Reduce24D4K1G4C2 : X7Evidence := .floor [(0, (1278489 / 6327596)), (3, (500 / 143809)), (4, (142809 / 575236)), (6, (1 / 4)), (12, (125 / 143809))]

def x7Reduce24D4K1G4C3 : X7Evidence := .floor [(0, (828489 / 4127596)), (3, (500 / 93809)), (4, (93009 / 375236)), (6, (1 / 4)), (13, (100 / 93809))]

def x7Reduce24D4K1G4C4 : X7Evidence := .floor [(0, (1585467 / 7982788)), (3, (1500 / 181427)), (4, (179427 / 725708)), (6, (1 / 4)), (14, (250 / 181427))]

def x7Reduce24D4K1G4C5 : X7Evidence := .floor [(0, (2199423 / 11293172)), (3, (3500 / 256663)), (4, (252663 / 1026652)), (6, (1 / 4)), (15, (500 / 256663))]

def x7Reduce24D4K1G4C6 : X7Evidence := .floor [(0, (21927 / 118228)), (3, (500 / 18809)), (4, (18309 / 75236)), (6, (1 / 4)), (16, (125 / 37618))]

def x7Reduce24D4K1G4C7 : X7Evidence := .floor [(0, (256401 / 1948364)), (3, (4500 / 44281)), (4, (40281 / 177124)), (6, (1 / 4)), (17, (500 / 44281))]

def x7Reduce24D4K1G4C8 : X7Evidence := .floor [(0, (769203 / 4877092)), (3, (13500 / 110843)), (4, (106843 / 443372)), (6, (92843 / 443372)), (17, (500 / 110843))]

def x7Reduce24D4K1G4C9 : X7Evidence := .floor [(0, (769203 / 4877092)), (3, (13500 / 110843)), (4, (106843 / 443372)), (6, (92843 / 443372)), (17, (500 / 110843))]

def x7Reduce24D4K1G4 : ℕ → X7Evidence
  | 0 => x7Reduce24D4K1G4C0
  | 1 => x7Reduce24D4K1G4C0
  | 2 => x7Reduce24D4K1G4C0
  | 3 => x7Reduce24D4K1G4C1
  | 4 => x7Reduce24D4K1G4C2
  | 5 => x7Reduce24D4K1G4C3
  | 6 => x7Reduce24D4K1G4C4
  | 7 => x7Reduce24D4K1G4C5
  | 8 => x7Reduce24D4K1G4C6
  | 9 => x7Reduce24D4K1G4C7
  | 10 => x7Reduce24D4K1G4C8
  | 11 => x7Reduce24D4K1G4C9
  | _ => .floor []

def x7Reduce24D5K1G5C0 : X7Evidence := .floor [(0, (3731 / 2500)), (1, (37989 / 27500)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce24D5K1G5C1 : X7Evidence := .floor [(0, (3731 / 2500)), (1, (37989 / 27500)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce24D5K1G5C2 : X7Evidence := .floor [(0, (3731 / 2500)), (1, (37989 / 27500)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce24D5K1G5C3 : X7Evidence := .floor [(0, (3731 / 2500)), (1, (37989 / 27500)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce24D5K1G5C4 : X7Evidence := .floor [(0, (3731 / 2500)), (1, (37989 / 27500)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce24D5K1G5C5 : X7Evidence := .floor [(0, (3731 / 2500)), (1, (37989 / 27500)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce24D5K1G5C6 : X7Evidence := .floor [(0, (3731 / 2500)), (1, (37989 / 27500)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce24D5K1G5C7 : X7Evidence := .floor [(0, (3731 / 2500)), (1, (37989 / 27500)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce24D5K1G5C8 : X7Evidence := .floor [(0, (3731 / 2500)), (1, (37989 / 27500)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce24D5K1G5C9 : X7Evidence := .floor [(0, (3731 / 2500)), (1, (37989 / 27500)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce24D5K1G5 : ℕ → X7Evidence
  | 0 => x7Reduce24D5K1G5C0
  | 1 => x7Reduce24D5K1G5C0
  | 2 => x7Reduce24D5K1G5C0
  | 3 => x7Reduce24D5K1G5C1
  | 4 => x7Reduce24D5K1G5C2
  | 5 => x7Reduce24D5K1G5C3
  | 6 => x7Reduce24D5K1G5C4
  | 7 => x7Reduce24D5K1G5C5
  | 8 => x7Reduce24D5K1G5C6
  | 9 => x7Reduce24D5K1G5C7
  | 10 => x7Reduce24D5K1G5C8
  | 11 => x7Reduce24D5K1G5C9
  | _ => .floor []

def x7Reduce24D5K1G1C0 : X7Evidence := .floor [(0, (3731 / 2500)), (1, (37989 / 27500)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce24D5K1G1C1 : X7Evidence := .floor [(0, (3731 / 2500)), (1, (37989 / 27500)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce24D5K1G1C2 : X7Evidence := .floor [(0, (3731 / 2500)), (1, (37989 / 27500)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce24D5K1G1 : ℕ → X7Evidence
  | 0 => x7Reduce24D5K1G1C0
  | 1 => x7Reduce24D5K1G1C0
  | 2 => x7Reduce24D5K1G1C0
  | 3 => x7Reduce24D5K1G1C0
  | 4 => x7Reduce24D5K1G1C0
  | 5 => x7Reduce24D5K1G1C0
  | 6 => x7Reduce24D5K1G1C1
  | 7 => x7Reduce24D5K1G1C1
  | 8 => x7Reduce24D5K1G1C1
  | 9 => x7Reduce24D5K1G1C1
  | 10 => x7Reduce24D5K1G1C1
  | 11 => x7Reduce24D5K1G1C2
  | _ => .floor []

def x7Reduce24Cases : X7Type → ℕ → X7Evidence
  | ⟨1, 2, 0⟩ => x7Reduce24D1K2G1
  | ⟨1, 5, 0⟩ => x7Reduce24D1K5G1
  | ⟨2, 1, 0⟩ => x7Reduce24D2K1G2
  | ⟨2, 1, 1⟩ => x7Reduce24D2K1G1
  | ⟨2, 2, 0⟩ => x7Reduce24D2K2G2
  | ⟨2, 2, 1⟩ => x7Reduce24D2K2G1
  | ⟨3, 1, 0⟩ => x7Reduce24D3K1G3
  | ⟨3, 1, 1⟩ => x7Reduce24D3K1G1
  | ⟨3, 1, 2⟩ => x7Reduce24D3K1G1
  | ⟨4, 1, 0⟩ => x7Reduce24D4K1G4
  | ⟨5, 1, 0⟩ => x7Reduce24D5K1G5
  | ⟨5, 1, 1⟩ => x7Reduce24D5K1G1
  | ⟨5, 1, 2⟩ => x7Reduce24D5K1G1
  | ⟨5, 1, 3⟩ => x7Reduce24D5K1G1
  | ⟨5, 1, 4⟩ => x7Reduce24D5K1G1
  | _ => fun _ => .floor []

theorem x7Reduce24Cases_ok : ∀ ty ∈ x7NonSurvivors, ∀ q ≤ 11,
    (x7Reduce24Cases ty q).ok x7Reduce24Cell ty q = true := by
  intro ty hty q hq
  simp only [x7NonSurvivors, List.mem_cons, List.not_mem_nil, or_false] at hty
  rcases hty with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> interval_cases q <;> decide +kernel

def x7Reduce24Strip : X7Strip x7NonSurvivors := ⟨x7Reduce24Cell, x7Reduce24Cases, x7Reduce24Cases_ok⟩

end Erdos361.Certificates.Row24Signed
