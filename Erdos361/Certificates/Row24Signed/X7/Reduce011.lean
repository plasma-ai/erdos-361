module

public import Erdos361.Certificates.Row24Signed.X7Checker
import Mathlib.Tactic.IntervalCases

/-! # Donor cuts for the lower packing reduction -/

@[expose] public section

namespace Erdos361.Certificates.Row24Signed

def x7Reduce11Cell : Cell := ⟨(11533 / 26250), (26381 / 60000), (18 / 77), (-24 / 77), (-43623263 / 139000000), (3297 / 3475), 0⟩

def x7Reduce11D1K2G1C0 : X7Evidence := .floor [(1, (90000 / 235333)), (2, 1), (4, (99809 / 235333)), (6, (123619 / 235333)), (10, (11905 / 470666))]

def x7Reduce11D1K2G1C1 : X7Evidence := .floor [(0, (874471 / 4587)), (1, (6136448 / 32109)), (2, (5 / 6)), (6, (2 / 3)), (11, (1 / 6))]

def x7Reduce11D1K2G1C2 : X7Evidence := .floor [(0, (651043 / 4587)), (1, (4570784 / 32109)), (2, (2 / 3)), (6, (2 / 3)), (12, (1 / 6))]

def x7Reduce11D1K2G1C3 : X7Evidence := .floor [(0, (427615 / 4587)), (1, (3005120 / 32109)), (2, (1 / 2)), (6, (2 / 3)), (13, (1 / 6))]

def x7Reduce11D1K2G1C4 : X7Evidence := .floor [(0, (204187 / 4587)), (1, (1439456 / 32109)), (2, (1 / 3)), (6, (2 / 3)), (14, (1 / 6))]

def x7Reduce11D1K2G1C5 : X7Evidence := .floor [(1, (22930003 / 11261085)), (3, (127610 / 48609)), (5, (31558 / 48609)), (14, (15991 / 97218)), (15, (1765 / 5401))]

def x7Reduce11D1K2G1C6 : X7Evidence := .floor [(0, (55896315 / 1371496181)), (3, (90368000 / 207204459)), (4, (21299847 / 69068153)), (14, (4543213 / 414408918)), (15, (1566089 / 29600637))]

def x7Reduce11D1K2G1C7 : X7Evidence := .floor [(0, (55896315 / 1371496181)), (3, (90368000 / 207204459)), (4, (21299847 / 69068153)), (14, (4543213 / 414408918)), (15, (1566089 / 29600637))]

def x7Reduce11D1K2G1 : ℕ → X7Evidence
  | 0 => x7Reduce11D1K2G1C0
  | 1 => x7Reduce11D1K2G1C0
  | 2 => x7Reduce11D1K2G1C0
  | 3 => x7Reduce11D1K2G1C0
  | 4 => x7Reduce11D1K2G1C0
  | 5 => x7Reduce11D1K2G1C1
  | 6 => x7Reduce11D1K2G1C2
  | 7 => x7Reduce11D1K2G1C3
  | 8 => x7Reduce11D1K2G1C4
  | 9 => x7Reduce11D1K2G1C5
  | 10 => x7Reduce11D1K2G1C6
  | 11 => x7Reduce11D1K2G1C7
  | _ => .floor []

def x7Reduce11D1K5G1C0 : X7Evidence := .floor [(0, (15953 / 15290)), (1, (374059 / 382250)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce11D1K5G1C1 : X7Evidence := .floor [(0, (15953 / 15290)), (1, (374059 / 382250)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce11D1K5G1 : ℕ → X7Evidence
  | 0 => x7Reduce11D1K5G1C0
  | 1 => x7Reduce11D1K5G1C0
  | 2 => x7Reduce11D1K5G1C0
  | 3 => x7Reduce11D1K5G1C0
  | 4 => x7Reduce11D1K5G1C0
  | 5 => x7Reduce11D1K5G1C0
  | 6 => x7Reduce11D1K5G1C0
  | 7 => x7Reduce11D1K5G1C0
  | 8 => x7Reduce11D1K5G1C0
  | 9 => x7Reduce11D1K5G1C0
  | 10 => x7Reduce11D1K5G1C0
  | 11 => x7Reduce11D1K5G1C1
  | _ => .floor []

def x7Reduce11D2K1G2C0 : X7Evidence := .floor [(0, (1732189 / 3058)), (1, (6064816 / 10703)), (2, (1 / 2)), (6, (1 / 2)), (10, (1 / 4))]

def x7Reduce11D2K1G2C1 : X7Evidence := .floor [(0, (1508761 / 3058)), (1, (5281984 / 10703)), (2, (1 / 4)), (6, (1 / 2)), (11, (1 / 4))]

def x7Reduce11D2K1G2C2 : X7Evidence := .floor [(0, (9247 / 22)), (1, (4624 / 11)), (6, (1 / 2)), (12, (1 / 4))]

def x7Reduce11D2K1G2C3 : X7Evidence := .floor [(0, (823333 / 3058)), (1, (411736 / 1529)), (4, (1 / 10)), (6, (1 / 2)), (13, (1 / 5))]

def x7Reduce11D2K1G2C4 : X7Evidence := .floor [(0, (515333 / 3058)), (1, (257736 / 1529)), (4, (1 / 6)), (6, (1 / 2)), (14, (1 / 6))]

def x7Reduce11D2K1G2C5 : X7Evidence := .floor [(0, (295333 / 3058)), (1, (147736 / 1529)), (4, (3 / 14)), (6, (1 / 2)), (15, (1 / 7))]

def x7Reduce11D2K1G2C6 : X7Evidence := .floor [(0, (130333 / 3058)), (1, (65236 / 1529)), (4, (1 / 4)), (6, (1 / 2)), (16, (1 / 8))]

def x7Reduce11D2K1G2C7 : X7Evidence := .floor [(1, (14044133 / 21428935)), (3, (36070 / 30833)), (4, (167345 / 739992)), (16, (1 / 16)), (17, (13769 / 184998))]

def x7Reduce11D2K1G2C8 : X7Evidence := .floor [(1, (1517 / 76450)), (3, (1 / 2)), (4, (508769 / 1320000)), (16, (13693 / 880000)), (17, (13769 / 330000))]

def x7Reduce11D2K1G2C9 : X7Evidence := .floor [(1, (1517 / 76450)), (3, (1 / 2)), (4, (508769 / 1320000)), (16, (13693 / 880000)), (17, (13769 / 330000))]

def x7Reduce11D2K1G2 : ℕ → X7Evidence
  | 0 => x7Reduce11D2K1G2C0
  | 1 => x7Reduce11D2K1G2C0
  | 2 => x7Reduce11D2K1G2C0
  | 3 => x7Reduce11D2K1G2C1
  | 4 => x7Reduce11D2K1G2C2
  | 5 => x7Reduce11D2K1G2C3
  | 6 => x7Reduce11D2K1G2C4
  | 7 => x7Reduce11D2K1G2C5
  | 8 => x7Reduce11D2K1G2C6
  | 9 => x7Reduce11D2K1G2C7
  | 10 => x7Reduce11D2K1G2C8
  | 11 => x7Reduce11D2K1G2C9
  | _ => .floor []

def x7Reduce11D2K1G1C0 : X7Evidence := .floor [(0, (1732189 / 3058)), (1, (6064816 / 10703)), (2, (1 / 2)), (6, (1 / 2)), (10, (1 / 4))]

def x7Reduce11D2K1G1C1 : X7Evidence := .floor [(0, (9247 / 22)), (1, (4624 / 11)), (6, (1 / 2)), (11, (1 / 4))]

def x7Reduce11D2K1G1C2 : X7Evidence := .floor [(0, (515333 / 3058)), (1, (257736 / 1529)), (4, (1 / 6)), (6, (1 / 2)), (12, (1 / 6))]

def x7Reduce11D2K1G1C3 : X7Evidence := .floor [(0, (130333 / 3058)), (1, (65236 / 1529)), (4, (1 / 4)), (6, (1 / 2)), (13, (1 / 8))]

def x7Reduce11D2K1G1C4 : X7Evidence := .shell [(0, (29785 / 1112)), (1, (762983 / 27800)), (3, (7 / 4))] [[(1, (50167 / 152900)), (3, (1 / 4))], [(0, (601136949 / 371535602)), (3, (3368400 / 1336459)), (4, (18655921 / 5345836)), (5, (2618413 / 5345836)), (7, (24110767 / 2672918))], [(1, (100207 / 30580)), (3, (5 / 4)), (5, 1), (6, 1)], [(1, (30000 / 56479)), (2, (17997 / 112958)), (4, (301014 / 56479)), (5, (244535 / 56479)), (7, (75720 / 56479))]]

def x7Reduce11D2K1G1C5 : X7Evidence := .floor [(1, (1517 / 76450)), (3, (1 / 2)), (4, (508769 / 1320000)), (13, (19231 / 528000)), (14, (13769 / 660000))]

def x7Reduce11D2K1G1 : ℕ → X7Evidence
  | 0 => x7Reduce11D2K1G1C0
  | 1 => x7Reduce11D2K1G1C0
  | 2 => x7Reduce11D2K1G1C0
  | 3 => x7Reduce11D2K1G1C1
  | 4 => x7Reduce11D2K1G1C1
  | 5 => x7Reduce11D2K1G1C2
  | 6 => x7Reduce11D2K1G1C2
  | 7 => x7Reduce11D2K1G1C3
  | 8 => x7Reduce11D2K1G1C3
  | 9 => x7Reduce11D2K1G1C4
  | 10 => x7Reduce11D2K1G1C4
  | 11 => x7Reduce11D2K1G1C5
  | _ => .floor []

def x7Reduce11D2K2G2C0 : X7Evidence := .floor [(0, (65625 / 323774)), (4, (79139 / 323774)), (6, (81545 / 323774)), (10, (1203 / 647548))]

def x7Reduce11D2K2G2C1 : X7Evidence := .floor [(0, (11761876707 / 58777016804)), (3, (240600 / 105714059)), (4, (102826859 / 422856236)), (6, (106676459 / 422856236)), (11, (240600 / 105714059))]

def x7Reduce11D2K2G2C2 : X7Evidence := .floor [(0, (4464376707 / 22773348004)), (3, (240600 / 40959259)), (4, (39515659 / 163837036)), (6, (41440459 / 163837036)), (12, (120300 / 40959259))]

def x7Reduce11D2K2G2C3 : X7Evidence := .floor [(0, (6095630121 / 32316375212)), (3, (721800 / 58122977)), (4, (55235777 / 232491908)), (6, (59085377 / 232491908)), (13, (240600 / 58122977))]

def x7Reduce11D2K2G2C4 : X7Evidence := .floor [(0, (815626707 / 4771513604)), (3, (240600 / 8581859)), (4, (7860059 / 34327436)), (6, (8822459 / 34327436)), (14, (60150 / 8581859))]

def x7Reduce11D2K2G2C5 : X7Evidence := .floor [(1, (6150107 / 19395365)), (3, (6190 / 7611)), (4, (2781 / 27907)), (14, (12563 / 334884)), (15, (1055 / 83721))]

def x7Reduce11D2K2G2C6 : X7Evidence := .floor [(1, (61354737 / 274203215)), (3, (846190 / 1183611)), (4, (57116 / 394537)), (14, (144973 / 4734444)), (15, (5275 / 1183611))]

def x7Reduce11D2K2G2C7 : X7Evidence := .floor [(1, (61354737 / 274203215)), (3, (846190 / 1183611)), (4, (57116 / 394537)), (14, (144973 / 4734444)), (15, (5275 / 1183611))]

def x7Reduce11D2K2G2 : ℕ → X7Evidence
  | 0 => x7Reduce11D2K2G2C0
  | 1 => x7Reduce11D2K2G2C0
  | 2 => x7Reduce11D2K2G2C0
  | 3 => x7Reduce11D2K2G2C0
  | 4 => x7Reduce11D2K2G2C0
  | 5 => x7Reduce11D2K2G2C1
  | 6 => x7Reduce11D2K2G2C2
  | 7 => x7Reduce11D2K2G2C3
  | 8 => x7Reduce11D2K2G2C4
  | 9 => x7Reduce11D2K2G2C5
  | 10 => x7Reduce11D2K2G2C6
  | 11 => x7Reduce11D2K2G2C7
  | _ => .floor []

def x7Reduce11D2K2G1C0 : X7Evidence := .floor [(0, (65625 / 323774)), (4, (79139 / 323774)), (6, (81545 / 323774)), (10, (1203 / 647548))]

def x7Reduce11D2K2G1C1 : X7Evidence := .floor [(0, (4464376707 / 22773348004)), (3, (240600 / 40959259)), (4, (39515659 / 163837036)), (6, (41440459 / 163837036)), (11, (120300 / 40959259))]

def x7Reduce11D2K2G1C2 : X7Evidence := .floor [(0, (815626707 / 4771513604)), (3, (240600 / 8581859)), (4, (7860059 / 34327436)), (6, (8822459 / 34327436)), (12, (60150 / 8581859))]

def x7Reduce11D2K2G1C3 : X7Evidence := .shell [(0, (29785 / 1112)), (1, (762983 / 27800)), (3, (7 / 4))] [[(1, (50167 / 152900)), (3, (1 / 4))], [(0, (601136949 / 371535602)), (3, (3368400 / 1336459)), (4, (24001757 / 5345836)), (5, (18655921 / 5345836)), (7, (24110767 / 2672918))], [(1, (105000 / 94961)), (2, (125979 / 379844)), (5, (75098 / 94961)), (6, (304746 / 94961)), (7, (688944 / 94961))], [(1, (30000 / 56479)), (2, (17997 / 112958)), (4, (131577 / 56479)), (5, (301014 / 56479)), (7, (75720 / 56479))]]

def x7Reduce11D2K2G1C4 : X7Evidence := .floor [(1, (61354737 / 274203215)), (3, (846190 / 1183611)), (4, (57116 / 394537)), (12, (51841 / 1578148)), (13, (5275 / 2367222))]

def x7Reduce11D2K2G1 : ℕ → X7Evidence
  | 0 => x7Reduce11D2K2G1C0
  | 1 => x7Reduce11D2K2G1C0
  | 2 => x7Reduce11D2K2G1C0
  | 3 => x7Reduce11D2K2G1C0
  | 4 => x7Reduce11D2K2G1C0
  | 5 => x7Reduce11D2K2G1C1
  | 6 => x7Reduce11D2K2G1C1
  | 7 => x7Reduce11D2K2G1C2
  | 8 => x7Reduce11D2K2G1C2
  | 9 => x7Reduce11D2K2G1C3
  | 10 => x7Reduce11D2K2G1C3
  | 11 => x7Reduce11D2K2G1C4
  | _ => .floor []

def x7Reduce11D3K1G3C0 : X7Evidence := .floor [(0, (1788668 / 4587)), (1, (1788112 / 4587)), (6, (1 / 3)), (10, (1 / 6))]

def x7Reduce11D3K1G3C1 : X7Evidence := .floor [(0, (339556 / 1529)), (1, (1018112 / 4587)), (4, (1 / 9)), (6, (1 / 3)), (11, (1 / 9))]

def x7Reduce11D3K1G3C2 : X7Evidence := .floor [(0, (633668 / 4587)), (1, (633112 / 4587)), (4, (1 / 6)), (6, (1 / 3)), (12, (1 / 12))]

def x7Reduce11D3K1G3C3 : X7Evidence := .floor [(0, (402668 / 4587)), (1, (402112 / 4587)), (4, (1 / 5)), (6, (1 / 3)), (13, (1 / 15))]

def x7Reduce11D3K1G3C4 : X7Evidence := .floor [(0, (248668 / 4587)), (1, (82704 / 1529)), (4, (2 / 9)), (6, (1 / 3)), (14, (1 / 18))]

def x7Reduce11D3K1G3C5 : X7Evidence := .floor [(0, (138668 / 4587)), (1, (138112 / 4587)), (4, (5 / 21)), (6, (1 / 3)), (15, (1 / 21))]

def x7Reduce11D3K1G3C6 : X7Evidence := .floor [(0, (56168 / 4587)), (1, (55612 / 4587)), (4, (1 / 4)), (6, (1 / 3)), (16, (1 / 24))]

def x7Reduce11D3K1G3C7 : X7Evidence := .floor [(1, (7999633 / 21428935)), (3, (80710 / 92499)), (4, (75571 / 369996)), (16, (1 / 24)), (17, (2116 / 92499))]

def x7Reduce11D3K1G3C8 : X7Evidence := .floor [(1, (6803 / 38225)), (3, (2 / 3)), (4, (41779 / 165000)), (16, (8989 / 330000)), (17, (529 / 41250))]

def x7Reduce11D3K1G3C9 : X7Evidence := .floor [(1, (6803 / 38225)), (3, (2 / 3)), (4, (41779 / 165000)), (16, (8989 / 330000)), (17, (529 / 41250))]

def x7Reduce11D3K1G3 : ℕ → X7Evidence
  | 0 => x7Reduce11D3K1G3C0
  | 1 => x7Reduce11D3K1G3C0
  | 2 => x7Reduce11D3K1G3C0
  | 3 => x7Reduce11D3K1G3C1
  | 4 => x7Reduce11D3K1G3C2
  | 5 => x7Reduce11D3K1G3C3
  | 6 => x7Reduce11D3K1G3C4
  | 7 => x7Reduce11D3K1G3C5
  | 8 => x7Reduce11D3K1G3C6
  | 9 => x7Reduce11D3K1G3C7
  | 10 => x7Reduce11D3K1G3C8
  | 11 => x7Reduce11D3K1G3C9
  | _ => .floor []

def x7Reduce11D3K1G1C0 : X7Evidence := .floor [(0, (339556 / 1529)), (1, (1018112 / 4587)), (4, (1 / 9)), (6, (1 / 3)), (10, (1 / 9))]

def x7Reduce11D3K1G1C1 : X7Evidence := .floor [(0, (248668 / 4587)), (1, (82704 / 1529)), (4, (2 / 9)), (6, (1 / 3)), (11, (1 / 18))]

def x7Reduce11D3K1G1C2 : X7Evidence := .floor [(0, (16357468 / 334396887)), (3, (1283200 / 16840131)), (4, (12242413 / 50520393)), (6, (1 / 3)), (12, (2298859 / 50520393))]

def x7Reduce11D3K1G1C3 : X7Evidence := .floor [(0, (658388087 / 5550825027)), (3, (7378400 / 39933993)), (4, (35336275 / 119801979)), (6, (6414754 / 39933993)), (12, (2298859 / 119801979))]

def x7Reduce11D3K1G1 : ℕ → X7Evidence
  | 0 => x7Reduce11D3K1G1C0
  | 1 => x7Reduce11D3K1G1C0
  | 2 => x7Reduce11D3K1G1C0
  | 3 => x7Reduce11D3K1G1C0
  | 4 => x7Reduce11D3K1G1C1
  | 5 => x7Reduce11D3K1G1C1
  | 6 => x7Reduce11D3K1G1C1
  | 7 => x7Reduce11D3K1G1C2
  | 8 => x7Reduce11D3K1G1C2
  | 9 => x7Reduce11D3K1G1C2
  | 10 => x7Reduce11D3K1G1C3
  | 11 => x7Reduce11D3K1G1C3
  | _ => .floor []

def x7Reduce11D4K1G4C0 : X7Evidence := .floor [(0, (490589367 / 2427984724)), (3, (80200 / 30568153)), (4, (30247353 / 122272612)), (6, (1 / 4)), (10, (40100 / 30568153))]

def x7Reduce11D4K1G4C1 : X7Evidence := .floor [(0, (846268101 / 4225954172)), (3, (240600 / 53204459)), (4, (52562859 / 212817836)), (6, (1 / 4)), (11, (80200 / 53204459))]

def x7Reduce11D4K1G4C2 : X7Evidence := .floor [(0, (177839367 / 898984724)), (3, (80200 / 11318153)), (4, (11157753 / 45272612)), (6, (1 / 4)), (12, (20050 / 11318153))]

def x7Reduce11D4K1G4C3 : X7Evidence := .floor [(0, (115289367 / 593184724)), (3, (80200 / 7468153)), (4, (7339833 / 29872612)), (6, (1 / 4)), (13, (16040 / 7468153))]

def x7Reduce11D4K1G4C4 : X7Evidence := .floor [(0, (220768101 / 1167954172)), (3, (240600 / 14704459)), (4, (14383659 / 58817836)), (6, (1 / 4)), (14, (40100 / 14704459))]

def x7Reduce11D4K1G4C5 : X7Evidence := .floor [(0, (306625569 / 1705893068)), (3, (80200 / 3068153)), (4, (20835471 / 85908284)), (6, (1 / 4)), (15, (80200 / 21477071))]

def x7Reduce11D4K1G4C6 : X7Evidence := .floor [(0, (21464367 / 134484724)), (3, (80200 / 1693153)), (4, (1612953 / 6772612)), (6, (1 / 4)), (16, (10025 / 1693153))]

def x7Reduce11D4K1G4C7 : X7Evidence := .floor [(1, (15320697 / 86388500)), (3, (7713 / 12430)), (4, (9859 / 49720)), (6, (1073 / 24860)), (16, (2571 / 99440))]

def x7Reduce11D4K1G4C8 : X7Evidence := .floor [(1, (15320697 / 86388500)), (3, (7713 / 12430)), (4, (9859 / 49720)), (6, (1073 / 24860)), (16, (2571 / 99440))]

def x7Reduce11D4K1G4C9 : X7Evidence := .floor [(1, (15320697 / 86388500)), (3, (7713 / 12430)), (4, (9859 / 49720)), (6, (1073 / 24860)), (16, (2571 / 99440))]

def x7Reduce11D4K1G4 : ℕ → X7Evidence
  | 0 => x7Reduce11D4K1G4C0
  | 1 => x7Reduce11D4K1G4C0
  | 2 => x7Reduce11D4K1G4C0
  | 3 => x7Reduce11D4K1G4C1
  | 4 => x7Reduce11D4K1G4C2
  | 5 => x7Reduce11D4K1G4C3
  | 6 => x7Reduce11D4K1G4C4
  | 7 => x7Reduce11D4K1G4C5
  | 8 => x7Reduce11D4K1G4C6
  | 9 => x7Reduce11D4K1G4C7
  | 10 => x7Reduce11D4K1G4C8
  | 11 => x7Reduce11D4K1G4C9
  | _ => .floor []

def x7Reduce11D5K1G5C0 : X7Evidence := .floor [(0, (15953 / 15290)), (1, (374059 / 382250)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce11D5K1G5C1 : X7Evidence := .floor [(0, (15953 / 15290)), (1, (374059 / 382250)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce11D5K1G5C2 : X7Evidence := .floor [(0, (15953 / 15290)), (1, (374059 / 382250)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce11D5K1G5C3 : X7Evidence := .floor [(0, (15953 / 15290)), (1, (374059 / 382250)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce11D5K1G5C4 : X7Evidence := .floor [(0, (15953 / 15290)), (1, (374059 / 382250)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce11D5K1G5C5 : X7Evidence := .floor [(0, (15953 / 15290)), (1, (374059 / 382250)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce11D5K1G5C6 : X7Evidence := .floor [(0, (15953 / 15290)), (1, (374059 / 382250)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce11D5K1G5C7 : X7Evidence := .floor [(0, (15953 / 15290)), (1, (374059 / 382250)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce11D5K1G5C8 : X7Evidence := .floor [(0, (15953 / 15290)), (1, (374059 / 382250)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce11D5K1G5C9 : X7Evidence := .floor [(0, (15953 / 15290)), (1, (374059 / 382250)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce11D5K1G5 : ℕ → X7Evidence
  | 0 => x7Reduce11D5K1G5C0
  | 1 => x7Reduce11D5K1G5C0
  | 2 => x7Reduce11D5K1G5C0
  | 3 => x7Reduce11D5K1G5C1
  | 4 => x7Reduce11D5K1G5C2
  | 5 => x7Reduce11D5K1G5C3
  | 6 => x7Reduce11D5K1G5C4
  | 7 => x7Reduce11D5K1G5C5
  | 8 => x7Reduce11D5K1G5C6
  | 9 => x7Reduce11D5K1G5C7
  | 10 => x7Reduce11D5K1G5C8
  | 11 => x7Reduce11D5K1G5C9
  | _ => .floor []

def x7Reduce11D5K1G1C0 : X7Evidence := .floor [(0, (15953 / 15290)), (1, (374059 / 382250)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce11D5K1G1C1 : X7Evidence := .floor [(0, (15953 / 15290)), (1, (374059 / 382250)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce11D5K1G1C2 : X7Evidence := .floor [(0, (15953 / 15290)), (1, (374059 / 382250)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce11D5K1G1 : ℕ → X7Evidence
  | 0 => x7Reduce11D5K1G1C0
  | 1 => x7Reduce11D5K1G1C0
  | 2 => x7Reduce11D5K1G1C0
  | 3 => x7Reduce11D5K1G1C0
  | 4 => x7Reduce11D5K1G1C0
  | 5 => x7Reduce11D5K1G1C0
  | 6 => x7Reduce11D5K1G1C1
  | 7 => x7Reduce11D5K1G1C1
  | 8 => x7Reduce11D5K1G1C1
  | 9 => x7Reduce11D5K1G1C1
  | 10 => x7Reduce11D5K1G1C1
  | 11 => x7Reduce11D5K1G1C2
  | _ => .floor []

def x7Reduce11Cases : X7Type → ℕ → X7Evidence
  | ⟨1, 2, 0⟩ => x7Reduce11D1K2G1
  | ⟨1, 5, 0⟩ => x7Reduce11D1K5G1
  | ⟨2, 1, 0⟩ => x7Reduce11D2K1G2
  | ⟨2, 1, 1⟩ => x7Reduce11D2K1G1
  | ⟨2, 2, 0⟩ => x7Reduce11D2K2G2
  | ⟨2, 2, 1⟩ => x7Reduce11D2K2G1
  | ⟨3, 1, 0⟩ => x7Reduce11D3K1G3
  | ⟨3, 1, 1⟩ => x7Reduce11D3K1G1
  | ⟨3, 1, 2⟩ => x7Reduce11D3K1G1
  | ⟨4, 1, 0⟩ => x7Reduce11D4K1G4
  | ⟨5, 1, 0⟩ => x7Reduce11D5K1G5
  | ⟨5, 1, 1⟩ => x7Reduce11D5K1G1
  | ⟨5, 1, 2⟩ => x7Reduce11D5K1G1
  | ⟨5, 1, 3⟩ => x7Reduce11D5K1G1
  | ⟨5, 1, 4⟩ => x7Reduce11D5K1G1
  | _ => fun _ => .floor []

theorem x7Reduce11Cases_ok : ∀ ty ∈ x7NonSurvivors, ∀ q ≤ 11,
    (x7Reduce11Cases ty q).ok x7Reduce11Cell ty q = true := by
  intro ty hty q hq
  simp only [x7NonSurvivors, List.mem_cons, List.not_mem_nil, or_false] at hty
  rcases hty with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> interval_cases q <;> decide +kernel

def x7Reduce11Strip : X7Strip x7NonSurvivors := ⟨x7Reduce11Cell, x7Reduce11Cases, x7Reduce11Cases_ok⟩

end Erdos361.Certificates.Row24Signed
