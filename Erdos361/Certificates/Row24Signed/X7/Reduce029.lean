module

public import Erdos361.Certificates.Row24Signed.X7Checker
import Mathlib.Tactic.IntervalCases

/-! # Donor cuts for the lower packing reduction -/

@[expose] public section

namespace Erdos361.Certificates.Row24Signed

def x7Reduce29Cell : Cell := ⟨(397 / 896), (3829 / 8640), (-1 / 8), (1 / 2), (-1153541 / 5500000), (4914 / 6875), 0⟩

def x7Reduce29D1K2G1C0 : X7Evidence := .floor [(0, (2352 / 5489)), (2, 1), (4, (421 / 998)), (6, (525 / 998)), (10, (13 / 499))]

def x7Reduce29D1K2G1C1 : X7Evidence := .floor [(0, (15057 / 22)), (1, (30105 / 44)), (2, (5 / 6)), (6, (2 / 3)), (11, (1 / 6))]

def x7Reduce29D1K2G1C2 : X7Evidence := .floor [(0, (16744 / 33)), (1, (5580 / 11)), (2, (2 / 3)), (6, (2 / 3)), (12, (1 / 6))]

def x7Reduce29D1K2G1C3 : X7Evidence := .floor [(0, (21805 / 66)), (1, (14535 / 44)), (2, (1 / 2)), (6, (2 / 3)), (13, (1 / 6))]

def x7Reduce29D1K2G1C4 : X7Evidence := .floor [(0, (1687 / 11)), (1, (3375 / 22)), (2, (1 / 3)), (6, (2 / 3)), (14, (1 / 6))]

def x7Reduce29D1K2G1C5 : X7Evidence := .floor [(1, (288 / 649)), (2, (12 / 295)), (5, (223 / 885)), (6, (271 / 295)), (15, (259 / 885))]

def x7Reduce29D1K2G1C6 : X7Evidence := .floor [(0, (1699201 / 6506027)), (3, (265625 / 2365828)), (4, (839681 / 2365828)), (6, (133813 / 1182914)), (15, (114411 / 2365828))]

def x7Reduce29D1K2G1C7 : X7Evidence := .floor [(0, (1699201 / 6506027)), (3, (265625 / 2365828)), (4, (839681 / 2365828)), (6, (133813 / 1182914)), (15, (114411 / 2365828))]

def x7Reduce29D1K2G1 : ℕ → X7Evidence
  | 0 => x7Reduce29D1K2G1C0
  | 1 => x7Reduce29D1K2G1C0
  | 2 => x7Reduce29D1K2G1C0
  | 3 => x7Reduce29D1K2G1C0
  | 4 => x7Reduce29D1K2G1C0
  | 5 => x7Reduce29D1K2G1C1
  | 6 => x7Reduce29D1K2G1C2
  | 7 => x7Reduce29D1K2G1C3
  | 8 => x7Reduce29D1K2G1C4
  | 9 => x7Reduce29D1K2G1C5
  | 10 => x7Reduce29D1K2G1C6
  | 11 => x7Reduce29D1K2G1C7
  | _ => .floor []

def x7Reduce29D1K5G1C0 : X7Evidence := .floor [(0, (930916 / 171875)), (1, (911736 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce29D1K5G1C1 : X7Evidence := .floor [(0, (930916 / 171875)), (1, (911736 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce29D1K5G1 : ℕ → X7Evidence
  | 0 => x7Reduce29D1K5G1C0
  | 1 => x7Reduce29D1K5G1C0
  | 2 => x7Reduce29D1K5G1C0
  | 3 => x7Reduce29D1K5G1C0
  | 4 => x7Reduce29D1K5G1C0
  | 5 => x7Reduce29D1K5G1C0
  | 6 => x7Reduce29D1K5G1C0
  | 7 => x7Reduce29D1K5G1C0
  | 8 => x7Reduce29D1K5G1C0
  | 9 => x7Reduce29D1K5G1C0
  | 10 => x7Reduce29D1K5G1C0
  | 11 => x7Reduce29D1K5G1C1
  | _ => .floor []

def x7Reduce29D2K1G2C0 : X7Evidence := .floor [(0, (45297 / 22)), (1, (8235 / 4)), (2, (1 / 2)), (6, (1 / 2)), (10, (1 / 4))]

def x7Reduce29D2K1G2C1 : X7Evidence := .floor [(0, (78911 / 44)), (1, (157815 / 88)), (2, (1 / 4)), (6, (1 / 2)), (11, (1 / 4))]

def x7Reduce29D2K1G2C2 : X7Evidence := .floor [(0, (16807 / 11)), (1, (33615 / 22)), (6, (1 / 2)), (12, (1 / 4))]

def x7Reduce29D2K1G2C3 : X7Evidence := .floor [(0, (10759 / 11)), (1, (21519 / 22)), (4, (1 / 10)), (6, (1 / 2)), (13, (1 / 5))]

def x7Reduce29D2K1G2C4 : X7Evidence := .floor [(0, (6727 / 11)), (1, (13455 / 22)), (4, (1 / 6)), (6, (1 / 2)), (14, (1 / 6))]

def x7Reduce29D2K1G2C5 : X7Evidence := .floor [(0, (3847 / 11)), (1, (7695 / 22)), (4, (3 / 14)), (6, (1 / 2)), (15, (1 / 7))]

def x7Reduce29D2K1G2C6 : X7Evidence := .floor [(0, (1687 / 11)), (1, (3375 / 22)), (4, (1 / 4)), (6, (1 / 2)), (16, (1 / 8))]

def x7Reduce29D2K1G2C7 : X7Evidence := .floor [(0, (7 / 11)), (1, (15 / 22)), (4, (5 / 18)), (6, (1 / 2)), (17, (1 / 9))]

def x7Reduce29D2K1G2C8 : X7Evidence := .floor [(0, (3798214 / 15357221)), (3, (296875 / 2792222)), (4, (1167289 / 2792222)), (6, (183206 / 1396111)), (17, (114411 / 2792222))]

def x7Reduce29D2K1G2C9 : X7Evidence := .floor [(0, (3798214 / 15357221)), (3, (296875 / 2792222)), (4, (1167289 / 2792222)), (6, (183206 / 1396111)), (17, (114411 / 2792222))]

def x7Reduce29D2K1G2 : ℕ → X7Evidence
  | 0 => x7Reduce29D2K1G2C0
  | 1 => x7Reduce29D2K1G2C0
  | 2 => x7Reduce29D2K1G2C0
  | 3 => x7Reduce29D2K1G2C1
  | 4 => x7Reduce29D2K1G2C2
  | 5 => x7Reduce29D2K1G2C3
  | 6 => x7Reduce29D2K1G2C4
  | 7 => x7Reduce29D2K1G2C5
  | 8 => x7Reduce29D2K1G2C6
  | 9 => x7Reduce29D2K1G2C7
  | 10 => x7Reduce29D2K1G2C8
  | 11 => x7Reduce29D2K1G2C9
  | _ => .floor []

def x7Reduce29D2K1G1C0 : X7Evidence := .floor [(0, (45297 / 22)), (1, (8235 / 4)), (2, (1 / 2)), (6, (1 / 2)), (10, (1 / 4))]

def x7Reduce29D2K1G1C1 : X7Evidence := .floor [(0, (16807 / 11)), (1, (33615 / 22)), (6, (1 / 2)), (11, (1 / 4))]

def x7Reduce29D2K1G1C2 : X7Evidence := .floor [(0, (6727 / 11)), (1, (13455 / 22)), (4, (1 / 6)), (6, (1 / 2)), (12, (1 / 6))]

def x7Reduce29D2K1G1C3 : X7Evidence := .floor [(0, (1687 / 11)), (1, (3375 / 22)), (4, (1 / 4)), (6, (1 / 2)), (13, (1 / 8))]

def x7Reduce29D2K1G1C4 : X7Evidence := .shell [(0, (2219728 / 34375)), (1, (4456701 / 68750)), (3, (7 / 4))] [[(1, (337 / 1250)), (3, (1 / 4))], [(0, (1399342 / 543323)), (3, (109375 / 98786)), (4, (207273 / 49393)), (5, (59094 / 49393)), (7, (375742 / 49393))], [(1, (8207 / 2750)), (3, (5 / 4)), (5, 1), (6, 1)], [(1, (1080 / 2651)), (2, (9 / 241)), (4, (5079 / 964)), (5, (4115 / 964)), (7, (705 / 482))]]

def x7Reduce29D2K1G1C5 : X7Evidence := .floor [(0, (1211 / 33)), (1, (801 / 22)), (4, (13 / 30)), (6, (1 / 6)), (14, (1 / 30))]

def x7Reduce29D2K1G1 : ℕ → X7Evidence
  | 0 => x7Reduce29D2K1G1C0
  | 1 => x7Reduce29D2K1G1C0
  | 2 => x7Reduce29D2K1G1C0
  | 3 => x7Reduce29D2K1G1C1
  | 4 => x7Reduce29D2K1G1C1
  | 5 => x7Reduce29D2K1G1C2
  | 6 => x7Reduce29D2K1G1C2
  | 7 => x7Reduce29D2K1G1C3
  | 8 => x7Reduce29D2K1G1C3
  | 9 => x7Reduce29D2K1G1C4
  | 10 => x7Reduce29D2K1G1C4
  | 11 => x7Reduce29D2K1G1C5
  | _ => .floor []

def x7Reduce29D2K2G2C0 : X7Evidence := .floor [(0, (1120 / 5489)), (4, (124 / 499)), (6, (125 / 499)), (10, (1 / 1996))]

def x7Reduce29D2K2G2C1 : X7Evidence := .floor [(0, (14099953 / 69293323)), (3, (15625 / 25197572)), (4, (3126259 / 12598786)), (6, (3157509 / 12598786)), (11, (15625 / 25197572))]

def x7Reduce29D2K2G2C2 : X7Evidence := .floor [(0, (10699906 / 52821021)), (3, (15625 / 9603822)), (4, (396253 / 1600637)), (6, (1204384 / 4801911)), (12, (15625 / 19207644))]

def x7Reduce29D2K2G2C3 : X7Evidence := .floor [(0, (7299859 / 36348719)), (3, (46875 / 13217716)), (4, (1628777 / 6608858)), (6, (1660027 / 6608858)), (13, (15625 / 13217716))]

def x7Reduce29D2K2G2C4 : X7Evidence := .floor [(0, (3899812 / 19876417)), (3, (15625 / 1806947)), (4, (440018 / 1806947)), (6, (455643 / 1806947)), (14, (15625 / 7227788))]

def x7Reduce29D2K2G2C5 : X7Evidence := .floor [(0, (99953 / 680823)), (3, (15625 / 247572)), (4, (8753 / 41262)), (6, (32509 / 123786)), (15, (3125 / 247572))]

def x7Reduce29D2K2G2C6 : X7Evidence := .floor [(0, (2298919 / 13012054)), (3, (359375 / 4731656)), (4, (1136039 / 4731656)), (6, (528957 / 2365828)), (15, (15625 / 4731656))]

def x7Reduce29D2K2G2C7 : X7Evidence := .floor [(0, (2298919 / 13012054)), (3, (359375 / 4731656)), (4, (1136039 / 4731656)), (6, (528957 / 2365828)), (15, (15625 / 4731656))]

def x7Reduce29D2K2G2 : ℕ → X7Evidence
  | 0 => x7Reduce29D2K2G2C0
  | 1 => x7Reduce29D2K2G2C0
  | 2 => x7Reduce29D2K2G2C0
  | 3 => x7Reduce29D2K2G2C0
  | 4 => x7Reduce29D2K2G2C0
  | 5 => x7Reduce29D2K2G2C1
  | 6 => x7Reduce29D2K2G2C2
  | 7 => x7Reduce29D2K2G2C3
  | 8 => x7Reduce29D2K2G2C4
  | 9 => x7Reduce29D2K2G2C5
  | 10 => x7Reduce29D2K2G2C6
  | 11 => x7Reduce29D2K2G2C7
  | _ => .floor []

def x7Reduce29D2K2G1C0 : X7Evidence := .floor [(0, (1120 / 5489)), (4, (124 / 499)), (6, (125 / 499)), (10, (1 / 1996))]

def x7Reduce29D2K2G1C1 : X7Evidence := .floor [(0, (10699906 / 52821021)), (3, (15625 / 9603822)), (4, (396253 / 1600637)), (6, (1204384 / 4801911)), (11, (15625 / 19207644))]

def x7Reduce29D2K2G1C2 : X7Evidence := .floor [(0, (3899812 / 19876417)), (3, (15625 / 1806947)), (4, (440018 / 1806947)), (6, (455643 / 1806947)), (12, (15625 / 7227788))]

def x7Reduce29D2K2G1C3 : X7Evidence := .shell [(0, (2219728 / 34375)), (1, (4456701 / 68750)), (3, (7 / 4))] [[(1, (337 / 1250)), (3, (1 / 4))], [(0, (1399342 / 543323)), (3, (109375 / 98786)), (4, (256666 / 49393)), (5, (207273 / 49393)), (7, (375742 / 49393))], [(1, (945 / 1276)), (2, (63 / 928)), (5, (1223 / 1856)), (6, (6201 / 1856)), (7, (7467 / 928))], [(1, (1080 / 2651)), (2, (9 / 241)), (4, (2187 / 964)), (5, (5079 / 964)), (7, (705 / 482))]]

def x7Reduce29D2K2G1C4 : X7Evidence := .floor [(0, (2032926 / 10609841)), (3, (203125 / 5787186)), (4, (474453 / 1929062)), (6, (229414 / 964531)), (13, (15625 / 11574372))]

def x7Reduce29D2K2G1 : ℕ → X7Evidence
  | 0 => x7Reduce29D2K2G1C0
  | 1 => x7Reduce29D2K2G1C0
  | 2 => x7Reduce29D2K2G1C0
  | 3 => x7Reduce29D2K2G1C0
  | 4 => x7Reduce29D2K2G1C0
  | 5 => x7Reduce29D2K2G1C1
  | 6 => x7Reduce29D2K2G1C1
  | 7 => x7Reduce29D2K2G1C2
  | 8 => x7Reduce29D2K2G1C2
  | 9 => x7Reduce29D2K2G1C3
  | 10 => x7Reduce29D2K2G1C3
  | 11 => x7Reduce29D2K2G1C4
  | _ => .floor []

def x7Reduce29D3K1G3C0 : X7Evidence := .floor [(0, (46984 / 33)), (1, (15660 / 11)), (6, (1 / 3)), (10, (1 / 6))]

def x7Reduce29D3K1G3C1 : X7Evidence := .floor [(0, (26824 / 33)), (1, (8940 / 11)), (4, (1 / 9)), (6, (1 / 3)), (11, (1 / 9))]

def x7Reduce29D3K1G3C2 : X7Evidence := .floor [(0, (16744 / 33)), (1, (5580 / 11)), (4, (1 / 6)), (6, (1 / 3)), (12, (1 / 12))]

def x7Reduce29D3K1G3C3 : X7Evidence := .floor [(0, (10696 / 33)), (1, 324), (4, (1 / 5)), (6, (1 / 3)), (13, (1 / 15))]

def x7Reduce29D3K1G3C4 : X7Evidence := .floor [(0, (6664 / 33)), (1, (2220 / 11)), (4, (2 / 9)), (6, (1 / 3)), (14, (1 / 18))]

def x7Reduce29D3K1G3C5 : X7Evidence := .floor [(0, (344 / 3)), (1, (1260 / 11)), (4, (5 / 21)), (6, (1 / 3)), (15, (1 / 21))]

def x7Reduce29D3K1G3C6 : X7Evidence := .floor [(0, (1624 / 33)), (1, (540 / 11)), (4, (1 / 4)), (6, (1 / 3)), (16, (1 / 24))]

def x7Reduce29D3K1G3C7 : X7Evidence := .floor [(0, (114232 / 1231989)), (3, (31250 / 783993)), (4, (196313 / 783993)), (6, (1 / 3)), (17, (32509 / 783993))]

def x7Reduce29D3K1G3C8 : X7Evidence := .floor [(0, (9195676 / 46071663)), (3, (359375 / 4188333)), (4, (422025 / 1396111)), (6, (810949 / 4188333)), (17, (65018 / 4188333))]

def x7Reduce29D3K1G3C9 : X7Evidence := .floor [(0, (9195676 / 46071663)), (3, (359375 / 4188333)), (4, (422025 / 1396111)), (6, (810949 / 4188333)), (17, (65018 / 4188333))]

def x7Reduce29D3K1G3 : ℕ → X7Evidence
  | 0 => x7Reduce29D3K1G3C0
  | 1 => x7Reduce29D3K1G3C0
  | 2 => x7Reduce29D3K1G3C0
  | 3 => x7Reduce29D3K1G3C1
  | 4 => x7Reduce29D3K1G3C2
  | 5 => x7Reduce29D3K1G3C3
  | 6 => x7Reduce29D3K1G3C4
  | 7 => x7Reduce29D3K1G3C5
  | 8 => x7Reduce29D3K1G3C6
  | 9 => x7Reduce29D3K1G3C7
  | 10 => x7Reduce29D3K1G3C8
  | 11 => x7Reduce29D3K1G3C9
  | _ => .floor []

def x7Reduce29D3K1G1C0 : X7Evidence := .floor [(0, (26824 / 33)), (1, (8940 / 11)), (4, (1 / 9)), (6, (1 / 3)), (10, (1 / 9))]

def x7Reduce29D3K1G1C1 : X7Evidence := .floor [(0, (6664 / 33)), (1, (2220 / 11)), (4, (2 / 9)), (6, (1 / 3)), (11, (1 / 18))]

def x7Reduce29D3K1G1C2 : X7Evidence := .floor [(0, (114232 / 1231989)), (3, (31250 / 783993)), (4, (196313 / 783993)), (6, (1 / 3)), (12, (32509 / 783993))]

def x7Reduce29D3K1G1C3 : X7Evidence := .floor [(0, (9195676 / 46071663)), (3, (359375 / 4188333)), (4, (422025 / 1396111)), (6, (810949 / 4188333)), (12, (65018 / 4188333))]

def x7Reduce29D3K1G1 : ℕ → X7Evidence
  | 0 => x7Reduce29D3K1G1C0
  | 1 => x7Reduce29D3K1G1C0
  | 2 => x7Reduce29D3K1G1C0
  | 3 => x7Reduce29D3K1G1C0
  | 4 => x7Reduce29D3K1G1C1
  | 5 => x7Reduce29D3K1G1C1
  | 6 => x7Reduce29D3K1G1C1
  | 7 => x7Reduce29D3K1G1C2
  | 8 => x7Reduce29D3K1G1C2
  | 9 => x7Reduce29D3K1G1C2
  | 10 => x7Reduce29D3K1G1C3
  | 11 => x7Reduce29D3K1G1C3
  | _ => .floor []

def x7Reduce29D4K1G4C0 : X7Evidence := .floor [(0, (160389 / 786074)), (3, (15625 / 22010072)), (4, (5486893 / 22010072)), (6, (1 / 4)), (10, (15625 / 44020144))]

def x7Reduce29D4K1G4C1 : X7Evidence := .floor [(0, (3042837 / 14940442)), (3, (46875 / 38030216)), (4, (1184538 / 4753777)), (6, (1 / 4)), (11, (15625 / 38030216))]

def x7Reduce29D4K1G4C2 : X7Evidence := .floor [(0, (71031 / 349646)), (3, (15625 / 8010072)), (4, (3989411 / 16020144)), (6, (1 / 4)), (12, (15625 / 32040288))]

def x7Reduce29D4K1G4C3 : X7Evidence := .floor [(0, (414279 / 2046814)), (3, (15625 / 5210072)), (4, (324067 / 1302518)), (6, (1 / 4)), (13, (3125 / 5210072))]

def x7Reduce29D4K1G4C4 : X7Evidence := .floor [(0, (792837 / 3940442)), (3, (46875 / 10030216)), (4, (2491929 / 10030216)), (6, (1 / 4)), (14, (15625 / 20060432))]

def x7Reduce29D4K1G4C5 : X7Evidence := .floor [(0, (366651 / 1842566)), (3, (15625 / 2010072)), (4, (435797 / 1758813)), (6, (1 / 4)), (15, (15625 / 14070504))]

def x7Reduce29D4K1G4C6 : X7Evidence := .floor [(0, (76779 / 396814)), (3, (15625 / 1010072)), (4, (994447 / 4040288)), (6, (1 / 4)), (16, (15625 / 8080576))]

def x7Reduce29D4K1G4C7 : X7Evidence := .floor [(0, (128511 / 821326)), (3, (140625 / 2090648)), (4, (122853 / 522662)), (6, (1 / 4)), (17, (15625 / 2090648))]

def x7Reduce29D4K1G4C8 : X7Evidence := .floor [(0, (2698731 / 15357221)), (3, (421875 / 5584444)), (4, (1364861 / 5584444)), (6, (627743 / 2792222)), (17, (15625 / 5584444))]

def x7Reduce29D4K1G4C9 : X7Evidence := .floor [(0, (2698731 / 15357221)), (3, (421875 / 5584444)), (4, (1364861 / 5584444)), (6, (627743 / 2792222)), (17, (15625 / 5584444))]

def x7Reduce29D4K1G4 : ℕ → X7Evidence
  | 0 => x7Reduce29D4K1G4C0
  | 1 => x7Reduce29D4K1G4C0
  | 2 => x7Reduce29D4K1G4C0
  | 3 => x7Reduce29D4K1G4C1
  | 4 => x7Reduce29D4K1G4C2
  | 5 => x7Reduce29D4K1G4C3
  | 6 => x7Reduce29D4K1G4C4
  | 7 => x7Reduce29D4K1G4C5
  | 8 => x7Reduce29D4K1G4C6
  | 9 => x7Reduce29D4K1G4C7
  | 10 => x7Reduce29D4K1G4C8
  | 11 => x7Reduce29D4K1G4C9
  | _ => .floor []

def x7Reduce29D5K1G5C0 : X7Evidence := .floor [(0, (930916 / 171875)), (1, (911736 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce29D5K1G5C1 : X7Evidence := .floor [(0, (930916 / 171875)), (1, (911736 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce29D5K1G5C2 : X7Evidence := .floor [(0, (930916 / 171875)), (1, (911736 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce29D5K1G5C3 : X7Evidence := .floor [(0, (930916 / 171875)), (1, (911736 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce29D5K1G5C4 : X7Evidence := .floor [(0, (930916 / 171875)), (1, (911736 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce29D5K1G5C5 : X7Evidence := .floor [(0, (930916 / 171875)), (1, (911736 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce29D5K1G5C6 : X7Evidence := .floor [(0, (930916 / 171875)), (1, (911736 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce29D5K1G5C7 : X7Evidence := .floor [(0, (930916 / 171875)), (1, (911736 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce29D5K1G5C8 : X7Evidence := .floor [(0, (930916 / 171875)), (1, (911736 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce29D5K1G5C9 : X7Evidence := .floor [(0, (930916 / 171875)), (1, (911736 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce29D5K1G5 : ℕ → X7Evidence
  | 0 => x7Reduce29D5K1G5C0
  | 1 => x7Reduce29D5K1G5C0
  | 2 => x7Reduce29D5K1G5C0
  | 3 => x7Reduce29D5K1G5C1
  | 4 => x7Reduce29D5K1G5C2
  | 5 => x7Reduce29D5K1G5C3
  | 6 => x7Reduce29D5K1G5C4
  | 7 => x7Reduce29D5K1G5C5
  | 8 => x7Reduce29D5K1G5C6
  | 9 => x7Reduce29D5K1G5C7
  | 10 => x7Reduce29D5K1G5C8
  | 11 => x7Reduce29D5K1G5C9
  | _ => .floor []

def x7Reduce29D5K1G1C0 : X7Evidence := .floor [(0, (930916 / 171875)), (1, (911736 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce29D5K1G1C1 : X7Evidence := .floor [(0, (930916 / 171875)), (1, (911736 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce29D5K1G1C2 : X7Evidence := .floor [(0, (930916 / 171875)), (1, (911736 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce29D5K1G1 : ℕ → X7Evidence
  | 0 => x7Reduce29D5K1G1C0
  | 1 => x7Reduce29D5K1G1C0
  | 2 => x7Reduce29D5K1G1C0
  | 3 => x7Reduce29D5K1G1C0
  | 4 => x7Reduce29D5K1G1C0
  | 5 => x7Reduce29D5K1G1C0
  | 6 => x7Reduce29D5K1G1C1
  | 7 => x7Reduce29D5K1G1C1
  | 8 => x7Reduce29D5K1G1C1
  | 9 => x7Reduce29D5K1G1C1
  | 10 => x7Reduce29D5K1G1C1
  | 11 => x7Reduce29D5K1G1C2
  | _ => .floor []

def x7Reduce29Cases : X7Type → ℕ → X7Evidence
  | ⟨1, 2, 0⟩ => x7Reduce29D1K2G1
  | ⟨1, 5, 0⟩ => x7Reduce29D1K5G1
  | ⟨2, 1, 0⟩ => x7Reduce29D2K1G2
  | ⟨2, 1, 1⟩ => x7Reduce29D2K1G1
  | ⟨2, 2, 0⟩ => x7Reduce29D2K2G2
  | ⟨2, 2, 1⟩ => x7Reduce29D2K2G1
  | ⟨3, 1, 0⟩ => x7Reduce29D3K1G3
  | ⟨3, 1, 1⟩ => x7Reduce29D3K1G1
  | ⟨3, 1, 2⟩ => x7Reduce29D3K1G1
  | ⟨4, 1, 0⟩ => x7Reduce29D4K1G4
  | ⟨5, 1, 0⟩ => x7Reduce29D5K1G5
  | ⟨5, 1, 1⟩ => x7Reduce29D5K1G1
  | ⟨5, 1, 2⟩ => x7Reduce29D5K1G1
  | ⟨5, 1, 3⟩ => x7Reduce29D5K1G1
  | ⟨5, 1, 4⟩ => x7Reduce29D5K1G1
  | _ => fun _ => .floor []

theorem x7Reduce29Cases_ok : ∀ ty ∈ x7NonSurvivors, ∀ q ≤ 11,
    (x7Reduce29Cases ty q).ok x7Reduce29Cell ty q = true := by
  intro ty hty q hq
  simp only [x7NonSurvivors, List.mem_cons, List.not_mem_nil, or_false] at hty
  rcases hty with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> interval_cases q <;> decide +kernel

def x7Reduce29Strip : X7Strip x7NonSurvivors := ⟨x7Reduce29Cell, x7Reduce29Cases, x7Reduce29Cases_ok⟩

end Erdos361.Certificates.Row24Signed
