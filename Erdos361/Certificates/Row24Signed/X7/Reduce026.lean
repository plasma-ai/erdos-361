module

public import Erdos361.Certificates.Row24Signed.X7Checker
import Mathlib.Tactic.IntervalCases

/-! # Donor cuts for the lower packing reduction -/

@[expose] public section

namespace Erdos361.Certificates.Row24Signed

def x7Reduce26Cell : Cell := ⟨(2677 / 6048), (3349 / 7560), (-1 / 8), (1 / 2), (-1153541 / 5500000), (4914 / 6875), 0⟩

def x7Reduce26D1K2G1C0 : X7Evidence := .floor [(0, (15876 / 37081)), (2, 1), (4, (2837 / 6742)), (6, (3549 / 6742)), (10, (89 / 3371))]

def x7Reduce26D1K2G1C1 : X7Evidence := .floor [(0, 171), (1, (7515 / 44)), (2, (5 / 6)), (6, (2 / 3)), (11, (1 / 6))]

def x7Reduce26D1K2G1C2 : X7Evidence := .floor [(0, (4184 / 33)), (1, (380 / 3)), (2, (2 / 3)), (6, (2 / 3)), (12, (1 / 6))]

def x7Reduce26D1K2G1C3 : X7Evidence := .floor [(0, (2725 / 33)), (1, (10895 / 132)), (2, (1 / 2)), (6, (2 / 3)), (13, (1 / 6))]

def x7Reduce26D1K2G1C4 : X7Evidence := .floor [(0, (422 / 11)), (1, (845 / 22)), (2, (1 / 3)), (6, (2 / 3)), (14, (1 / 6))]

def x7Reduce26D1K2G1C5 : X7Evidence := .floor [(1, (252 / 583)), (2, (12 / 265)), (5, (193 / 795)), (6, (241 / 265)), (15, (229 / 795))]

def x7Reduce26D1K2G1C6 : X7Evidence := .floor [(0, (45878427 / 183640754)), (3, (2390625 / 16694614)), (4, (2928964 / 8347307)), (6, (1708963 / 16694614)), (15, (829793 / 16694614))]

def x7Reduce26D1K2G1C7 : X7Evidence := .floor [(0, (45878427 / 183640754)), (3, (2390625 / 16694614)), (4, (2928964 / 8347307)), (6, (1708963 / 16694614)), (15, (829793 / 16694614))]

def x7Reduce26D1K2G1 : ℕ → X7Evidence
  | 0 => x7Reduce26D1K2G1C0
  | 1 => x7Reduce26D1K2G1C0
  | 2 => x7Reduce26D1K2G1C0
  | 3 => x7Reduce26D1K2G1C0
  | 4 => x7Reduce26D1K2G1C0
  | 5 => x7Reduce26D1K2G1C1
  | 6 => x7Reduce26D1K2G1C2
  | 7 => x7Reduce26D1K2G1C3
  | 8 => x7Reduce26D1K2G1C4
  | 9 => x7Reduce26D1K2G1C5
  | 10 => x7Reduce26D1K2G1C6
  | 11 => x7Reduce26D1K2G1C7
  | _ => .floor []

def x7Reduce26D1K5G1C0 : X7Evidence := .floor [(0, (223139 / 171875)), (1, (203959 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce26D1K5G1C1 : X7Evidence := .floor [(0, (223139 / 171875)), (1, (203959 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce26D1K5G1 : ℕ → X7Evidence
  | 0 => x7Reduce26D1K5G1C0
  | 1 => x7Reduce26D1K5G1C0
  | 2 => x7Reduce26D1K5G1C0
  | 3 => x7Reduce26D1K5G1C0
  | 4 => x7Reduce26D1K5G1C0
  | 5 => x7Reduce26D1K5G1C0
  | 6 => x7Reduce26D1K5G1C0
  | 7 => x7Reduce26D1K5G1C0
  | 8 => x7Reduce26D1K5G1C0
  | 9 => x7Reduce26D1K5G1C0
  | 10 => x7Reduce26D1K5G1C0
  | 11 => x7Reduce26D1K5G1C1
  | _ => .floor []

def x7Reduce26D2K1G2C0 : X7Evidence := .floor [(0, (5661 / 11)), (1, (22635 / 44)), (2, (1 / 2)), (6, (1 / 2)), (10, (1 / 4))]

def x7Reduce26D2K1G2C1 : X7Evidence := .floor [(0, (9863 / 22)), (1, (39445 / 88)), (2, (1 / 4)), (6, (1 / 2)), (11, (1 / 4))]

def x7Reduce26D2K1G2C2 : X7Evidence := .floor [(0, 382), (1, (8405 / 22)), (6, (1 / 2)), (12, (1 / 4))]

def x7Reduce26D2K1G2C3 : X7Evidence := .floor [(0, (2690 / 11)), (1, (5381 / 22)), (4, (1 / 10)), (6, (1 / 2)), (13, (1 / 5))]

def x7Reduce26D2K1G2C4 : X7Evidence := .floor [(0, (1682 / 11)), (1, (3365 / 22)), (4, (1 / 6)), (6, (1 / 2)), (14, (1 / 6))]

def x7Reduce26D2K1G2C5 : X7Evidence := .floor [(0, (962 / 11)), (1, (175 / 2)), (4, (3 / 14)), (6, (1 / 2)), (15, (1 / 7))]

def x7Reduce26D2K1G2C6 : X7Evidence := .floor [(0, (422 / 11)), (1, (845 / 22)), (4, (1 / 4)), (6, (1 / 2)), (16, (1 / 8))]

def x7Reduce26D2K1G2C7 : X7Evidence := .floor [(0, (2 / 11)), (1, (5 / 22)), (4, (5 / 18)), (6, (1 / 2)), (17, (1 / 9))]

def x7Reduce26D2K1G2C8 : X7Evidence := .floor [(0, (5697321 / 24117544)), (3, (296875 / 2192504)), (4, (4103341 / 9866268)), (6, (266459 / 2192504)), (17, (829793 / 19732536))]

def x7Reduce26D2K1G2C9 : X7Evidence := .floor [(0, (5697321 / 24117544)), (3, (296875 / 2192504)), (4, (4103341 / 9866268)), (6, (266459 / 2192504)), (17, (829793 / 19732536))]

def x7Reduce26D2K1G2 : ℕ → X7Evidence
  | 0 => x7Reduce26D2K1G2C0
  | 1 => x7Reduce26D2K1G2C0
  | 2 => x7Reduce26D2K1G2C0
  | 3 => x7Reduce26D2K1G2C1
  | 4 => x7Reduce26D2K1G2C2
  | 5 => x7Reduce26D2K1G2C3
  | 6 => x7Reduce26D2K1G2C4
  | 7 => x7Reduce26D2K1G2C5
  | 8 => x7Reduce26D2K1G2C6
  | 9 => x7Reduce26D2K1G2C7
  | 10 => x7Reduce26D2K1G2C8
  | 11 => x7Reduce26D2K1G2C9
  | _ => .floor []

def x7Reduce26D2K1G1C0 : X7Evidence := .floor [(0, (5661 / 11)), (1, (22635 / 44)), (2, (1 / 2)), (6, (1 / 2)), (10, (1 / 4))]

def x7Reduce26D2K1G1C1 : X7Evidence := .floor [(0, 382), (1, (8405 / 22)), (6, (1 / 2)), (11, (1 / 4))]

def x7Reduce26D2K1G1C2 : X7Evidence := .floor [(0, (1682 / 11)), (1, (3365 / 22)), (4, (1 / 6)), (6, (1 / 2)), (12, (1 / 6))]

def x7Reduce26D2K1G1C3 : X7Evidence := .floor [(0, (422 / 11)), (1, (845 / 22)), (4, (1 / 4)), (6, (1 / 2)), (13, (1 / 8))]

def x7Reduce26D2K1G1C4 : X7Evidence := .shell [(0, (2236973 / 137500)), (1, (2271463 / 137500)), (3, (7 / 4))] [[(1, (337 / 1250)), (3, (1 / 4))], [(0, (18891117 / 7580848)), (3, (984375 / 689168)), (4, (5562721 / 1378336)), (5, (1427713 / 1378336)), (7, (5463967 / 689168))], [(1, (8207 / 2750)), (3, (5 / 4)), (5, 1), (6, 1)], [(1, (945 / 2321)), (2, (9 / 211)), (4, (4449 / 844)), (5, (3605 / 844)), (7, (615 / 422))]]

def x7Reduce26D2K1G1C5 : X7Evidence := .floor [(0, (298 / 33)), (1, (577 / 66)), (4, (13 / 30)), (6, (1 / 6)), (14, (1 / 30))]

def x7Reduce26D2K1G1 : ℕ → X7Evidence
  | 0 => x7Reduce26D2K1G1C0
  | 1 => x7Reduce26D2K1G1C0
  | 2 => x7Reduce26D2K1G1C0
  | 3 => x7Reduce26D2K1G1C1
  | 4 => x7Reduce26D2K1G1C1
  | 5 => x7Reduce26D2K1G1C2
  | 6 => x7Reduce26D2K1G1C2
  | 7 => x7Reduce26D2K1G1C3
  | 8 => x7Reduce26D2K1G1C3
  | 9 => x7Reduce26D2K1G1C4
  | 10 => x7Reduce26D2K1G1C4
  | 11 => x7Reduce26D2K1G1C5
  | _ => .floor []

def x7Reduce26D2K2G2C0 : X7Evidence := .floor [(0, (7560 / 37081)), (4, (836 / 3371)), (6, (845 / 3371)), (10, (9 / 13484))]

def x7Reduce26D2K2G2C1 : X7Evidence := .floor [(0, (380698731 / 1874161696)), (3, (140625 / 170378336)), (4, (42172709 / 170378336)), (6, (42735209 / 170378336)), (11, (140625 / 170378336))]

def x7Reduce26D2K2G2C2 : X7Evidence := .floor [(0, (144448731 / 715380446)), (3, (140625 / 65034586)), (4, (16047709 / 65034586)), (6, (16328959 / 65034586)), (12, (140625 / 130069172))]

def x7Reduce26D2K2G2C3 : X7Evidence := .floor [(0, (197096193 / 987360088)), (3, (421875 / 89760008)), (4, (22018127 / 89760008)), (6, (22580627 / 89760008)), (13, (140625 / 89760008))]

def x7Reduce26D2K2G2C4 : X7Evidence := .floor [(0, (26323731 / 135989821)), (3, (140625 / 12362711)), (4, (2985209 / 12362711)), (6, (3125834 / 12362711)), (14, (140625 / 49450844))]

def x7Reduce26D2K2G2C5 : X7Evidence := .floor [(0, (2698731 / 20111696)), (3, (140625 / 1828336)), (4, (372709 / 1828336)), (6, (485209 / 1828336)), (15, (28125 / 1828336))]

def x7Reduce26D2K2G2C6 : X7Evidence := .floor [(0, (62070813 / 367281508)), (3, (3234375 / 33389228)), (4, (1981358 / 8347307)), (6, (7222307 / 33389228)), (15, (140625 / 33389228))]

def x7Reduce26D2K2G2C7 : X7Evidence := .floor [(0, (62070813 / 367281508)), (3, (3234375 / 33389228)), (4, (1981358 / 8347307)), (6, (7222307 / 33389228)), (15, (140625 / 33389228))]

def x7Reduce26D2K2G2 : ℕ → X7Evidence
  | 0 => x7Reduce26D2K2G2C0
  | 1 => x7Reduce26D2K2G2C0
  | 2 => x7Reduce26D2K2G2C0
  | 3 => x7Reduce26D2K2G2C0
  | 4 => x7Reduce26D2K2G2C0
  | 5 => x7Reduce26D2K2G2C1
  | 6 => x7Reduce26D2K2G2C2
  | 7 => x7Reduce26D2K2G2C3
  | 8 => x7Reduce26D2K2G2C4
  | 9 => x7Reduce26D2K2G2C5
  | 10 => x7Reduce26D2K2G2C6
  | 11 => x7Reduce26D2K2G2C7
  | _ => .floor []

def x7Reduce26D2K2G1C0 : X7Evidence := .floor [(0, (7560 / 37081)), (4, (836 / 3371)), (6, (845 / 3371)), (10, (9 / 13484))]

def x7Reduce26D2K2G1C1 : X7Evidence := .floor [(0, (144448731 / 715380446)), (3, (140625 / 65034586)), (4, (16047709 / 65034586)), (6, (16328959 / 65034586)), (11, (140625 / 130069172))]

def x7Reduce26D2K2G1C2 : X7Evidence := .floor [(0, (26323731 / 135989821)), (3, (140625 / 12362711)), (4, (2985209 / 12362711)), (6, (3125834 / 12362711)), (12, (140625 / 49450844))]

def x7Reduce26D2K2G1C3 : X7Evidence := .shell [(0, (2236973 / 137500)), (1, (2271463 / 137500)), (3, (7 / 4))] [[(1, (337 / 1250)), (3, (1 / 4))], [(0, (18891117 / 7580848)), (3, (984375 / 689168)), (4, (6941057 / 1378336)), (5, (5562721 / 1378336)), (7, (5463967 / 689168))], [(1, (6615 / 8888)), (2, (63 / 808)), (5, (1073 / 1616)), (6, (5391 / 1616)), (7, (6477 / 808))], [(1, (945 / 2321)), (2, (9 / 211)), (4, (1917 / 844)), (5, (4449 / 844)), (7, (615 / 422))]]

def x7Reduce26D2K2G1C4 : X7Evidence := .floor [(0, (9148167 / 48750922)), (3, (203125 / 4431902)), (4, (542269 / 2215951)), (6, (1037663 / 4431902)), (13, (15625 / 8863804))]

def x7Reduce26D2K2G1 : ℕ → X7Evidence
  | 0 => x7Reduce26D2K2G1C0
  | 1 => x7Reduce26D2K2G1C0
  | 2 => x7Reduce26D2K2G1C0
  | 3 => x7Reduce26D2K2G1C0
  | 4 => x7Reduce26D2K2G1C0
  | 5 => x7Reduce26D2K2G1C1
  | 6 => x7Reduce26D2K2G1C1
  | 7 => x7Reduce26D2K2G1C2
  | 8 => x7Reduce26D2K2G1C2
  | 9 => x7Reduce26D2K2G1C3
  | 10 => x7Reduce26D2K2G1C3
  | 11 => x7Reduce26D2K2G1C4
  | _ => .floor []

def x7Reduce26D3K1G3C0 : X7Evidence := .floor [(0, (11744 / 33)), (1, (11740 / 33)), (6, (1 / 3)), (10, (1 / 6))]

def x7Reduce26D3K1G3C1 : X7Evidence := .floor [(0, (6704 / 33)), (1, (6700 / 33)), (4, (1 / 9)), (6, (1 / 3)), (11, (1 / 9))]

def x7Reduce26D3K1G3C2 : X7Evidence := .floor [(0, (4184 / 33)), (1, (380 / 3)), (4, (1 / 6)), (6, (1 / 3)), (12, (1 / 12))]

def x7Reduce26D3K1G3C3 : X7Evidence := .floor [(0, (2672 / 33)), (1, (2668 / 33)), (4, (1 / 5)), (6, (1 / 3)), (13, (1 / 15))]

def x7Reduce26D3K1G3C4 : X7Evidence := .floor [(0, (1664 / 33)), (1, (1660 / 33)), (4, (2 / 9)), (6, (1 / 3)), (14, (1 / 18))]

def x7Reduce26D3K1G3C5 : X7Evidence := .floor [(0, (944 / 33)), (1, (940 / 33)), (4, (5 / 21)), (6, (1 / 3)), (15, (1 / 21))]

def x7Reduce26D3K1G3C6 : X7Evidence := .floor [(0, (404 / 33)), (1, (400 / 33)), (4, (1 / 4)), (6, (1 / 3)), (16, (1 / 24))]

def x7Reduce26D3K1G3C7 : X7Evidence := .floor [(0, (57116 / 664257)), (3, (62500 / 1268127)), (4, (2833963 / 11413143)), (6, (1 / 3)), (17, (485209 / 11413143))]

def x7Reduce26D3K1G3C8 : X7Evidence := .floor [(0, (2298919 / 12058772)), (3, (359375 / 3288756)), (4, (4447925 / 14799402)), (6, (203681 / 1096252)), (17, (485209 / 29598804))]

def x7Reduce26D3K1G3C9 : X7Evidence := .floor [(0, (2298919 / 12058772)), (3, (359375 / 3288756)), (4, (4447925 / 14799402)), (6, (203681 / 1096252)), (17, (485209 / 29598804))]

def x7Reduce26D3K1G3 : ℕ → X7Evidence
  | 0 => x7Reduce26D3K1G3C0
  | 1 => x7Reduce26D3K1G3C0
  | 2 => x7Reduce26D3K1G3C0
  | 3 => x7Reduce26D3K1G3C1
  | 4 => x7Reduce26D3K1G3C2
  | 5 => x7Reduce26D3K1G3C3
  | 6 => x7Reduce26D3K1G3C4
  | 7 => x7Reduce26D3K1G3C5
  | 8 => x7Reduce26D3K1G3C6
  | 9 => x7Reduce26D3K1G3C7
  | 10 => x7Reduce26D3K1G3C8
  | 11 => x7Reduce26D3K1G3C9
  | _ => .floor []

def x7Reduce26D3K1G1C0 : X7Evidence := .floor [(0, (6704 / 33)), (1, (6700 / 33)), (4, (1 / 9)), (6, (1 / 3)), (10, (1 / 9))]

def x7Reduce26D3K1G1C1 : X7Evidence := .floor [(0, (1664 / 33)), (1, (1660 / 33)), (4, (2 / 9)), (6, (1 / 3)), (11, (1 / 18))]

def x7Reduce26D3K1G1C2 : X7Evidence := .floor [(0, (57116 / 664257)), (3, (62500 / 1268127)), (4, (2833963 / 11413143)), (6, (1 / 3)), (12, (485209 / 11413143))]

def x7Reduce26D3K1G1C3 : X7Evidence := .floor [(0, (2298919 / 12058772)), (3, (359375 / 3288756)), (4, (4447925 / 14799402)), (6, (203681 / 1096252)), (12, (485209 / 29598804))]

def x7Reduce26D3K1G1 : ℕ → X7Evidence
  | 0 => x7Reduce26D3K1G1C0
  | 1 => x7Reduce26D3K1G1C0
  | 2 => x7Reduce26D3K1G1C0
  | 3 => x7Reduce26D3K1G1C0
  | 4 => x7Reduce26D3K1G1C1
  | 5 => x7Reduce26D3K1G1C1
  | 6 => x7Reduce26D3K1G1C1
  | 7 => x7Reduce26D3K1G1C2
  | 8 => x7Reduce26D3K1G1C2
  | 9 => x7Reduce26D3K1G1C2
  | 10 => x7Reduce26D3K1G1C3
  | 11 => x7Reduce26D3K1G1C3
  | _ => .floor []

def x7Reduce26D4K1G4C0 : X7Evidence := .floor [(0, (160389 / 786724)), (3, (15625 / 16521204)), (4, (1028669 / 4130301)), (6, (1 / 4)), (10, (15625 / 33042408))]

def x7Reduce26D4K1G4C1 : X7Evidence := .floor [(0, (3042837 / 14961892)), (3, (15625 / 9521204)), (4, (7109653 / 28563612)), (6, (1 / 4)), (11, (15625 / 28563612))]

def x7Reduce26D4K1G4C2 : X7Evidence := .floor [(0, (639279 / 3153964)), (3, (15625 / 6021204)), (4, (2994977 / 12042408)), (6, (1 / 4)), (12, (15625 / 24084816))]

def x7Reduce26D4K1G4C3 : X7Evidence := .floor [(0, (414279 / 2053964)), (3, (15625 / 3921204)), (4, (974051 / 3921204)), (6, (1 / 4)), (13, (3125 / 3921204))]

def x7Reduce26D4K1G4C4 : X7Evidence := .floor [(0, (792837 / 3961892)), (3, (15625 / 2521204)), (4, (937639 / 3781806)), (6, (1 / 4)), (14, (15625 / 15127224))]

def x7Reduce26D4K1G4C5 : X7Evidence := .floor [(0, (1099953 / 5577748)), (3, (15625 / 1521204)), (4, (2630857 / 10648428)), (6, (1 / 4)), (15, (15625 / 10648428))]

def x7Reduce26D4K1G4C6 : X7Evidence := .floor [(0, (76779 / 403964)), (3, (15625 / 771204)), (4, (755579 / 3084816)), (6, (1 / 4)), (16, (15625 / 6169632))]

def x7Reduce26D4K1G4C7 : X7Evidence := .floor [(0, (128511 / 885676)), (3, (46875 / 563612)), (4, (391459 / 1690836)), (6, (1 / 4)), (17, (15625 / 1690836))]

def x7Reduce26D4K1G4C8 : X7Evidence := .floor [(0, (8096193 / 48235088)), (3, (421875 / 4385008)), (4, (532501 / 2192504)), (6, (955627 / 4385008)), (17, (15625 / 4385008))]

def x7Reduce26D4K1G4C9 : X7Evidence := .floor [(0, (8096193 / 48235088)), (3, (421875 / 4385008)), (4, (532501 / 2192504)), (6, (955627 / 4385008)), (17, (15625 / 4385008))]

def x7Reduce26D4K1G4 : ℕ → X7Evidence
  | 0 => x7Reduce26D4K1G4C0
  | 1 => x7Reduce26D4K1G4C0
  | 2 => x7Reduce26D4K1G4C0
  | 3 => x7Reduce26D4K1G4C1
  | 4 => x7Reduce26D4K1G4C2
  | 5 => x7Reduce26D4K1G4C3
  | 6 => x7Reduce26D4K1G4C4
  | 7 => x7Reduce26D4K1G4C5
  | 8 => x7Reduce26D4K1G4C6
  | 9 => x7Reduce26D4K1G4C7
  | 10 => x7Reduce26D4K1G4C8
  | 11 => x7Reduce26D4K1G4C9
  | _ => .floor []

def x7Reduce26D5K1G5C0 : X7Evidence := .floor [(0, (223139 / 171875)), (1, (203959 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce26D5K1G5C1 : X7Evidence := .floor [(0, (223139 / 171875)), (1, (203959 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce26D5K1G5C2 : X7Evidence := .floor [(0, (223139 / 171875)), (1, (203959 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce26D5K1G5C3 : X7Evidence := .floor [(0, (223139 / 171875)), (1, (203959 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce26D5K1G5C4 : X7Evidence := .floor [(0, (223139 / 171875)), (1, (203959 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce26D5K1G5C5 : X7Evidence := .floor [(0, (223139 / 171875)), (1, (203959 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce26D5K1G5C6 : X7Evidence := .floor [(0, (223139 / 171875)), (1, (203959 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce26D5K1G5C7 : X7Evidence := .floor [(0, (223139 / 171875)), (1, (203959 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce26D5K1G5C8 : X7Evidence := .floor [(0, (223139 / 171875)), (1, (203959 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce26D5K1G5C9 : X7Evidence := .floor [(0, (223139 / 171875)), (1, (203959 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce26D5K1G5 : ℕ → X7Evidence
  | 0 => x7Reduce26D5K1G5C0
  | 1 => x7Reduce26D5K1G5C0
  | 2 => x7Reduce26D5K1G5C0
  | 3 => x7Reduce26D5K1G5C1
  | 4 => x7Reduce26D5K1G5C2
  | 5 => x7Reduce26D5K1G5C3
  | 6 => x7Reduce26D5K1G5C4
  | 7 => x7Reduce26D5K1G5C5
  | 8 => x7Reduce26D5K1G5C6
  | 9 => x7Reduce26D5K1G5C7
  | 10 => x7Reduce26D5K1G5C8
  | 11 => x7Reduce26D5K1G5C9
  | _ => .floor []

def x7Reduce26D5K1G1C0 : X7Evidence := .floor [(0, (223139 / 171875)), (1, (203959 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce26D5K1G1C1 : X7Evidence := .floor [(0, (223139 / 171875)), (1, (203959 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce26D5K1G1C2 : X7Evidence := .floor [(0, (223139 / 171875)), (1, (203959 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce26D5K1G1 : ℕ → X7Evidence
  | 0 => x7Reduce26D5K1G1C0
  | 1 => x7Reduce26D5K1G1C0
  | 2 => x7Reduce26D5K1G1C0
  | 3 => x7Reduce26D5K1G1C0
  | 4 => x7Reduce26D5K1G1C0
  | 5 => x7Reduce26D5K1G1C0
  | 6 => x7Reduce26D5K1G1C1
  | 7 => x7Reduce26D5K1G1C1
  | 8 => x7Reduce26D5K1G1C1
  | 9 => x7Reduce26D5K1G1C1
  | 10 => x7Reduce26D5K1G1C1
  | 11 => x7Reduce26D5K1G1C2
  | _ => .floor []

def x7Reduce26Cases : X7Type → ℕ → X7Evidence
  | ⟨1, 2, 0⟩ => x7Reduce26D1K2G1
  | ⟨1, 5, 0⟩ => x7Reduce26D1K5G1
  | ⟨2, 1, 0⟩ => x7Reduce26D2K1G2
  | ⟨2, 1, 1⟩ => x7Reduce26D2K1G1
  | ⟨2, 2, 0⟩ => x7Reduce26D2K2G2
  | ⟨2, 2, 1⟩ => x7Reduce26D2K2G1
  | ⟨3, 1, 0⟩ => x7Reduce26D3K1G3
  | ⟨3, 1, 1⟩ => x7Reduce26D3K1G1
  | ⟨3, 1, 2⟩ => x7Reduce26D3K1G1
  | ⟨4, 1, 0⟩ => x7Reduce26D4K1G4
  | ⟨5, 1, 0⟩ => x7Reduce26D5K1G5
  | ⟨5, 1, 1⟩ => x7Reduce26D5K1G1
  | ⟨5, 1, 2⟩ => x7Reduce26D5K1G1
  | ⟨5, 1, 3⟩ => x7Reduce26D5K1G1
  | ⟨5, 1, 4⟩ => x7Reduce26D5K1G1
  | _ => fun _ => .floor []

theorem x7Reduce26Cases_ok : ∀ ty ∈ x7NonSurvivors, ∀ q ≤ 11,
    (x7Reduce26Cases ty q).ok x7Reduce26Cell ty q = true := by
  intro ty hty q hq
  simp only [x7NonSurvivors, List.mem_cons, List.not_mem_nil, or_false] at hty
  rcases hty with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> interval_cases q <;> decide +kernel

def x7Reduce26Strip : X7Strip x7NonSurvivors := ⟨x7Reduce26Cell, x7Reduce26Cases, x7Reduce26Cases_ok⟩

end Erdos361.Certificates.Row24Signed
