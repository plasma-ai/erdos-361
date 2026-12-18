module

public import Erdos361.Certificates.Row24Signed.X7Checker
import Mathlib.Tactic.IntervalCases

/-! # Donor cuts for the lower packing reduction -/

@[expose] public section

namespace Erdos361.Certificates.Row24Signed

def x7Reduce6Cell : Cell := ⟨(2207 / 5040), (13253 / 30240), (18 / 77), (-24 / 77), (-3450571 / 11000000), (13041 / 13750), 0⟩

def x7Reduce6D1K2G1C0 : X7Evidence := .floor [(1, (6480 / 16987)), (2, 1), (4, (50777 / 118909)), (6, (62347 / 118909)), (10, (5785 / 237818))]

def x7Reduce6D1K2G1C1 : X7Evidence := .floor [(0, (40493 / 231)), (1, (13534 / 77)), (2, (5 / 6)), (6, (2 / 3)), (11, (1 / 6))]

def x7Reduce6D1K2G1C2 : X7Evidence := .floor [(0, (30209 / 231)), (1, (10102 / 77)), (2, (2 / 3)), (6, (2 / 3)), (12, (1 / 6))]

def x7Reduce6D1K2G1C3 : X7Evidence := .floor [(0, (19925 / 231)), (1, (6670 / 77)), (2, (1 / 2)), (6, (2 / 3)), (13, (1 / 6))]

def x7Reduce6D1K2G1C4 : X7Evidence := .floor [(0, (9641 / 231)), (1, (3238 / 77)), (2, (1 / 3)), (6, (2 / 3)), (14, (1 / 6))]

def x7Reduce6D1K2G1C5 : X7Evidence := .floor [(1, (824305 / 687434)), (3, (10296875 / 5905683)), (5, (1641706 / 5905683)), (14, (1394707 / 11811366)), (15, (369260 / 1968561))]

def x7Reduce6D1K2G1C6 : X7Evidence := .floor [(0, (44845 / 1098009)), (3, (24687500 / 56597373)), (4, (5821709 / 18865791)), (14, (1181611 / 113194746)), (15, (431483 / 8085339))]

def x7Reduce6D1K2G1C7 : X7Evidence := .floor [(0, (44845 / 1098009)), (3, (24687500 / 56597373)), (4, (5821709 / 18865791)), (14, (1181611 / 113194746)), (15, (431483 / 8085339))]

def x7Reduce6D1K2G1 : ℕ → X7Evidence
  | 0 => x7Reduce6D1K2G1C0
  | 1 => x7Reduce6D1K2G1C0
  | 2 => x7Reduce6D1K2G1C0
  | 3 => x7Reduce6D1K2G1C0
  | 4 => x7Reduce6D1K2G1C0
  | 5 => x7Reduce6D1K2G1C1
  | 6 => x7Reduce6D1K2G1C2
  | 7 => x7Reduce6D1K2G1C3
  | 8 => x7Reduce6D1K2G1C4
  | 9 => x7Reduce6D1K2G1C5
  | 10 => x7Reduce6D1K2G1C6
  | 11 => x7Reduce6D1K2G1C7
  | _ => .floor []

def x7Reduce6D1K5G1C0 : X7Evidence := .floor [(0, (119707 / 171875)), (1, (217119 / 343750)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce6D1K5G1C1 : X7Evidence := .floor [(0, (119707 / 171875)), (1, (217119 / 343750)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce6D1K5G1 : ℕ → X7Evidence
  | 0 => x7Reduce6D1K5G1C0
  | 1 => x7Reduce6D1K5G1C0
  | 2 => x7Reduce6D1K5G1C0
  | 3 => x7Reduce6D1K5G1C0
  | 4 => x7Reduce6D1K5G1C0
  | 5 => x7Reduce6D1K5G1C0
  | 6 => x7Reduce6D1K5G1C0
  | 7 => x7Reduce6D1K5G1C0
  | 8 => x7Reduce6D1K5G1C0
  | 9 => x7Reduce6D1K5G1C0
  | 10 => x7Reduce6D1K5G1C0
  | 11 => x7Reduce6D1K5G1C1
  | _ => .floor []

def x7Reduce6D2K1G2C0 : X7Evidence := .floor [(0, (79487 / 154)), (1, (39759 / 77)), (2, (1 / 2)), (6, (1 / 2)), (10, (1 / 4))]

def x7Reduce6D2K1G2C1 : X7Evidence := .floor [(0, (69203 / 154)), (1, (34611 / 77)), (2, (1 / 4)), (6, (1 / 2)), (11, (1 / 4))]

def x7Reduce6D2K1G2C2 : X7Evidence := .floor [(0, (8417 / 22)), (1, (4209 / 11)), (6, (1 / 2)), (12, (1 / 4))]

def x7Reduce6D2K1G2C3 : X7Evidence := .floor [(0, (5393 / 22)), (1, (2697 / 11)), (4, (1 / 10)), (6, (1 / 2)), (13, (1 / 5))]

def x7Reduce6D2K1G2C4 : X7Evidence := .floor [(0, (307 / 2)), (1, (1689 / 11)), (4, (1 / 6)), (6, (1 / 2)), (14, (1 / 6))]

def x7Reduce6D2K1G2C5 : X7Evidence := .floor [(0, (1937 / 22)), (1, (969 / 11)), (4, (3 / 14)), (6, (1 / 2)), (15, (1 / 7))]

def x7Reduce6D2K1G2C6 : X7Evidence := .floor [(0, (857 / 22)), (1, 39), (4, (1 / 4)), (6, (1 / 2)), (16, (1 / 8))]

def x7Reduce6D2K1G2C7 : X7Evidence := .floor [(1, (504805 / 904574)), (3, (921875 / 863457)), (4, (15470995 / 62168904)), (16, (1 / 16)), (17, (980293 / 15542226))]

def x7Reduce6D2K1G2C8 : X7Evidence := .floor [(1, (541 / 27500)), (3, (1 / 2)), (4, (36417793 / 94500000)), (16, (332207 / 21000000)), (17, (980293 / 23625000))]

def x7Reduce6D2K1G2C9 : X7Evidence := .floor [(1, (541 / 27500)), (3, (1 / 2)), (4, (36417793 / 94500000)), (16, (332207 / 21000000)), (17, (980293 / 23625000))]

def x7Reduce6D2K1G2 : ℕ → X7Evidence
  | 0 => x7Reduce6D2K1G2C0
  | 1 => x7Reduce6D2K1G2C0
  | 2 => x7Reduce6D2K1G2C0
  | 3 => x7Reduce6D2K1G2C1
  | 4 => x7Reduce6D2K1G2C2
  | 5 => x7Reduce6D2K1G2C3
  | 6 => x7Reduce6D2K1G2C4
  | 7 => x7Reduce6D2K1G2C5
  | 8 => x7Reduce6D2K1G2C6
  | 9 => x7Reduce6D2K1G2C7
  | 10 => x7Reduce6D2K1G2C8
  | 11 => x7Reduce6D2K1G2C9
  | _ => .floor []

def x7Reduce6D2K1G1C0 : X7Evidence := .floor [(0, (79487 / 154)), (1, (39759 / 77)), (2, (1 / 2)), (6, (1 / 2)), (10, (1 / 4))]

def x7Reduce6D2K1G1C1 : X7Evidence := .floor [(0, (8417 / 22)), (1, (4209 / 11)), (6, (1 / 2)), (11, (1 / 4))]

def x7Reduce6D2K1G1C2 : X7Evidence := .floor [(0, (307 / 2)), (1, (1689 / 11)), (4, (1 / 6)), (6, (1 / 2)), (12, (1 / 6))]

def x7Reduce6D2K1G1C3 : X7Evidence := .floor [(0, (857 / 22)), (1, 39), (4, (1 / 4)), (6, (1 / 2)), (13, (1 / 8))]

def x7Reduce6D2K1G1C4 : X7Evidence := .shell [(0, (3706699 / 137500)), (1, (7594833 / 275000)), (3, (7 / 4))] [[(1, (18041 / 55000)), (3, (1 / 4))], [(0, (12987009 / 9017206)), (3, (1181250 / 409873)), (4, (5425087 / 1639492)), (5, (506611 / 1639492)), (7, (7690849 / 819746))], [(1, (36041 / 11000)), (3, (5 / 4)), (5, 1), (6, 1)], [(1, (15120 / 25927)), (2, (1071 / 4714)), (4, (12642 / 2357)), (5, (10285 / 2357)), (7, (3000 / 2357))]]

def x7Reduce6D2K1G1C5 : X7Evidence := .floor [(1, (541 / 27500)), (3, (1 / 2)), (4, (36417793 / 94500000)), (13, (1382207 / 37800000)), (14, (980293 / 47250000))]

def x7Reduce6D2K1G1 : ℕ → X7Evidence
  | 0 => x7Reduce6D2K1G1C0
  | 1 => x7Reduce6D2K1G1C0
  | 2 => x7Reduce6D2K1G1C0
  | 3 => x7Reduce6D2K1G1C1
  | 4 => x7Reduce6D2K1G1C1
  | 5 => x7Reduce6D2K1G1C2
  | 6 => x7Reduce6D2K1G1C2
  | 7 => x7Reduce6D2K1G1C3
  | 8 => x7Reduce6D2K1G1C3
  | 9 => x7Reduce6D2K1G1C4
  | 10 => x7Reduce6D2K1G1C4
  | 11 => x7Reduce6D2K1G1C5
  | _ => .floor []

def x7Reduce6D2K2G2C0 : X7Evidence := .floor [(0, (6300 / 31163)), (4, (688 / 2833)), (6, (715 / 2833)), (10, (27 / 11332))]

def x7Reduce6D2K2G2C1 : X7Evidence := .floor [(0, (253855287 / 1276434412)), (3, (84375 / 29009873)), (4, (27997373 / 116039492)), (6, (29347373 / 116039492)), (11, (84375 / 29009873))]

def x7Reduce6D2K2G2C2 : X7Evidence := .floor [(0, (96355287 / 497359412)), (3, (84375 / 11303623)), (4, (10797373 / 45214492)), (6, (11472373 / 45214492)), (12, (84375 / 22607246))]

def x7Reduce6D2K2G2C3 : X7Evidence := .floor [(0, (131565861 / 713003236)), (3, (253125 / 16204619)), (4, (15192119 / 64818476)), (6, (16542119 / 64818476)), (13, (84375 / 16204619))]

def x7Reduce6D2K2G2C4 : X7Evidence := .floor [(0, (17605287 / 107821912)), (3, (84375 / 2450498)), (4, (2197373 / 9801992)), (6, (2534873 / 9801992)), (14, (84375 / 9801992))]

def x7Reduce6D2K2G2C5 : X7Evidence := .floor [(1, (220945 / 861146)), (3, (5546875 / 7398027)), (4, (314095 / 2466009)), (14, (1075957 / 29592108)), (15, (4774 / 1056861))]

def x7Reduce6D2K2G2C6 : X7Evidence := .floor [(1, (734865 / 3292762)), (3, (60640625 / 84863457)), (4, (4064987 / 28287819)), (14, (11359511 / 339453828)), (15, (23870 / 12123351))]

def x7Reduce6D2K2G2C7 : X7Evidence := .floor [(1, (734865 / 3292762)), (3, (60640625 / 84863457)), (4, (4064987 / 28287819)), (14, (11359511 / 339453828)), (15, (23870 / 12123351))]

def x7Reduce6D2K2G2 : ℕ → X7Evidence
  | 0 => x7Reduce6D2K2G2C0
  | 1 => x7Reduce6D2K2G2C0
  | 2 => x7Reduce6D2K2G2C0
  | 3 => x7Reduce6D2K2G2C0
  | 4 => x7Reduce6D2K2G2C0
  | 5 => x7Reduce6D2K2G2C1
  | 6 => x7Reduce6D2K2G2C2
  | 7 => x7Reduce6D2K2G2C3
  | 8 => x7Reduce6D2K2G2C4
  | 9 => x7Reduce6D2K2G2C5
  | 10 => x7Reduce6D2K2G2C6
  | 11 => x7Reduce6D2K2G2C7
  | _ => .floor []

def x7Reduce6D2K2G1C0 : X7Evidence := .floor [(0, (6300 / 31163)), (4, (688 / 2833)), (6, (715 / 2833)), (10, (27 / 11332))]

def x7Reduce6D2K2G1C1 : X7Evidence := .floor [(0, (96355287 / 497359412)), (3, (84375 / 11303623)), (4, (10797373 / 45214492)), (6, (11472373 / 45214492)), (11, (84375 / 22607246))]

def x7Reduce6D2K2G1C2 : X7Evidence := .floor [(0, (17605287 / 107821912)), (3, (84375 / 2450498)), (4, (2197373 / 9801992)), (6, (2534873 / 9801992)), (12, (84375 / 9801992))]

def x7Reduce6D2K2G1C3 : X7Evidence := .shell [(0, (3706699 / 137500)), (1, (7594833 / 275000)), (3, (7 / 4))] [[(1, (18041 / 55000)), (3, (1 / 4))], [(0, (12987009 / 9017206)), (3, (1181250 / 409873)), (4, (7064579 / 1639492)), (5, (5425087 / 1639492)), (7, (7690849 / 819746))], [(1, (52920 / 40073)), (2, (7497 / 14572)), (5, (3214 / 3643)), (6, (11358 / 3643)), (7, (24432 / 3643))], [(1, (15120 / 25927)), (2, (1071 / 4714)), (4, (5571 / 2357)), (5, (12642 / 2357)), (7, (3000 / 2357))]]

def x7Reduce6D2K2G1C4 : X7Evidence := .floor [(1, (734865 / 3292762)), (3, (60640625 / 84863457)), (4, (4064987 / 28287819)), (12, (1299299 / 37717092)), (13, (11935 / 12123351))]

def x7Reduce6D2K2G1 : ℕ → X7Evidence
  | 0 => x7Reduce6D2K2G1C0
  | 1 => x7Reduce6D2K2G1C0
  | 2 => x7Reduce6D2K2G1C0
  | 3 => x7Reduce6D2K2G1C0
  | 4 => x7Reduce6D2K2G1C0
  | 5 => x7Reduce6D2K2G1C1
  | 6 => x7Reduce6D2K2G1C1
  | 7 => x7Reduce6D2K2G1C2
  | 8 => x7Reduce6D2K2G1C2
  | 9 => x7Reduce6D2K2G1C3
  | 10 => x7Reduce6D2K2G1C3
  | 11 => x7Reduce6D2K2G1C4
  | _ => .floor []

def x7Reduce6D3K1G3C0 : X7Evidence := .floor [(0, (11692 / 33)), (1, (3896 / 11)), (6, (1 / 3)), (10, (1 / 6))]

def x7Reduce6D3K1G3C1 : X7Evidence := .floor [(0, (6652 / 33)), (1, (2216 / 11)), (4, (1 / 9)), (6, (1 / 3)), (11, (1 / 9))]

def x7Reduce6D3K1G3C2 : X7Evidence := .floor [(0, (4132 / 33)), (1, (1376 / 11)), (4, (1 / 6)), (6, (1 / 3)), (12, (1 / 12))]

def x7Reduce6D3K1G3C3 : X7Evidence := .floor [(0, (2620 / 33)), (1, (872 / 11)), (4, (1 / 5)), (6, (1 / 3)), (13, (1 / 15))]

def x7Reduce6D3K1G3C4 : X7Evidence := .floor [(0, (1612 / 33)), (1, (536 / 11)), (4, (2 / 9)), (6, (1 / 3)), (14, (1 / 18))]

def x7Reduce6D3K1G3C5 : X7Evidence := .floor [(0, (892 / 33)), (1, (296 / 11)), (4, (5 / 21)), (6, (1 / 3)), (15, (1 / 21))]

def x7Reduce6D3K1G3C6 : X7Evidence := .floor [(0, (32 / 3)), (1, (116 / 11)), (4, (1 / 4)), (6, (1 / 3)), (16, (1 / 24))]

def x7Reduce6D3K1G3C7 : X7Evidence := .floor [(1, (287455 / 904574)), (3, (234375 / 287819)), (4, (6751217 / 31084452)), (16, (1 / 24)), (17, (127487 / 7771113))]

def x7Reduce6D3K1G3C8 : X7Evidence := .floor [(1, (1222 / 6875)), (3, (2 / 3)), (4, (11939987 / 47250000)), (16, (310013 / 10500000)), (17, (127487 / 11812500))]

def x7Reduce6D3K1G3C9 : X7Evidence := .floor [(1, (1222 / 6875)), (3, (2 / 3)), (4, (11939987 / 47250000)), (16, (310013 / 10500000)), (17, (127487 / 11812500))]

def x7Reduce6D3K1G3 : ℕ → X7Evidence
  | 0 => x7Reduce6D3K1G3C0
  | 1 => x7Reduce6D3K1G3C0
  | 2 => x7Reduce6D3K1G3C0
  | 3 => x7Reduce6D3K1G3C1
  | 4 => x7Reduce6D3K1G3C2
  | 5 => x7Reduce6D3K1G3C3
  | 6 => x7Reduce6D3K1G3C4
  | 7 => x7Reduce6D3K1G3C5
  | 8 => x7Reduce6D3K1G3C6
  | 9 => x7Reduce6D3K1G3C7
  | 10 => x7Reduce6D3K1G3C8
  | 11 => x7Reduce6D3K1G3C9
  | _ => .floor []

def x7Reduce6D3K1G1C0 : X7Evidence := .floor [(0, (6652 / 33)), (1, (2216 / 11)), (4, (1 / 9)), (6, (1 / 3)), (10, (1 / 9))]

def x7Reduce6D3K1G1C1 : X7Evidence := .floor [(0, (1612 / 33)), (1, (536 / 11)), (4, (2 / 9)), (6, (1 / 3)), (11, (1 / 18))]

def x7Reduce6D3K1G1C2 : X7Evidence := .floor [(0, (117796 / 2816187)), (3, (50000 / 597373)), (4, (3881611 / 16129071)), (6, (1 / 3)), (12, (747373 / 16129071))]

def x7Reduce6D3K1G1C3 : X7Evidence := .floor [(0, (4741289 / 45527427)), (3, (287500 / 1379619)), (4, (10921825 / 37249713)), (6, (632246 / 4138857)), (12, (747373 / 37249713))]

def x7Reduce6D3K1G1 : ℕ → X7Evidence
  | 0 => x7Reduce6D3K1G1C0
  | 1 => x7Reduce6D3K1G1C0
  | 2 => x7Reduce6D3K1G1C0
  | 3 => x7Reduce6D3K1G1C0
  | 4 => x7Reduce6D3K1G1C1
  | 5 => x7Reduce6D3K1G1C1
  | 6 => x7Reduce6D3K1G1C1
  | 7 => x7Reduce6D3K1G1C2
  | 8 => x7Reduce6D3K1G1C2
  | 9 => x7Reduce6D3K1G1C2
  | 10 => x7Reduce6D3K1G1C3
  | 11 => x7Reduce6D3K1G1C3
  | _ => .floor []

def x7Reduce6D4K1G4C0 : X7Evidence := .floor [(0, (320859 / 1593484)), (3, (9375 / 2788597)), (4, (2751097 / 11154388)), (6, (1 / 4)), (10, (9375 / 5577194))]

def x7Reduce6D4K1G4C1 : X7Evidence := .floor [(0, (6088347 / 30584972)), (3, (28125 / 4865791)), (4, (4790791 / 19463164)), (6, (1 / 4)), (11, (9375 / 4865791))]

def x7Reduce6D4K1G4C2 : X7Evidence := .floor [(0, (426483 / 2176108)), (3, (3125 / 346199)), (4, (339949 / 1384796)), (6, (1 / 4)), (12, (3125 / 1384796))]

def x7Reduce6D4K1G4C3 : X7Evidence := .floor [(0, (36063 / 188188)), (3, (9375 / 688597)), (4, (673597 / 2754388)), (6, (1 / 4)), (13, (1875 / 688597))]

def x7Reduce6D4K1G4C4 : X7Evidence := .floor [(0, (1588347 / 8584972)), (3, (28125 / 1365791)), (4, (1328291 / 5463164)), (6, (1 / 4)), (14, (9375 / 2731582))]

def x7Reduce6D4K1G4C5 : X7Evidence := .floor [(0, (735381 / 4232756)), (3, (3125 / 96199)), (4, (648393 / 2693572)), (6, (1 / 4)), (15, (3125 / 673393))]

def x7Reduce6D4K1G4C6 : X7Evidence := .floor [(0, (154449 / 1028324)), (3, (9375 / 163597)), (4, (77111 / 327194)), (6, (1 / 4)), (16, (9375 / 1308776))]

def x7Reduce6D4K1G4C7 : X7Evidence := .floor [(1, (6927417 / 61027648)), (3, (1434375 / 2773984)), (4, (2295859 / 11095936)), (6, (215371 / 2773984)), (16, (478125 / 22191872))]

def x7Reduce6D4K1G4C8 : X7Evidence := .floor [(1, (6927417 / 61027648)), (3, (1434375 / 2773984)), (4, (2295859 / 11095936)), (6, (215371 / 2773984)), (16, (478125 / 22191872))]

def x7Reduce6D4K1G4C9 : X7Evidence := .floor [(1, (6927417 / 61027648)), (3, (1434375 / 2773984)), (4, (2295859 / 11095936)), (6, (215371 / 2773984)), (16, (478125 / 22191872))]

def x7Reduce6D4K1G4 : ℕ → X7Evidence
  | 0 => x7Reduce6D4K1G4C0
  | 1 => x7Reduce6D4K1G4C0
  | 2 => x7Reduce6D4K1G4C0
  | 3 => x7Reduce6D4K1G4C1
  | 4 => x7Reduce6D4K1G4C2
  | 5 => x7Reduce6D4K1G4C3
  | 6 => x7Reduce6D4K1G4C4
  | 7 => x7Reduce6D4K1G4C5
  | 8 => x7Reduce6D4K1G4C6
  | 9 => x7Reduce6D4K1G4C7
  | 10 => x7Reduce6D4K1G4C8
  | 11 => x7Reduce6D4K1G4C9
  | _ => .floor []

def x7Reduce6D5K1G5C0 : X7Evidence := .floor [(0, (119707 / 171875)), (1, (217119 / 343750)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce6D5K1G5C1 : X7Evidence := .floor [(0, (119707 / 171875)), (1, (217119 / 343750)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce6D5K1G5C2 : X7Evidence := .floor [(0, (119707 / 171875)), (1, (217119 / 343750)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce6D5K1G5C3 : X7Evidence := .floor [(0, (119707 / 171875)), (1, (217119 / 343750)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce6D5K1G5C4 : X7Evidence := .floor [(0, (119707 / 171875)), (1, (217119 / 343750)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce6D5K1G5C5 : X7Evidence := .floor [(0, (119707 / 171875)), (1, (217119 / 343750)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce6D5K1G5C6 : X7Evidence := .floor [(0, (119707 / 171875)), (1, (217119 / 343750)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce6D5K1G5C7 : X7Evidence := .floor [(0, (119707 / 171875)), (1, (217119 / 343750)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce6D5K1G5C8 : X7Evidence := .floor [(0, (119707 / 171875)), (1, (217119 / 343750)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce6D5K1G5C9 : X7Evidence := .floor [(0, (119707 / 171875)), (1, (217119 / 343750)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce6D5K1G5 : ℕ → X7Evidence
  | 0 => x7Reduce6D5K1G5C0
  | 1 => x7Reduce6D5K1G5C0
  | 2 => x7Reduce6D5K1G5C0
  | 3 => x7Reduce6D5K1G5C1
  | 4 => x7Reduce6D5K1G5C2
  | 5 => x7Reduce6D5K1G5C3
  | 6 => x7Reduce6D5K1G5C4
  | 7 => x7Reduce6D5K1G5C5
  | 8 => x7Reduce6D5K1G5C6
  | 9 => x7Reduce6D5K1G5C7
  | 10 => x7Reduce6D5K1G5C8
  | 11 => x7Reduce6D5K1G5C9
  | _ => .floor []

def x7Reduce6D5K1G1C0 : X7Evidence := .floor [(0, (119707 / 171875)), (1, (217119 / 343750)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce6D5K1G1C1 : X7Evidence := .floor [(0, (119707 / 171875)), (1, (217119 / 343750)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce6D5K1G1C2 : X7Evidence := .floor [(0, (119707 / 171875)), (1, (217119 / 343750)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce6D5K1G1 : ℕ → X7Evidence
  | 0 => x7Reduce6D5K1G1C0
  | 1 => x7Reduce6D5K1G1C0
  | 2 => x7Reduce6D5K1G1C0
  | 3 => x7Reduce6D5K1G1C0
  | 4 => x7Reduce6D5K1G1C0
  | 5 => x7Reduce6D5K1G1C0
  | 6 => x7Reduce6D5K1G1C1
  | 7 => x7Reduce6D5K1G1C1
  | 8 => x7Reduce6D5K1G1C1
  | 9 => x7Reduce6D5K1G1C1
  | 10 => x7Reduce6D5K1G1C1
  | 11 => x7Reduce6D5K1G1C2
  | _ => .floor []

def x7Reduce6Cases : X7Type → ℕ → X7Evidence
  | ⟨1, 2, 0⟩ => x7Reduce6D1K2G1
  | ⟨1, 5, 0⟩ => x7Reduce6D1K5G1
  | ⟨2, 1, 0⟩ => x7Reduce6D2K1G2
  | ⟨2, 1, 1⟩ => x7Reduce6D2K1G1
  | ⟨2, 2, 0⟩ => x7Reduce6D2K2G2
  | ⟨2, 2, 1⟩ => x7Reduce6D2K2G1
  | ⟨3, 1, 0⟩ => x7Reduce6D3K1G3
  | ⟨3, 1, 1⟩ => x7Reduce6D3K1G1
  | ⟨3, 1, 2⟩ => x7Reduce6D3K1G1
  | ⟨4, 1, 0⟩ => x7Reduce6D4K1G4
  | ⟨5, 1, 0⟩ => x7Reduce6D5K1G5
  | ⟨5, 1, 1⟩ => x7Reduce6D5K1G1
  | ⟨5, 1, 2⟩ => x7Reduce6D5K1G1
  | ⟨5, 1, 3⟩ => x7Reduce6D5K1G1
  | ⟨5, 1, 4⟩ => x7Reduce6D5K1G1
  | _ => fun _ => .floor []

theorem x7Reduce6Cases_ok : ∀ ty ∈ x7NonSurvivors, ∀ q ≤ 11,
    (x7Reduce6Cases ty q).ok x7Reduce6Cell ty q = true := by
  intro ty hty q hq
  simp only [x7NonSurvivors, List.mem_cons, List.not_mem_nil, or_false] at hty
  rcases hty with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> interval_cases q <;> decide +kernel

def x7Reduce6Strip : X7Strip x7NonSurvivors := ⟨x7Reduce6Cell, x7Reduce6Cases, x7Reduce6Cases_ok⟩

end Erdos361.Certificates.Row24Signed
