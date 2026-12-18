module

public import Erdos361.Certificates.Row24Signed.X7Checker
import Mathlib.Tactic.IntervalCases

/-! # Donor cuts for the lower packing reduction -/

@[expose] public section

namespace Erdos361.Certificates.Row24Signed

def x7Reduce2Cell : Cell := ⟨(6599 / 15120), (629 / 1440), (18 / 77), (-24 / 77), (-1725291 / 5500000), (13041 / 13750), 0⟩

def x7Reduce2D1K2G1C0 : X7Evidence := .floor [(1, (2160 / 5677)), (2, 1), (4, (2441 / 5677)), (6, (2971 / 5677)), (10, (265 / 11354))]

def x7Reduce2D1K2G1C1 : X7Evidence := .floor [(0, (1949 / 11)), (1, (41038 / 231)), (2, (5 / 6)), (6, (2 / 3)), (11, (1 / 6))]

def x7Reduce2D1K2G1C2 : X7Evidence := .floor [(0, (1457 / 11)), (1, (30694 / 231)), (2, (2 / 3)), (6, (2 / 3)), (12, (1 / 6))]

def x7Reduce2D1K2G1C3 : X7Evidence := .floor [(0, (965 / 11)), (1, (1850 / 21)), (2, (1 / 2)), (6, (2 / 3)), (13, (1 / 6))]

def x7Reduce2D1K2G1C4 : X7Evidence := .floor [(0, 43), (1, (10006 / 231)), (2, (1 / 3)), (6, (2 / 3)), (14, (1 / 6))]

def x7Reduce2D1K2G1C5 : X7Evidence := .floor [(1, (824210 / 976063)), (3, (1093750 / 798597)), (5, (96254 / 798597)), (14, (157163 / 1597194)), (15, (11405 / 88733))]

def x7Reduce2D1K2G1C6 : X7Evidence := .floor [(0, (201805 / 4948636)), (3, (18546875 / 42513282)), (4, (4375781 / 14171094)), (14, (421487 / 42513282)), (15, (326897 / 6073326))]

def x7Reduce2D1K2G1C7 : X7Evidence := .floor [(0, (201805 / 4948636)), (3, (18546875 / 42513282)), (4, (4375781 / 14171094)), (14, (421487 / 42513282)), (15, (326897 / 6073326))]

def x7Reduce2D1K2G1 : ℕ → X7Evidence
  | 0 => x7Reduce2D1K2G1C0
  | 1 => x7Reduce2D1K2G1C0
  | 2 => x7Reduce2D1K2G1C0
  | 3 => x7Reduce2D1K2G1C0
  | 4 => x7Reduce2D1K2G1C0
  | 5 => x7Reduce2D1K2G1C1
  | 6 => x7Reduce2D1K2G1C2
  | 7 => x7Reduce2D1K2G1C3
  | 8 => x7Reduce2D1K2G1C4
  | 9 => x7Reduce2D1K2G1C5
  | 10 => x7Reduce2D1K2G1C6
  | 11 => x7Reduce2D1K2G1C7
  | _ => .floor []

def x7Reduce2D1K5G1C0 : X7Evidence := .floor [(0, (150423 / 343750)), (1, (5824 / 15625)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce2D1K5G1C1 : X7Evidence := .floor [(0, (150423 / 343750)), (1, (5824 / 15625)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce2D1K5G1 : ℕ → X7Evidence
  | 0 => x7Reduce2D1K5G1C0
  | 1 => x7Reduce2D1K5G1C0
  | 2 => x7Reduce2D1K5G1C0
  | 3 => x7Reduce2D1K5G1C0
  | 4 => x7Reduce2D1K5G1C0
  | 5 => x7Reduce2D1K5G1C0
  | 6 => x7Reduce2D1K5G1C0
  | 7 => x7Reduce2D1K5G1C0
  | 8 => x7Reduce2D1K5G1C0
  | 9 => x7Reduce2D1K5G1C0
  | 10 => x7Reduce2D1K5G1C0
  | 11 => x7Reduce2D1K5G1C1
  | _ => .floor []

def x7Reduce2D2K1G2C0 : X7Evidence := .floor [(0, (11373 / 22)), (1, (39821 / 77)), (2, (1 / 2)), (6, (1 / 2)), (10, (1 / 4))]

def x7Reduce2D2K1G2C1 : X7Evidence := .floor [(0, (9897 / 22)), (1, (34649 / 77)), (2, (1 / 4)), (6, (1 / 2)), (11, (1 / 4))]

def x7Reduce2D2K1G2C2 : X7Evidence := .floor [(0, (8421 / 22)), (1, (4211 / 11)), (6, (1 / 2)), (12, (1 / 4))]

def x7Reduce2D2K1G2C3 : X7Evidence := .floor [(0, (5397 / 22)), (1, (2699 / 11)), (4, (1 / 10)), (6, (1 / 2)), (13, (1 / 5))]

def x7Reduce2D2K1G2C4 : X7Evidence := .floor [(0, (3381 / 22)), (1, (1691 / 11)), (4, (1 / 6)), (6, (1 / 2)), (14, (1 / 6))]

def x7Reduce2D2K1G2C5 : X7Evidence := .floor [(0, (1941 / 22)), (1, (971 / 11)), (4, (3 / 14)), (6, (1 / 2)), (15, (1 / 7))]

def x7Reduce2D2K1G2C6 : X7Evidence := .floor [(0, (861 / 22)), (1, (431 / 11)), (4, (1 / 4)), (6, (1 / 2)), (16, (1 / 8))]

def x7Reduce2D2K1G2C7 : X7Evidence := .floor [(1, (504760 / 1041293)), (3, (93750 / 94663)), (4, (1813205 / 6815736)), (16, (1 / 16)), (17, (92837 / 1703934))]

def x7Reduce2D2K1G2C8 : X7Evidence := .floor [(1, (541 / 27500)), (3, (1 / 2)), (4, (3467837 / 9000000)), (16, (32163 / 2000000)), (17, (92837 / 2250000))]

def x7Reduce2D2K1G2C9 : X7Evidence := .floor [(1, (541 / 27500)), (3, (1 / 2)), (4, (3467837 / 9000000)), (16, (32163 / 2000000)), (17, (92837 / 2250000))]

def x7Reduce2D2K1G2 : ℕ → X7Evidence
  | 0 => x7Reduce2D2K1G2C0
  | 1 => x7Reduce2D2K1G2C0
  | 2 => x7Reduce2D2K1G2C0
  | 3 => x7Reduce2D2K1G2C1
  | 4 => x7Reduce2D2K1G2C2
  | 5 => x7Reduce2D2K1G2C3
  | 6 => x7Reduce2D2K1G2C4
  | 7 => x7Reduce2D2K1G2C5
  | 8 => x7Reduce2D2K1G2C6
  | 9 => x7Reduce2D2K1G2C7
  | 10 => x7Reduce2D2K1G2C8
  | 11 => x7Reduce2D2K1G2C9
  | _ => .floor []

def x7Reduce2D2K1G1C0 : X7Evidence := .floor [(0, (11373 / 22)), (1, (39821 / 77)), (2, (1 / 2)), (6, (1 / 2)), (10, (1 / 4))]

def x7Reduce2D2K1G1C1 : X7Evidence := .floor [(0, (8421 / 22)), (1, (4211 / 11)), (6, (1 / 2)), (11, (1 / 4))]

def x7Reduce2D2K1G1C2 : X7Evidence := .floor [(0, (3381 / 22)), (1, (1691 / 11)), (4, (1 / 6)), (6, (1 / 2)), (12, (1 / 6))]

def x7Reduce2D2K1G1C3 : X7Evidence := .floor [(0, (861 / 22)), (1, (431 / 11)), (4, (1 / 4)), (6, (1 / 2)), (13, (1 / 8))]

def x7Reduce2D2K1G1C4 : X7Evidence := .shell [(0, (8140461 / 275000)), (1, (94567 / 3125)), (3, (7 / 4))] [[(1, (18041 / 55000)), (3, (1 / 4))], [(0, (1771497 / 1365628)), (3, (196875 / 62074)), (4, (98207 / 31037)), (5, (5096 / 31037)), (7, (300178 / 31037))], [(1, (36041 / 11000)), (3, (5 / 4)), (5, 1), (6, 1)], [(1, (720 / 1111)), (2, (63 / 202)), (4, (546 / 101)), (5, (445 / 101)), (7, (120 / 101))]]

def x7Reduce2D2K1G1C5 : X7Evidence := .floor [(1, (541 / 27500)), (3, (1 / 2)), (4, (3467837 / 9000000)), (13, (132163 / 3600000)), (14, (92837 / 4500000))]

def x7Reduce2D2K1G1 : ℕ → X7Evidence
  | 0 => x7Reduce2D2K1G1C0
  | 1 => x7Reduce2D2K1G1C0
  | 2 => x7Reduce2D2K1G1C0
  | 3 => x7Reduce2D2K1G1C1
  | 4 => x7Reduce2D2K1G1C1
  | 5 => x7Reduce2D2K1G1C2
  | 6 => x7Reduce2D2K1G1C2
  | 7 => x7Reduce2D2K1G1C3
  | 8 => x7Reduce2D2K1G1C3
  | 9 => x7Reduce2D2K1G1C4
  | 10 => x7Reduce2D2K1G1C4
  | 11 => x7Reduce2D2K1G1C5
  | _ => .floor []

def x7Reduce2D2K2G2C0 : X7Evidence := .floor [(0, (18900 / 93731)), (4, (2056 / 8521)), (6, (2155 / 8521)), (10, (99 / 34084))]

def x7Reduce2D2K2G2C1 : X7Evidence := .floor [(0, (380783781 / 1926443816)), (3, (309375 / 87565628)), (4, (10481641 / 43782814)), (6, (11100391 / 43782814)), (11, (309375 / 87565628))]

def x7Reduce2D2K2G2C2 : X7Evidence := .floor [(0, (144533781 / 754806316)), (3, (309375 / 34309378)), (4, (4056641 / 17154689)), (6, (4366016 / 17154689)), (12, (309375 / 68618756))]

def x7Reduce2D2K2G2C3 : X7Evidence := .floor [(0, (197351343 / 1092781448)), (3, (928125 / 49671884)), (4, (5744923 / 24835942)), (6, (6363673 / 24835942)), (13, (309375 / 49671884))]

def x7Reduce2D2K2G2C4 : X7Evidence := .floor [(0, (26408781 / 168987566)), (3, (309375 / 7681253)), (4, (1688282 / 7681253)), (6, (1997657 / 7681253)), (14, (309375 / 30725012))]

def x7Reduce2D2K2G2C5 : X7Evidence := .floor [(1, (92439 / 453211)), (3, (28125 / 41201)), (4, (12163 / 82402)), (6, (913 / 82402)), (14, (5625 / 164804))]

def x7Reduce2D2K2G2C6 : X7Evidence := .floor [(1, (92439 / 453211)), (3, (28125 / 41201)), (4, (12163 / 82402)), (6, (913 / 82402)), (14, (5625 / 164804))]

def x7Reduce2D2K2G2C7 : X7Evidence := .floor [(1, (92439 / 453211)), (3, (28125 / 41201)), (4, (12163 / 82402)), (6, (913 / 82402)), (14, (5625 / 164804))]

def x7Reduce2D2K2G2 : ℕ → X7Evidence
  | 0 => x7Reduce2D2K2G2C0
  | 1 => x7Reduce2D2K2G2C0
  | 2 => x7Reduce2D2K2G2C0
  | 3 => x7Reduce2D2K2G2C0
  | 4 => x7Reduce2D2K2G2C0
  | 5 => x7Reduce2D2K2G2C1
  | 6 => x7Reduce2D2K2G2C2
  | 7 => x7Reduce2D2K2G2C3
  | 8 => x7Reduce2D2K2G2C4
  | 9 => x7Reduce2D2K2G2C5
  | 10 => x7Reduce2D2K2G2C6
  | 11 => x7Reduce2D2K2G2C7
  | _ => .floor []

def x7Reduce2D2K2G1C0 : X7Evidence := .floor [(0, (18900 / 93731)), (4, (2056 / 8521)), (6, (2155 / 8521)), (10, (99 / 34084))]

def x7Reduce2D2K2G1C1 : X7Evidence := .floor [(0, (144533781 / 754806316)), (3, (309375 / 34309378)), (4, (4056641 / 17154689)), (6, (4366016 / 17154689)), (11, (309375 / 68618756))]

def x7Reduce2D2K2G1C2 : X7Evidence := .floor [(0, (26408781 / 168987566)), (3, (309375 / 7681253)), (4, (1688282 / 7681253)), (6, (1997657 / 7681253)), (12, (309375 / 30725012))]

def x7Reduce2D2K2G1C3 : X7Evidence := .floor [(1, (92439 / 453211)), (3, (28125 / 41201)), (4, (12163 / 82402)), (6, (913 / 82402)), (12, (5625 / 164804))]

def x7Reduce2D2K2G1C4 : X7Evidence := .floor [(1, (92439 / 453211)), (3, (28125 / 41201)), (4, (12163 / 82402)), (6, (913 / 82402)), (12, (5625 / 164804))]

def x7Reduce2D2K2G1 : ℕ → X7Evidence
  | 0 => x7Reduce2D2K2G1C0
  | 1 => x7Reduce2D2K2G1C0
  | 2 => x7Reduce2D2K2G1C0
  | 3 => x7Reduce2D2K2G1C0
  | 4 => x7Reduce2D2K2G1C0
  | 5 => x7Reduce2D2K2G1C1
  | 6 => x7Reduce2D2K2G1C1
  | 7 => x7Reduce2D2K2G1C2
  | 8 => x7Reduce2D2K2G1C2
  | 9 => x7Reduce2D2K2G1C3
  | 10 => x7Reduce2D2K2G1C3
  | 11 => x7Reduce2D2K2G1C4
  | _ => .floor []

def x7Reduce2D3K1G3C0 : X7Evidence := .floor [(0, (3892 / 11)), (1, (11672 / 33)), (6, (1 / 3)), (10, (1 / 6))]

def x7Reduce2D3K1G3C1 : X7Evidence := .floor [(0, (2212 / 11)), (1, (6632 / 33)), (4, (1 / 9)), (6, (1 / 3)), (11, (1 / 9))]

def x7Reduce2D3K1G3C2 : X7Evidence := .floor [(0, (1372 / 11)), (1, (4112 / 33)), (4, (1 / 6)), (6, (1 / 3)), (12, (1 / 12))]

def x7Reduce2D3K1G3C3 : X7Evidence := .floor [(0, (868 / 11)), (1, (2600 / 33)), (4, (1 / 5)), (6, (1 / 3)), (13, (1 / 15))]

def x7Reduce2D3K1G3C4 : X7Evidence := .floor [(0, (532 / 11)), (1, (1592 / 33)), (4, (2 / 9)), (6, (1 / 3)), (14, (1 / 18))]

def x7Reduce2D3K1G3C5 : X7Evidence := .floor [(0, (292 / 11)), (1, (872 / 33)), (4, (5 / 21)), (6, (1 / 3)), (15, (1 / 21))]

def x7Reduce2D3K1G3C6 : X7Evidence := .floor [(0, (112 / 11)), (1, (332 / 33)), (4, (1 / 4)), (6, (1 / 3)), (16, (1 / 24))]

def x7Reduce2D3K1G3C7 : X7Evidence := .floor [(1, (287410 / 1041293)), (3, (218750 / 283989)), (4, (773503 / 3407868)), (16, (1 / 24)), (17, (9808 / 851967))]

def x7Reduce2D3K1G3C8 : X7Evidence := .floor [(1, (1222 / 6875)), (3, (2 / 3)), (4, (141851 / 562500)), (16, (11947 / 375000)), (17, (1226 / 140625))]

def x7Reduce2D3K1G3C9 : X7Evidence := .floor [(1, (1222 / 6875)), (3, (2 / 3)), (4, (141851 / 562500)), (16, (11947 / 375000)), (17, (1226 / 140625))]

def x7Reduce2D3K1G3 : ℕ → X7Evidence
  | 0 => x7Reduce2D3K1G3C0
  | 1 => x7Reduce2D3K1G3C0
  | 2 => x7Reduce2D3K1G3C0
  | 3 => x7Reduce2D3K1G3C1
  | 4 => x7Reduce2D3K1G3C2
  | 5 => x7Reduce2D3K1G3C3
  | 6 => x7Reduce2D3K1G3C4
  | 7 => x7Reduce2D3K1G3C5
  | 8 => x7Reduce2D3K1G3C6
  | 9 => x7Reduce2D3K1G3C7
  | 10 => x7Reduce2D3K1G3C8
  | 11 => x7Reduce2D3K1G3C9
  | _ => .floor []

def x7Reduce2D3K1G1C0 : X7Evidence := .floor [(0, (2212 / 11)), (1, (6632 / 33)), (4, (1 / 9)), (6, (1 / 3)), (10, (1 / 9))]

def x7Reduce2D3K1G1C1 : X7Evidence := .floor [(0, (532 / 11)), (1, (1592 / 33)), (4, (2 / 9)), (6, (1 / 3)), (11, (1 / 18))]

def x7Reduce2D3K1G1C2 : X7Evidence := .floor [(0, (1339 / 36663)), (3, (6250 / 69993)), (4, (150817 / 629937)), (6, (1 / 3)), (12, (29581 / 629937))]

def x7Reduce2D3K1G1C3 : X7Evidence := .floor [(0, (215579 / 2323442)), (3, (71875 / 316833)), (4, (832175 / 2851497)), (6, (15483 / 105611)), (12, (59162 / 2851497))]

def x7Reduce2D3K1G1 : ℕ → X7Evidence
  | 0 => x7Reduce2D3K1G1C0
  | 1 => x7Reduce2D3K1G1C0
  | 2 => x7Reduce2D3K1G1C0
  | 3 => x7Reduce2D3K1G1C0
  | 4 => x7Reduce2D3K1G1C1
  | 5 => x7Reduce2D3K1G1C1
  | 6 => x7Reduce2D3K1G1C1
  | 7 => x7Reduce2D3K1G1C2
  | 8 => x7Reduce2D3K1G1C2
  | 9 => x7Reduce2D3K1G1C2
  | 10 => x7Reduce2D3K1G1C3
  | 11 => x7Reduce2D3K1G1C3
  | _ => .floor []

def x7Reduce2D4K1G4C0 : X7Evidence := .floor [(0, (1764729 / 8794544)), (3, (34375 / 8394792)), (4, (2064323 / 8394792)), (6, (1 / 4)), (10, (34375 / 16789584))]

def x7Reduce2D4K1G4C1 : X7Evidence := .floor [(0, (3044187 / 15383632)), (3, (34375 / 4894792)), (4, (450293 / 1835547)), (6, (1 / 4)), (11, (34375 / 14684376))]

def x7Reduce2D4K1G4C2 : X7Evidence := .floor [(0, (639729 / 3294544)), (3, (34375 / 3144792)), (4, (1538021 / 6289584)), (6, (1 / 4)), (12, (34375 / 12579168))]

def x7Reduce2D4K1G4C3 : X7Evidence := .floor [(0, (414729 / 2194544)), (3, (34375 / 2094792)), (4, (127487 / 523698)), (6, (1 / 4)), (13, (6875 / 2094792))]

def x7Reduce2D4K1G4C4 : X7Evidence := .floor [(0, (794187 / 4383632)), (3, (34375 / 1394792)), (4, (1011719 / 4184376)), (6, (1 / 4)), (14, (34375 / 8368752))]

def x7Reduce2D4K1G4C5 : X7Evidence := .floor [(0, (47961 / 285296)), (3, (34375 / 894792)), (4, (187142 / 782943)), (6, (1 / 4)), (15, (34375 / 6263544))]

def x7Reduce2D4K1G4C6 : X7Evidence := .floor [(0, (77229 / 544544)), (3, (34375 / 519792)), (4, (485417 / 2079168)), (6, (1 / 4)), (16, (34375 / 4158336))]

def x7Reduce2D4K1G4C7 : X7Evidence := .floor [(1, (164817 / 1985258)), (3, (84375 / 180478)), (4, (152353 / 721912)), (6, (33989 / 360956)), (16, (28125 / 1443824))]

def x7Reduce2D4K1G4C8 : X7Evidence := .floor [(1, (164817 / 1985258)), (3, (84375 / 180478)), (4, (152353 / 721912)), (6, (33989 / 360956)), (16, (28125 / 1443824))]

def x7Reduce2D4K1G4C9 : X7Evidence := .floor [(1, (164817 / 1985258)), (3, (84375 / 180478)), (4, (152353 / 721912)), (6, (33989 / 360956)), (16, (28125 / 1443824))]

def x7Reduce2D4K1G4 : ℕ → X7Evidence
  | 0 => x7Reduce2D4K1G4C0
  | 1 => x7Reduce2D4K1G4C0
  | 2 => x7Reduce2D4K1G4C0
  | 3 => x7Reduce2D4K1G4C1
  | 4 => x7Reduce2D4K1G4C2
  | 5 => x7Reduce2D4K1G4C3
  | 6 => x7Reduce2D4K1G4C4
  | 7 => x7Reduce2D4K1G4C5
  | 8 => x7Reduce2D4K1G4C6
  | 9 => x7Reduce2D4K1G4C7
  | 10 => x7Reduce2D4K1G4C8
  | 11 => x7Reduce2D4K1G4C9
  | _ => .floor []

def x7Reduce2D5K1G5C0 : X7Evidence := .floor [(0, (150423 / 343750)), (1, (5824 / 15625)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce2D5K1G5C1 : X7Evidence := .floor [(0, (150423 / 343750)), (1, (5824 / 15625)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce2D5K1G5C2 : X7Evidence := .floor [(0, (150423 / 343750)), (1, (5824 / 15625)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce2D5K1G5C3 : X7Evidence := .floor [(0, (150423 / 343750)), (1, (5824 / 15625)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce2D5K1G5C4 : X7Evidence := .floor [(0, (150423 / 343750)), (1, (5824 / 15625)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce2D5K1G5C5 : X7Evidence := .floor [(0, (150423 / 343750)), (1, (5824 / 15625)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce2D5K1G5C6 : X7Evidence := .floor [(0, (150423 / 343750)), (1, (5824 / 15625)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce2D5K1G5C7 : X7Evidence := .floor [(0, (150423 / 343750)), (1, (5824 / 15625)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce2D5K1G5C8 : X7Evidence := .floor [(0, (150423 / 343750)), (1, (5824 / 15625)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce2D5K1G5C9 : X7Evidence := .floor [(0, (150423 / 343750)), (1, (5824 / 15625)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce2D5K1G5 : ℕ → X7Evidence
  | 0 => x7Reduce2D5K1G5C0
  | 1 => x7Reduce2D5K1G5C0
  | 2 => x7Reduce2D5K1G5C0
  | 3 => x7Reduce2D5K1G5C1
  | 4 => x7Reduce2D5K1G5C2
  | 5 => x7Reduce2D5K1G5C3
  | 6 => x7Reduce2D5K1G5C4
  | 7 => x7Reduce2D5K1G5C5
  | 8 => x7Reduce2D5K1G5C6
  | 9 => x7Reduce2D5K1G5C7
  | 10 => x7Reduce2D5K1G5C8
  | 11 => x7Reduce2D5K1G5C9
  | _ => .floor []

def x7Reduce2D5K1G1C0 : X7Evidence := .floor [(0, (150423 / 343750)), (1, (5824 / 15625)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce2D5K1G1C1 : X7Evidence := .floor [(0, (150423 / 343750)), (1, (5824 / 15625)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce2D5K1G1C2 : X7Evidence := .floor [(0, (150423 / 343750)), (1, (5824 / 15625)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce2D5K1G1 : ℕ → X7Evidence
  | 0 => x7Reduce2D5K1G1C0
  | 1 => x7Reduce2D5K1G1C0
  | 2 => x7Reduce2D5K1G1C0
  | 3 => x7Reduce2D5K1G1C0
  | 4 => x7Reduce2D5K1G1C0
  | 5 => x7Reduce2D5K1G1C0
  | 6 => x7Reduce2D5K1G1C1
  | 7 => x7Reduce2D5K1G1C1
  | 8 => x7Reduce2D5K1G1C1
  | 9 => x7Reduce2D5K1G1C1
  | 10 => x7Reduce2D5K1G1C1
  | 11 => x7Reduce2D5K1G1C2
  | _ => .floor []

def x7Reduce2Cases : X7Type → ℕ → X7Evidence
  | ⟨1, 2, 0⟩ => x7Reduce2D1K2G1
  | ⟨1, 5, 0⟩ => x7Reduce2D1K5G1
  | ⟨2, 1, 0⟩ => x7Reduce2D2K1G2
  | ⟨2, 1, 1⟩ => x7Reduce2D2K1G1
  | ⟨2, 2, 0⟩ => x7Reduce2D2K2G2
  | ⟨2, 2, 1⟩ => x7Reduce2D2K2G1
  | ⟨3, 1, 0⟩ => x7Reduce2D3K1G3
  | ⟨3, 1, 1⟩ => x7Reduce2D3K1G1
  | ⟨3, 1, 2⟩ => x7Reduce2D3K1G1
  | ⟨4, 1, 0⟩ => x7Reduce2D4K1G4
  | ⟨5, 1, 0⟩ => x7Reduce2D5K1G5
  | ⟨5, 1, 1⟩ => x7Reduce2D5K1G1
  | ⟨5, 1, 2⟩ => x7Reduce2D5K1G1
  | ⟨5, 1, 3⟩ => x7Reduce2D5K1G1
  | ⟨5, 1, 4⟩ => x7Reduce2D5K1G1
  | _ => fun _ => .floor []

theorem x7Reduce2Cases_ok : ∀ ty ∈ x7NonSurvivors, ∀ q ≤ 11,
    (x7Reduce2Cases ty q).ok x7Reduce2Cell ty q = true := by
  intro ty hty q hq
  simp only [x7NonSurvivors, List.mem_cons, List.not_mem_nil, or_false] at hty
  rcases hty with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> interval_cases q <;> decide +kernel

def x7Reduce2Strip : X7Strip x7NonSurvivors := ⟨x7Reduce2Cell, x7Reduce2Cases, x7Reduce2Cases_ok⟩

end Erdos361.Certificates.Row24Signed
