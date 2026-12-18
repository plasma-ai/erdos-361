module

public import Erdos361.Certificates.Row24Signed.X7Checker
import Mathlib.Tactic.IntervalCases

/-! # Donor cuts for the lower packing wedge -/

@[expose] public section

namespace Erdos361.Certificates.Row24Signed

def x7Wedge24Cell : Cell := ⟨(7466 / 16875), (44813 / 101250), (-1 / 8), (1 / 2), (-3098663 / 17000000), (8667 / 13600), 0⟩

def x7Wedge24D1K1G1C0 : X7Evidence := .floor [(0, (72955 / 34)), (1, (802335 / 374)), (2, 2), (6, 1), (10, (1 / 2))]

def x7Wedge24D1K1G1C1 : X7Evidence := .floor [(0, (252819 / 136)), (1, (2780703 / 1496)), (2, (3 / 2)), (6, 1), (11, (1 / 2))]

def x7Wedge24D1K1G1C2 : X7Evidence := .floor [(0, (106909 / 68)), (1, (1176033 / 748)), (2, 1), (6, 1), (12, (1 / 2))]

def x7Wedge24D1K1G1C3 : X7Evidence := .floor [(0, (174817 / 136)), (1, (1923429 / 1496)), (2, (1 / 2)), (6, 1), (13, (1 / 2))]

def x7Wedge24D1K1G1C4 : X7Evidence := .floor [(0, (16977 / 17)), (1, (186849 / 187)), (6, 1), (14, (1 / 2))]

def x7Wedge24D1K1G1C5 : X7Evidence := .floor [(0, (68214 / 119)), (1, (751068 / 1309)), (4, (1 / 7)), (6, 1), (15, (3 / 7))]

def x7Wedge24D1K1G1C6 : X7Evidence := .floor [(1, (12179295 / 33007744)), (3, (577375 / 446796)), (4, (699185 / 1787184)), (15, (1 / 7)), (16, (577375 / 3574368))]

def x7Wedge24D1K1G1C7 : X7Evidence := .floor [(1, (28526285 / 76254112)), (3, (149125 / 114687)), (4, (1903549 / 4128732)), (16, (1 / 8)), (17, (149125 / 1032183))]

def x7Wedge24D1K1G1C8 : X7Evidence := .floor [(1, (4805 / 2376)), (3, (8500 / 2187)), (4, (1 / 2187)), (17, (1 / 9)), (18, (850 / 2187))]

def x7Wedge24D1K1G1C9 : X7Evidence := .floor [(0, (5 / 11)), (4, (28943 / 37125)), (17, (757 / 7425)), (18, (34 / 4125))]

def x7Wedge24D1K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge24D1K1G1C0
  | 1 => x7Wedge24D1K1G1C0
  | 2 => x7Wedge24D1K1G1C0
  | 3 => x7Wedge24D1K1G1C1
  | 4 => x7Wedge24D1K1G1C2
  | 5 => x7Wedge24D1K1G1C3
  | 6 => x7Wedge24D1K1G1C4
  | 7 => x7Wedge24D1K1G1C5
  | 8 => x7Wedge24D1K1G1C6
  | 9 => x7Wedge24D1K1G1C7
  | 10 => x7Wedge24D1K1G1C8
  | 11 => x7Wedge24D1K1G1C9
  | _ => .floor []

def x7Wedge24D1K2G1C0 : X7Evidence := .floor [(0, (354375 / 827992)), (2, 1), (4, (348041 / 827992)), (6, (435981 / 827992)), (10, (21985 / 827992))]

def x7Wedge24D1K2G1C1 : X7Evidence := .floor [(0, (50319 / 136)), (1, (553203 / 1496)), (2, (5 / 6)), (6, (2 / 3)), (11, (1 / 6))]

def x7Wedge24D1K2G1C2 : X7Evidence := .floor [(0, (27989 / 102)), (1, (102581 / 374)), (2, (2 / 3)), (6, (2 / 3)), (12, (1 / 6))]

def x7Wedge24D1K2G1C3 : X7Evidence := .floor [(0, (72955 / 408)), (1, (267445 / 1496)), (2, (1 / 2)), (6, (2 / 3)), (13, (1 / 6))]

def x7Wedge24D1K2G1C4 : X7Evidence := .floor [(0, (5659 / 68)), (1, (62283 / 748)), (2, (1 / 3)), (6, (2 / 3)), (14, (1 / 6))]

def x7Wedge24D1K2G1C5 : X7Evidence := .floor [(1, (833705 / 9572156)), (3, (881000 / 1036557)), (4, (175954 / 1727595)), (14, (819809 / 10365570)), (15, (277939 / 5182785))]

def x7Wedge24D1K2G1C6 : X7Evidence := .floor [(0, (291980 / 1634567)), (3, (1124000 / 2596077)), (4, (258641 / 865359)), (14, (188539 / 5192154)), (15, (79769 / 2596077))]

def x7Wedge24D1K2G1C7 : X7Evidence := .floor [(0, (291980 / 1634567)), (3, (1124000 / 2596077)), (4, (258641 / 865359)), (14, (188539 / 5192154)), (15, (79769 / 2596077))]

def x7Wedge24D1K2G1 : ℕ → X7Evidence
  | 0 => x7Wedge24D1K2G1C0
  | 1 => x7Wedge24D1K2G1C0
  | 2 => x7Wedge24D1K2G1C0
  | 3 => x7Wedge24D1K2G1C0
  | 4 => x7Wedge24D1K2G1C0
  | 5 => x7Wedge24D1K2G1C1
  | 6 => x7Wedge24D1K2G1C2
  | 7 => x7Wedge24D1K2G1C3
  | 8 => x7Wedge24D1K2G1C4
  | 9 => x7Wedge24D1K2G1C5
  | 10 => x7Wedge24D1K2G1C6
  | 11 => x7Wedge24D1K2G1C7
  | _ => .floor []

def x7Wedge24D1K3G1C0 : X7Evidence := .floor [(0, (5625 / 20761)), (2, (83860 / 228371)), (4, (60651 / 228371)), (6, (83860 / 228371)), (10, (23209 / 1370226))]

def x7Wedge24D1K3G1C1 : X7Evidence := .floor [(0, (26250 / 104621)), (2, (337072 / 941589)), (4, (221027 / 941589)), (6, (360281 / 941589)), (11, (23209 / 941589))]

def x7Wedge24D1K3G1C2 : X7Evidence := .floor [(0, (16875 / 85492)), (2, (1 / 3)), (4, (19537 / 128238)), (6, (108701 / 256476)), (12, (23209 / 512952))]

def x7Wedge24D1K3G1C3 : X7Evidence := .floor [(0, (9920 / 601443)), (3, (21668000 / 31522689)), (4, (3241 / 31522689)), (12, (3939931 / 63045378)), (13, (218705 / 10507563))]

def x7Wedge24D1K3G1C4 : X7Evidence := .floor [(0, (2478605 / 24953467)), (3, (66272000 / 118895931)), (4, (13648069 / 118895931)), (12, (834266 / 16985133)), (13, (218705 / 39631977))]

def x7Wedge24D1K3G1C5 : X7Evidence := .floor [(0, (2478605 / 24953467)), (3, (66272000 / 118895931)), (4, (13648069 / 118895931)), (12, (834266 / 16985133)), (13, (218705 / 39631977))]

def x7Wedge24D1K3G1 : ℕ → X7Evidence
  | 0 => x7Wedge24D1K3G1C0
  | 1 => x7Wedge24D1K3G1C0
  | 2 => x7Wedge24D1K3G1C0
  | 3 => x7Wedge24D1K3G1C0
  | 4 => x7Wedge24D1K3G1C0
  | 5 => x7Wedge24D1K3G1C0
  | 6 => x7Wedge24D1K3G1C0
  | 7 => x7Wedge24D1K3G1C1
  | 8 => x7Wedge24D1K3G1C2
  | 9 => x7Wedge24D1K3G1C3
  | 10 => x7Wedge24D1K3G1C4
  | 11 => x7Wedge24D1K3G1C5
  | _ => .floor []

def x7Wedge24D1K4G1C0 : X7Evidence := .floor [(0, (16875 / 85492)), (2, (612 / 21373)), (4, (18313 / 85492)), (6, (23209 / 85492)), (10, (153 / 21373))]

def x7Wedge24D1K4G1C1 : X7Evidence := .floor [(0, (649431 / 4759172)), (3, (367200 / 1189793)), (4, (577793 / 4759172)), (6, (577793 / 4759172)), (10, (30600 / 1189793))]

def x7Wedge24D1K4G1C2 : X7Evidence := .floor [(0, (649431 / 4759172)), (3, (367200 / 1189793)), (4, (577793 / 4759172)), (6, (577793 / 4759172)), (10, (30600 / 1189793))]

def x7Wedge24D1K4G1C3 : X7Evidence := .floor [(0, (649431 / 4759172)), (3, (367200 / 1189793)), (4, (577793 / 4759172)), (6, (577793 / 4759172)), (10, (30600 / 1189793))]

def x7Wedge24D1K4G1 : ℕ → X7Evidence
  | 0 => x7Wedge24D1K4G1C0
  | 1 => x7Wedge24D1K4G1C0
  | 2 => x7Wedge24D1K4G1C0
  | 3 => x7Wedge24D1K4G1C0
  | 4 => x7Wedge24D1K4G1C0
  | 5 => x7Wedge24D1K4G1C0
  | 6 => x7Wedge24D1K4G1C0
  | 7 => x7Wedge24D1K4G1C0
  | 8 => x7Wedge24D1K4G1C0
  | 9 => x7Wedge24D1K4G1C1
  | 10 => x7Wedge24D1K4G1C2
  | 11 => x7Wedge24D1K4G1C3
  | _ => .floor []

def x7Wedge24D1K5G1C0 : X7Evidence := .floor [(0, (90887 / 8500)), (1, (7902993 / 748000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge24D1K5G1C1 : X7Evidence := .floor [(0, (90887 / 8500)), (1, (7902993 / 748000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge24D1K5G1 : ℕ → X7Evidence
  | 0 => x7Wedge24D1K5G1C0
  | 1 => x7Wedge24D1K5G1C0
  | 2 => x7Wedge24D1K5G1C0
  | 3 => x7Wedge24D1K5G1C0
  | 4 => x7Wedge24D1K5G1C0
  | 5 => x7Wedge24D1K5G1C0
  | 6 => x7Wedge24D1K5G1C0
  | 7 => x7Wedge24D1K5G1C0
  | 8 => x7Wedge24D1K5G1C0
  | 9 => x7Wedge24D1K5G1C0
  | 10 => x7Wedge24D1K5G1C0
  | 11 => x7Wedge24D1K5G1C1
  | _ => .floor []

def x7Wedge24D2K1G2C0 : X7Evidence := .floor [(0, (151569 / 136)), (1, (1666953 / 1496)), (2, (1 / 2)), (6, (1 / 2)), (10, (1 / 4))]

def x7Wedge24D2K1G2C1 : X7Evidence := .floor [(0, (264137 / 272)), (1, (2905269 / 2992)), (2, (1 / 4)), (6, (1 / 2)), (11, (1 / 4))]

def x7Wedge24D2K1G2C2 : X7Evidence := .floor [(0, (14071 / 17)), (1, (309579 / 374)), (6, (1 / 2)), (12, (1 / 4))]

def x7Wedge24D2K1G2C3 : X7Evidence := .floor [(0, (18017 / 34)), (1, (99102 / 187)), (4, (1 / 10)), (6, (1 / 2)), (13, (1 / 5))]

def x7Wedge24D2K1G2C4 : X7Evidence := .floor [(0, (11267 / 34)), (1, (61977 / 187)), (4, (1 / 6)), (6, (1 / 2)), (14, (1 / 6))]

def x7Wedge24D2K1G2C5 : X7Evidence := .floor [(0, (45119 / 238)), (1, (248214 / 1309)), (4, (3 / 14)), (6, (1 / 2)), (15, (1 / 7))]

def x7Wedge24D2K1G2C6 : X7Evidence := .floor [(1, (37848735 / 264061952)), (3, (3353375 / 3574368)), (4, (3540049 / 14297472)), (15, (1 / 14)), (16, (1566191 / 28594944))]

def x7Wedge24D2K1G2C7 : X7Evidence := .floor [(0, (361865 / 21992696)), (3, (333500 / 485133)), (4, (11643655 / 34929576)), (16, (1 / 16)), (17, (181867 / 8732394))]

def x7Wedge24D2K1G2C8 : X7Evidence := .floor [(0, (40663 / 299200)), (3, (1 / 2)), (4, (112648069 / 297000000)), (16, (2851931 / 66000000)), (17, (1273069 / 74250000))]

def x7Wedge24D2K1G2C9 : X7Evidence := .floor [(0, (40663 / 299200)), (3, (1 / 2)), (4, (112648069 / 297000000)), (16, (2851931 / 66000000)), (17, (1273069 / 74250000))]

def x7Wedge24D2K1G2 : ℕ → X7Evidence
  | 0 => x7Wedge24D2K1G2C0
  | 1 => x7Wedge24D2K1G2C0
  | 2 => x7Wedge24D2K1G2C0
  | 3 => x7Wedge24D2K1G2C1
  | 4 => x7Wedge24D2K1G2C2
  | 5 => x7Wedge24D2K1G2C3
  | 6 => x7Wedge24D2K1G2C4
  | 7 => x7Wedge24D2K1G2C5
  | 8 => x7Wedge24D2K1G2C6
  | 9 => x7Wedge24D2K1G2C7
  | 10 => x7Wedge24D2K1G2C8
  | 11 => x7Wedge24D2K1G2C9
  | _ => .floor []

def x7Wedge24D2K1G1C0 : X7Evidence := .floor [(0, (151569 / 136)), (1, (1666953 / 1496)), (2, (1 / 2)), (6, (1 / 2)), (10, (1 / 4))]

def x7Wedge24D2K1G1C1 : X7Evidence := .floor [(0, (14071 / 17)), (1, (309579 / 374)), (6, (1 / 2)), (11, (1 / 4))]

def x7Wedge24D2K1G1C2 : X7Evidence := .floor [(0, (11267 / 34)), (1, (61977 / 187)), (4, (1 / 6)), (6, (1 / 2)), (12, (1 / 6))]

def x7Wedge24D2K1G1C3 : X7Evidence := .floor [(0, (5659 / 68)), (1, (62283 / 748)), (4, (1 / 4)), (6, (1 / 2)), (13, (1 / 8))]

def x7Wedge24D2K1G1C4 : X7Evidence := .shell [(0, (728009 / 6800)), (1, (5830341 / 54400)), (3, (7 / 4))] [[(1, (149737 / 598400)), (3, (1 / 4))], [(0, (17265339 / 6247862)), (3, (1713600 / 3123931)), (4, (55927489 / 12495724)), (5, (18440317 / 12495724)), (7, (44038303 / 6247862))], [(1, (345577 / 119680)), (3, (5 / 4)), (5, 1), (6, 1)], [(1, (50625 / 124498)), (2, (306 / 5659)), (4, (119451 / 22636)), (5, (96815 / 22636)), (7, (16365 / 11318))]]

def x7Wedge24D2K1G1C5 : X7Evidence := .floor [(0, (40663 / 299200)), (3, (1 / 2)), (4, (112648069 / 297000000)), (13, (6151931 / 118800000)), (14, (1273069 / 148500000))]

def x7Wedge24D2K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge24D2K1G1C0
  | 1 => x7Wedge24D2K1G1C0
  | 2 => x7Wedge24D2K1G1C0
  | 3 => x7Wedge24D2K1G1C1
  | 4 => x7Wedge24D2K1G1C1
  | 5 => x7Wedge24D2K1G1C2
  | 6 => x7Wedge24D2K1G1C2
  | 7 => x7Wedge24D2K1G1C3
  | 8 => x7Wedge24D2K1G1C3
  | 9 => x7Wedge24D2K1G1C4
  | 10 => x7Wedge24D2K1G1C4
  | 11 => x7Wedge24D2K1G1C5
  | _ => .floor []

def x7Wedge24D2K2G2C0 : X7Evidence := .floor [(0, (84375 / 413996)), (4, (102581 / 413996)), (6, (103805 / 413996)), (10, (153 / 206998))]

def x7Wedge24D2K2G2C1 : X7Evidence := .floor [(0, (10042407 / 49452484)), (3, (122400 / 135994331)), (4, (134525531 / 543977324)), (6, (136483931 / 543977324)), (11, (122400 / 135994331))]

def x7Wedge24D2K2G2C2 : X7Evidence := .floor [(0, (42966477 / 212780524)), (3, (122400 / 53195131)), (4, (52460731 / 212780524)), (6, (53439931 / 212780524)), (12, (61200 / 53195131))]

def x7Wedge24D2K2G2C3 : X7Evidence := .floor [(0, (61399431 / 307144772)), (3, (367200 / 76786193)), (4, (75317393 / 307144772)), (6, (77275793 / 307144772)), (13, (122400 / 76786193))]

def x7Wedge24D2K2G2C4 : X7Evidence := .floor [(0, (9216477 / 47182124)), (3, (122400 / 11795531)), (4, (11428331 / 47182124)), (6, (11917931 / 47182124)), (14, (30600 / 11795531))]

def x7Wedge24D2K2G2C5 : X7Evidence := .floor [(0, (1116477 / 6145964)), (3, (122400 / 1536491)), (4, (1463051 / 6145964)), (6, (1365131 / 6145964)), (14, (6120 / 1536491))]

def x7Wedge24D2K2G2C6 : X7Evidence := .floor [(0, (1116477 / 6145964)), (3, (122400 / 1536491)), (4, (1463051 / 6145964)), (6, (1365131 / 6145964)), (14, (6120 / 1536491))]

def x7Wedge24D2K2G2C7 : X7Evidence := .floor [(0, (1116477 / 6145964)), (3, (122400 / 1536491)), (4, (1463051 / 6145964)), (6, (1365131 / 6145964)), (14, (6120 / 1536491))]

def x7Wedge24D2K2G2 : ℕ → X7Evidence
  | 0 => x7Wedge24D2K2G2C0
  | 1 => x7Wedge24D2K2G2C0
  | 2 => x7Wedge24D2K2G2C0
  | 3 => x7Wedge24D2K2G2C0
  | 4 => x7Wedge24D2K2G2C0
  | 5 => x7Wedge24D2K2G2C1
  | 6 => x7Wedge24D2K2G2C2
  | 7 => x7Wedge24D2K2G2C3
  | 8 => x7Wedge24D2K2G2C4
  | 9 => x7Wedge24D2K2G2C5
  | 10 => x7Wedge24D2K2G2C6
  | 11 => x7Wedge24D2K2G2C7
  | _ => .floor []

def x7Wedge24D2K2G1C0 : X7Evidence := .floor [(0, (84375 / 413996)), (4, (102581 / 413996)), (6, (103805 / 413996)), (10, (153 / 206998))]

def x7Wedge24D2K2G1C1 : X7Evidence := .floor [(0, (42966477 / 212780524)), (3, (122400 / 53195131)), (4, (52460731 / 212780524)), (6, (53439931 / 212780524)), (11, (61200 / 53195131))]

def x7Wedge24D2K2G1C2 : X7Evidence := .floor [(0, (9216477 / 47182124)), (3, (122400 / 11795531)), (4, (11428331 / 47182124)), (6, (11917931 / 47182124)), (12, (30600 / 11795531))]

def x7Wedge24D2K2G1C3 : X7Evidence := .floor [(0, (1116477 / 6145964)), (3, (122400 / 1536491)), (4, (1463051 / 6145964)), (6, (1365131 / 6145964)), (12, (6120 / 1536491))]

def x7Wedge24D2K2G1C4 : X7Evidence := .floor [(0, (1116477 / 6145964)), (3, (122400 / 1536491)), (4, (1463051 / 6145964)), (6, (1365131 / 6145964)), (12, (6120 / 1536491))]

def x7Wedge24D2K2G1 : ℕ → X7Evidence
  | 0 => x7Wedge24D2K2G1C0
  | 1 => x7Wedge24D2K2G1C0
  | 2 => x7Wedge24D2K2G1C0
  | 3 => x7Wedge24D2K2G1C0
  | 4 => x7Wedge24D2K2G1C0
  | 5 => x7Wedge24D2K2G1C1
  | 6 => x7Wedge24D2K2G1C1
  | 7 => x7Wedge24D2K2G1C2
  | 8 => x7Wedge24D2K2G1C2
  | 9 => x7Wedge24D2K2G1C3
  | 10 => x7Wedge24D2K2G1C3
  | 11 => x7Wedge24D2K2G1C4
  | _ => .floor []

def x7Wedge24D3K1G3C0 : X7Evidence := .floor [(0, (39307 / 51)), (1, (144103 / 187)), (6, (1 / 3)), (10, (1 / 6))]

def x7Wedge24D3K1G3C1 : X7Evidence := .floor [(0, (22432 / 51)), (1, (82228 / 187)), (4, (1 / 9)), (6, (1 / 3)), (11, (1 / 9))]

def x7Wedge24D3K1G3C2 : X7Evidence := .floor [(0, (27989 / 102)), (1, (102581 / 374)), (4, (1 / 6)), (6, (1 / 3)), (12, (1 / 12))]

def x7Wedge24D3K1G3C3 : X7Evidence := .floor [(0, (8932 / 51)), (1, (32728 / 187)), (4, (1 / 5)), (6, (1 / 3)), (13, (1 / 15))]

def x7Wedge24D3K1G3C4 : X7Evidence := .floor [(0, (5557 / 51)), (1, (20353 / 187)), (4, (2 / 9)), (6, (1 / 3)), (14, (1 / 18))]

def x7Wedge24D3K1G3C5 : X7Evidence := .floor [(0, (22024 / 357)), (1, (80596 / 1309)), (4, (5 / 21)), (6, (1 / 3)), (15, (1 / 21))]

def x7Wedge24D3K1G3C6 : X7Evidence := .floor [(1, (4496715 / 66015488)), (3, (732875 / 893592)), (4, (713893 / 3574368)), (15, (1 / 21)), (16, (137147 / 7148736))]

def x7Wedge24D3K1G3C7 : X7Evidence := .floor [(0, (2221 / 74800)), (3, (2 / 3)), (4, (18254023 / 74250000)), (15, (308477 / 18562500)), (16, (4028161 / 148500000))]

def x7Wedge24D3K1G3C8 : X7Evidence := .floor [(0, (2221 / 74800)), (3, (2 / 3)), (4, (18254023 / 74250000)), (15, (308477 / 18562500)), (16, (4028161 / 148500000))]

def x7Wedge24D3K1G3C9 : X7Evidence := .floor [(0, (2221 / 74800)), (3, (2 / 3)), (4, (18254023 / 74250000)), (15, (308477 / 18562500)), (16, (4028161 / 148500000))]

def x7Wedge24D3K1G3 : ℕ → X7Evidence
  | 0 => x7Wedge24D3K1G3C0
  | 1 => x7Wedge24D3K1G3C0
  | 2 => x7Wedge24D3K1G3C0
  | 3 => x7Wedge24D3K1G3C1
  | 4 => x7Wedge24D3K1G3C2
  | 5 => x7Wedge24D3K1G3C3
  | 6 => x7Wedge24D3K1G3C4
  | 7 => x7Wedge24D3K1G3C5
  | 8 => x7Wedge24D3K1G3C6
  | 9 => x7Wedge24D3K1G3C7
  | 10 => x7Wedge24D3K1G3C8
  | 11 => x7Wedge24D3K1G3C9
  | _ => .floor []

def x7Wedge24D3K1G1C0 : X7Evidence := .floor [(0, (22432 / 51)), (1, (82228 / 187)), (4, (1 / 9)), (6, (1 / 3)), (10, (1 / 9))]

def x7Wedge24D3K1G1C1 : X7Evidence := .floor [(0, (5557 / 51)), (1, (20353 / 187)), (4, (2 / 9)), (6, (1 / 3)), (11, (1 / 18))]

def x7Wedge24D3K1G1C2 : X7Evidence := .floor [(0, (365404 / 3395931)), (3, (217600 / 10187793)), (4, (23336317 / 91690137)), (6, (1 / 3)), (12, (3613531 / 91690137))]

def x7Wedge24D3K1G1C3 : X7Evidence := .floor [(0, (2101073 / 9589393)), (3, (1251200 / 28768179)), (4, (79077475 / 258913611)), (6, (1991954 / 9589393)), (12, (3613531 / 258913611))]

def x7Wedge24D3K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge24D3K1G1C0
  | 1 => x7Wedge24D3K1G1C0
  | 2 => x7Wedge24D3K1G1C0
  | 3 => x7Wedge24D3K1G1C0
  | 4 => x7Wedge24D3K1G1C1
  | 5 => x7Wedge24D3K1G1C1
  | 6 => x7Wedge24D3K1G1C1
  | 7 => x7Wedge24D3K1G1C2
  | 8 => x7Wedge24D3K1G1C2
  | 9 => x7Wedge24D3K1G1C2
  | 10 => x7Wedge24D3K1G1C3
  | 11 => x7Wedge24D3K1G1C3
  | _ => .floor []

def x7Wedge24D4K1G4C0 : X7Evidence := .floor [(0, (1197117 / 5871404)), (3, (13600 / 13210659)), (4, (13156259 / 52842636)), (6, (1 / 4)), (10, (6800 / 13210659))]

def x7Wedge24D4K1G4C1 : X7Evidence := .floor [(0, (6274053 / 30842636)), (3, (13600 / 7710659)), (4, (23023177 / 92527908)), (6, (1 / 4)), (11, (13600 / 23131977))]

def x7Wedge24D4K1G4C2 : X7Evidence := .floor [(0, (121941 / 601292)), (3, (13600 / 4960659)), (4, (4933459 / 19842636)), (6, (1 / 4)), (12, (3400 / 4960659))]

def x7Wedge24D4K1G4C3 : X7Evidence := .floor [(0, (99039 / 490468)), (3, (13600 / 3310659)), (4, (3288899 / 13242636)), (6, (1 / 4)), (13, (2720 / 3310659))]

def x7Wedge24D4K1G4C4 : X7Evidence := .floor [(0, (1774053 / 8842636)), (3, (13600 / 2210659)), (4, (6577577 / 26527908)), (6, (1 / 4)), (14, (6800 / 6631977))]

def x7Wedge24D4K1G4C5 : X7Evidence := .floor [(0, (2639457 / 13299484)), (3, (95200 / 9974613)), (4, (9865813 / 39898452)), (6, (1 / 4)), (15, (13600 / 9974613))]

def x7Wedge24D4K1G4C6 : X7Evidence := .floor [(1, (16111845 / 528123904)), (3, (5441125 / 7148736)), (4, (5026667 / 28594944)), (15, (1 / 28)), (16, (79573 / 57189888))]

def x7Wedge24D4K1G4C7 : X7Evidence := .floor [(1, (14011 / 598400)), (3, (3 / 4)), (4, (3627439 / 20250000)), (15, (42359 / 1265625)), (16, (79573 / 40500000))]

def x7Wedge24D4K1G4C8 : X7Evidence := .floor [(1, (14011 / 598400)), (3, (3 / 4)), (4, (3627439 / 20250000)), (15, (42359 / 1265625)), (16, (79573 / 40500000))]

def x7Wedge24D4K1G4C9 : X7Evidence := .floor [(1, (14011 / 598400)), (3, (3 / 4)), (4, (3627439 / 20250000)), (15, (42359 / 1265625)), (16, (79573 / 40500000))]

def x7Wedge24D4K1G4 : ℕ → X7Evidence
  | 0 => x7Wedge24D4K1G4C0
  | 1 => x7Wedge24D4K1G4C0
  | 2 => x7Wedge24D4K1G4C0
  | 3 => x7Wedge24D4K1G4C1
  | 4 => x7Wedge24D4K1G4C2
  | 5 => x7Wedge24D4K1G4C3
  | 6 => x7Wedge24D4K1G4C4
  | 7 => x7Wedge24D4K1G4C5
  | 8 => x7Wedge24D4K1G4C6
  | 9 => x7Wedge24D4K1G4C7
  | 10 => x7Wedge24D4K1G4C8
  | 11 => x7Wedge24D4K1G4C9
  | _ => .floor []

def x7Wedge24D4K1G1C0 : X7Evidence := .floor [(0, (121941 / 601292)), (3, (13600 / 4960659)), (4, (4933459 / 19842636)), (6, (1 / 4)), (10, (3400 / 4960659))]

def x7Wedge24D4K1G1C1 : X7Evidence := .floor [(0, (72117 / 371404)), (3, (13600 / 835659)), (4, (822059 / 3342636)), (6, (1 / 4)), (11, (1700 / 835659))]

def x7Wedge24D4K1G1C2 : X7Evidence := .floor [(0, (4024431 / 21857572)), (3, (367200 / 5464393)), (4, (5341993 / 21857572)), (6, (4974793 / 21857572)), (11, (15300 / 5464393))]

def x7Wedge24D4K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge24D4K1G1C0
  | 1 => x7Wedge24D4K1G1C0
  | 2 => x7Wedge24D4K1G1C0
  | 3 => x7Wedge24D4K1G1C0
  | 4 => x7Wedge24D4K1G1C0
  | 5 => x7Wedge24D4K1G1C1
  | 6 => x7Wedge24D4K1G1C1
  | 7 => x7Wedge24D4K1G1C1
  | 8 => x7Wedge24D4K1G1C1
  | 9 => x7Wedge24D4K1G1C2
  | 10 => x7Wedge24D4K1G1C2
  | 11 => x7Wedge24D4K1G1C2
  | _ => .floor []

def x7Wedge24D4K1G2C0 : X7Evidence := .floor [(0, (1197117 / 5871404)), (3, (13600 / 13210659)), (4, (13156259 / 52842636)), (6, (1 / 4)), (10, (6800 / 13210659))]

def x7Wedge24D4K1G2C1 : X7Evidence := .floor [(0, (121941 / 601292)), (3, (13600 / 4960659)), (4, (4933459 / 19842636)), (6, (1 / 4)), (11, (3400 / 4960659))]

def x7Wedge24D4K1G2C2 : X7Evidence := .floor [(0, (1774053 / 8842636)), (3, (13600 / 2210659)), (4, (6577577 / 26527908)), (6, (1 / 4)), (12, (6800 / 6631977))]

def x7Wedge24D4K1G2C3 : X7Evidence := .floor [(0, (72117 / 371404)), (3, (13600 / 835659)), (4, (822059 / 3342636)), (6, (1 / 4)), (13, (1700 / 835659))]

def x7Wedge24D4K1G2C4 : X7Evidence := .floor [(0, (4024431 / 21857572)), (3, (367200 / 5464393)), (4, (5341993 / 21857572)), (6, (4974793 / 21857572)), (13, (15300 / 5464393))]

def x7Wedge24D4K1G2C5 : X7Evidence := .floor [(0, (4024431 / 21857572)), (3, (367200 / 5464393)), (4, (5341993 / 21857572)), (6, (4974793 / 21857572)), (13, (15300 / 5464393))]

def x7Wedge24D4K1G2 : ℕ → X7Evidence
  | 0 => x7Wedge24D4K1G2C0
  | 1 => x7Wedge24D4K1G2C0
  | 2 => x7Wedge24D4K1G2C0
  | 3 => x7Wedge24D4K1G2C1
  | 4 => x7Wedge24D4K1G2C1
  | 5 => x7Wedge24D4K1G2C2
  | 6 => x7Wedge24D4K1G2C2
  | 7 => x7Wedge24D4K1G2C3
  | 8 => x7Wedge24D4K1G2C3
  | 9 => x7Wedge24D4K1G2C4
  | 10 => x7Wedge24D4K1G2C4
  | 11 => x7Wedge24D4K1G2C5
  | _ => .floor []

def x7Wedge24D5K1G5C0 : X7Evidence := .floor [(0, (90887 / 8500)), (1, (7902993 / 748000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge24D5K1G5C1 : X7Evidence := .floor [(0, (90887 / 8500)), (1, (7902993 / 748000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge24D5K1G5C2 : X7Evidence := .floor [(0, (90887 / 8500)), (1, (7902993 / 748000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge24D5K1G5C3 : X7Evidence := .floor [(0, (90887 / 8500)), (1, (7902993 / 748000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge24D5K1G5C4 : X7Evidence := .floor [(0, (90887 / 8500)), (1, (7902993 / 748000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge24D5K1G5C5 : X7Evidence := .floor [(0, (90887 / 8500)), (1, (7902993 / 748000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge24D5K1G5C6 : X7Evidence := .floor [(0, (90887 / 8500)), (1, (7902993 / 748000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge24D5K1G5C7 : X7Evidence := .floor [(0, (90887 / 8500)), (1, (7902993 / 748000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge24D5K1G5C8 : X7Evidence := .floor [(0, (90887 / 8500)), (1, (7902993 / 748000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge24D5K1G5C9 : X7Evidence := .floor [(0, (90887 / 8500)), (1, (7902993 / 748000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge24D5K1G5 : ℕ → X7Evidence
  | 0 => x7Wedge24D5K1G5C0
  | 1 => x7Wedge24D5K1G5C0
  | 2 => x7Wedge24D5K1G5C0
  | 3 => x7Wedge24D5K1G5C1
  | 4 => x7Wedge24D5K1G5C2
  | 5 => x7Wedge24D5K1G5C3
  | 6 => x7Wedge24D5K1G5C4
  | 7 => x7Wedge24D5K1G5C5
  | 8 => x7Wedge24D5K1G5C6
  | 9 => x7Wedge24D5K1G5C7
  | 10 => x7Wedge24D5K1G5C8
  | 11 => x7Wedge24D5K1G5C9
  | _ => .floor []

def x7Wedge24D5K1G1C0 : X7Evidence := .floor [(0, (90887 / 8500)), (1, (7902993 / 748000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge24D5K1G1C1 : X7Evidence := .floor [(0, (90887 / 8500)), (1, (7902993 / 748000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge24D5K1G1C2 : X7Evidence := .floor [(0, (90887 / 8500)), (1, (7902993 / 748000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge24D5K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge24D5K1G1C0
  | 1 => x7Wedge24D5K1G1C0
  | 2 => x7Wedge24D5K1G1C0
  | 3 => x7Wedge24D5K1G1C0
  | 4 => x7Wedge24D5K1G1C0
  | 5 => x7Wedge24D5K1G1C0
  | 6 => x7Wedge24D5K1G1C1
  | 7 => x7Wedge24D5K1G1C1
  | 8 => x7Wedge24D5K1G1C1
  | 9 => x7Wedge24D5K1G1C1
  | 10 => x7Wedge24D5K1G1C1
  | 11 => x7Wedge24D5K1G1C2
  | _ => .floor []

def x7Wedge24Cases : X7Type → ℕ → X7Evidence
  | ⟨1, 1, 0⟩ => x7Wedge24D1K1G1
  | ⟨1, 2, 0⟩ => x7Wedge24D1K2G1
  | ⟨1, 3, 0⟩ => x7Wedge24D1K3G1
  | ⟨1, 4, 0⟩ => x7Wedge24D1K4G1
  | ⟨1, 5, 0⟩ => x7Wedge24D1K5G1
  | ⟨2, 1, 0⟩ => x7Wedge24D2K1G2
  | ⟨2, 1, 1⟩ => x7Wedge24D2K1G1
  | ⟨2, 2, 0⟩ => x7Wedge24D2K2G2
  | ⟨2, 2, 1⟩ => x7Wedge24D2K2G1
  | ⟨3, 1, 0⟩ => x7Wedge24D3K1G3
  | ⟨3, 1, 1⟩ => x7Wedge24D3K1G1
  | ⟨3, 1, 2⟩ => x7Wedge24D3K1G1
  | ⟨4, 1, 0⟩ => x7Wedge24D4K1G4
  | ⟨4, 1, 1⟩ => x7Wedge24D4K1G1
  | ⟨4, 1, 2⟩ => x7Wedge24D4K1G2
  | ⟨4, 1, 3⟩ => x7Wedge24D4K1G1
  | ⟨5, 1, 0⟩ => x7Wedge24D5K1G5
  | ⟨5, 1, 1⟩ => x7Wedge24D5K1G1
  | ⟨5, 1, 2⟩ => x7Wedge24D5K1G1
  | ⟨5, 1, 3⟩ => x7Wedge24D5K1G1
  | ⟨5, 1, 4⟩ => x7Wedge24D5K1G1
  | _ => fun _ => .floor []

theorem x7Wedge24Cases_ok : ∀ ty ∈ x7Types, ∀ q ≤ 11,
    (x7Wedge24Cases ty q).ok x7Wedge24Cell ty q = true := by
  intro ty hty q hq
  simp only [x7Types, List.mem_cons, List.not_mem_nil, or_false] at hty
  rcases hty with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> interval_cases q <;> decide +kernel

def x7Wedge24Strip : X7Strip x7Types := ⟨x7Wedge24Cell, x7Wedge24Cases, x7Wedge24Cases_ok⟩

end Erdos361.Certificates.Row24Signed
