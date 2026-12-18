module

public import Erdos361.Certificates.Row24Signed.X7Checker
import Mathlib.Tactic.IntervalCases

/-! # Donor cuts for the lower packing wedge -/

@[expose] public section

namespace Erdos361.Certificates.Row24Signed

def x7Wedge25Cell : Cell := ⟨(44813 / 101250), (4483 / 10125), (-1 / 8), (1 / 2), (844881 / 17000000), (1539 / 13600), 0⟩

def x7Wedge25D1K1G1C0 : X7Evidence := .floor [(0, (802675 / 374)), (1, (72955 / 34)), (2, 2), (6, 1), (10, (1 / 2))]

def x7Wedge25D1K1G1C1 : X7Evidence := .floor [(0, (2781315 / 1496)), (1, (252819 / 136)), (2, (3 / 2)), (6, 1), (11, (1 / 2))]

def x7Wedge25D1K1G1C2 : X7Evidence := .floor [(0, (1175965 / 748)), (1, (106909 / 68)), (2, 1), (6, 1), (12, (1 / 2))]

def x7Wedge25D1K1G1C3 : X7Evidence := .floor [(0, (1922545 / 1496)), (1, (174817 / 136)), (2, (1 / 2)), (6, 1), (13, (1 / 2))]

def x7Wedge25D1K1G1C4 : X7Evidence := .floor [(0, (186645 / 187)), (1, (16977 / 17)), (6, 1), (14, (1 / 2))]

def x7Wedge25D1K1G1C5 : X7Evidence := .floor [(0, (749640 / 1309)), (1, (68214 / 119)), (4, (1 / 7)), (6, 1), (15, (3 / 7))]

def x7Wedge25D1K1G1C6 : X7Evidence := .floor [(0, (10176665 / 33007744)), (3, (577375 / 446796)), (4, (699185 / 1787184)), (15, (1 / 7)), (16, (577375 / 3574368))]

def x7Wedge25D1K1G1C7 : X7Evidence := .floor [(0, (23440795 / 76254112)), (3, (149125 / 114687)), (4, (1903549 / 4128732)), (16, (1 / 8)), (17, (149125 / 1032183))]

def x7Wedge25D1K1G1C8 : X7Evidence := .floor [(0, (35 / 2376)), (3, (8500 / 2187)), (4, (1 / 2187)), (17, (1 / 9)), (18, (850 / 2187))]

def x7Wedge25D1K1G1C9 : X7Evidence := .floor [(0, (5 / 11)), (4, (7892 / 10125)), (17, (208 / 2025)), (18, (17 / 2250))]

def x7Wedge25D1K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge25D1K1G1C0
  | 1 => x7Wedge25D1K1G1C0
  | 2 => x7Wedge25D1K1G1C0
  | 3 => x7Wedge25D1K1G1C1
  | 4 => x7Wedge25D1K1G1C2
  | 5 => x7Wedge25D1K1G1C3
  | 6 => x7Wedge25D1K1G1C4
  | 7 => x7Wedge25D1K1G1C5
  | 8 => x7Wedge25D1K1G1C6
  | 9 => x7Wedge25D1K1G1C7
  | 10 => x7Wedge25D1K1G1C8
  | 11 => x7Wedge25D1K1G1C9
  | _ => .floor []

def x7Wedge25D1K2G1C0 : X7Evidence := .floor [(0, (1063125 / 2483228)), (2, 1), (4, (94979 / 225748)), (6, (118839 / 225748)), (10, (5965 / 225748))]

def x7Wedge25D1K2G1C1 : X7Evidence := .floor [(0, (553815 / 1496)), (1, (50319 / 136)), (2, (5 / 6)), (6, (2 / 3)), (11, (1 / 6))]

def x7Wedge25D1K2G1C2 : X7Evidence := .floor [(0, (308015 / 1122)), (1, (27989 / 102)), (2, (2 / 3)), (6, (2 / 3)), (12, (1 / 6))]

def x7Wedge25D1K2G1C3 : X7Evidence := .floor [(0, (802675 / 4488)), (1, (72955 / 408)), (2, (1 / 2)), (6, (2 / 3)), (13, (1 / 6))]

def x7Wedge25D1K2G1C4 : X7Evidence := .floor [(0, (62215 / 748)), (1, (5659 / 68)), (2, (1 / 3)), (6, (2 / 3)), (14, (1 / 6))]

def x7Wedge25D1K2G1C5 : X7Evidence := .floor [(0, (3430335 / 9572156)), (3, (881000 / 1036557)), (4, (175954 / 1727595)), (14, (819809 / 10365570)), (15, (277939 / 5182785))]

def x7Wedge25D1K2G1C6 : X7Evidence := .floor [(0, (17067805 / 42085098)), (3, (3946000 / 9114687)), (4, (907771 / 3038229)), (14, (666809 / 18229374)), (15, (277939 / 9114687))]

def x7Wedge25D1K2G1C7 : X7Evidence := .floor [(0, (17067805 / 42085098)), (3, (3946000 / 9114687)), (4, (907771 / 3038229)), (14, (666809 / 18229374)), (15, (277939 / 9114687))]

def x7Wedge25D1K2G1 : ℕ → X7Evidence
  | 0 => x7Wedge25D1K2G1C0
  | 1 => x7Wedge25D1K2G1C0
  | 2 => x7Wedge25D1K2G1C0
  | 3 => x7Wedge25D1K2G1C0
  | 4 => x7Wedge25D1K2G1C0
  | 5 => x7Wedge25D1K2G1C1
  | 6 => x7Wedge25D1K2G1C2
  | 7 => x7Wedge25D1K2G1C3
  | 8 => x7Wedge25D1K2G1C4
  | 9 => x7Wedge25D1K2G1C5
  | 10 => x7Wedge25D1K2G1C6
  | 11 => x7Wedge25D1K2G1C7
  | _ => .floor []

def x7Wedge25D1K3G1C0 : X7Evidence := .floor [(0, (16875 / 62249)), (2, (22840 / 62249)), (4, (16569 / 62249)), (6, (22840 / 62249)), (10, (6271 / 373494))]

def x7Wedge25D1K3G1C1 : X7Evidence := .floor [(0, (78750 / 313489)), (2, (91768 / 256491)), (4, (60413 / 256491)), (6, (98039 / 256491)), (11, (6271 / 256491))]

def x7Wedge25D1K3G1C2 : X7Evidence := .floor [(0, (50625 / 255728)), (2, (1 / 3)), (4, (5353 / 34872)), (6, (29519 / 69744)), (12, (6271 / 139488))]

def x7Wedge25D1K3G1C3 : X7Evidence := .floor [(0, (83360 / 221221)), (3, (724000 / 1054053)), (4, (557 / 1054053)), (12, (131687 / 2108106)), (13, (7285 / 351351))]

def x7Wedge25D1K3G1C4 : X7Evidence := .floor [(0, (1542005 / 3938968)), (3, (2258500 / 4052187)), (4, (464813 / 4052187)), (12, (199624 / 4052187)), (13, (7285 / 1350729))]

def x7Wedge25D1K3G1C5 : X7Evidence := .floor [(0, (1542005 / 3938968)), (3, (2258500 / 4052187)), (4, (464813 / 4052187)), (12, (199624 / 4052187)), (13, (7285 / 1350729))]

def x7Wedge25D1K3G1 : ℕ → X7Evidence
  | 0 => x7Wedge25D1K3G1C0
  | 1 => x7Wedge25D1K3G1C0
  | 2 => x7Wedge25D1K3G1C0
  | 3 => x7Wedge25D1K3G1C0
  | 4 => x7Wedge25D1K3G1C0
  | 5 => x7Wedge25D1K3G1C0
  | 6 => x7Wedge25D1K3G1C0
  | 7 => x7Wedge25D1K3G1C1
  | 8 => x7Wedge25D1K3G1C2
  | 9 => x7Wedge25D1K3G1C3
  | 10 => x7Wedge25D1K3G1C4
  | 11 => x7Wedge25D1K3G1C5
  | _ => .floor []

def x7Wedge25D1K4G1C0 : X7Evidence := .floor [(0, (50625 / 255728)), (2, (153 / 5812)), (4, (5047 / 23248)), (6, (6271 / 23248)), (10, (153 / 23248))]

def x7Wedge25D1K4G1C1 : X7Evidence := .floor [(0, (4065309 / 13881472)), (3, (11475 / 39436)), (4, (20311 / 157744)), (6, (20311 / 157744)), (10, (3825 / 157744))]

def x7Wedge25D1K4G1C2 : X7Evidence := .floor [(0, (4065309 / 13881472)), (3, (11475 / 39436)), (4, (20311 / 157744)), (6, (20311 / 157744)), (10, (3825 / 157744))]

def x7Wedge25D1K4G1C3 : X7Evidence := .floor [(0, (4065309 / 13881472)), (3, (11475 / 39436)), (4, (20311 / 157744)), (6, (20311 / 157744)), (10, (3825 / 157744))]

def x7Wedge25D1K4G1 : ℕ → X7Evidence
  | 0 => x7Wedge25D1K4G1C0
  | 1 => x7Wedge25D1K4G1C0
  | 2 => x7Wedge25D1K4G1C0
  | 3 => x7Wedge25D1K4G1C0
  | 4 => x7Wedge25D1K4G1C0
  | 5 => x7Wedge25D1K4G1C0
  | 6 => x7Wedge25D1K4G1C0
  | 7 => x7Wedge25D1K4G1C0
  | 8 => x7Wedge25D1K4G1C0
  | 9 => x7Wedge25D1K4G1C1
  | 10 => x7Wedge25D1K4G1C2
  | 11 => x7Wedge25D1K4G1C3
  | _ => .floor []

def x7Wedge25D1K5G1C0 : X7Evidence := .floor [(0, (8171527 / 748000)), (1, (90887 / 8500)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge25D1K5G1C1 : X7Evidence := .floor [(0, (8171527 / 748000)), (1, (90887 / 8500)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge25D1K5G1 : ℕ → X7Evidence
  | 0 => x7Wedge25D1K5G1C0
  | 1 => x7Wedge25D1K5G1C0
  | 2 => x7Wedge25D1K5G1C0
  | 3 => x7Wedge25D1K5G1C0
  | 4 => x7Wedge25D1K5G1C0
  | 5 => x7Wedge25D1K5G1C0
  | 6 => x7Wedge25D1K5G1C0
  | 7 => x7Wedge25D1K5G1C0
  | 8 => x7Wedge25D1K5G1C0
  | 9 => x7Wedge25D1K5G1C0
  | 10 => x7Wedge25D1K5G1C0
  | 11 => x7Wedge25D1K5G1C1
  | _ => .floor []

def x7Wedge25D2K1G2C0 : X7Evidence := .floor [(0, (1667565 / 1496)), (1, (151569 / 136)), (2, (1 / 2)), (6, (1 / 2)), (10, (1 / 4))]

def x7Wedge25D2K1G2C1 : X7Evidence := .floor [(0, (2905745 / 2992)), (1, (264137 / 272)), (2, (1 / 4)), (6, (1 / 2)), (11, (1 / 4))]

def x7Wedge25D2K1G2C2 : X7Evidence := .floor [(0, (309545 / 374)), (1, (14071 / 17)), (6, (1 / 2)), (12, (1 / 4))]

def x7Wedge25D2K1G2C3 : X7Evidence := .floor [(0, (99085 / 187)), (1, (18017 / 34)), (4, (1 / 10)), (6, (1 / 2)), (13, (1 / 5))]

def x7Wedge25D2K1G2C4 : X7Evidence := .floor [(0, (61960 / 187)), (1, (11267 / 34)), (4, (1 / 6)), (6, (1 / 2)), (14, (1 / 6))]

def x7Wedge25D2K1G2C5 : X7Evidence := .floor [(0, (248095 / 1309)), (1, (45119 / 238)), (4, (3 / 14)), (6, (1 / 2)), (15, (1 / 7))]

def x7Wedge25D2K1G2C6 : X7Evidence := .floor [(0, (91993945 / 264061952)), (3, (3353375 / 3574368)), (4, (3540049 / 14297472)), (15, (1 / 14)), (16, (1566191 / 28594944))]

def x7Wedge25D2K1G2C7 : X7Evidence := .floor [(0, (57462215 / 152508224)), (3, (157625 / 229374)), (4, (2753045 / 8257464)), (16, (1 / 16)), (17, (21469 / 1032183))]

def x7Wedge25D2K1G2C8 : X7Evidence := .floor [(0, (119071 / 299200)), (3, (1 / 2)), (4, (3839813 / 10125000)), (16, (97687 / 2250000)), (17, (21469 / 1265625))]

def x7Wedge25D2K1G2C9 : X7Evidence := .floor [(0, (119071 / 299200)), (3, (1 / 2)), (4, (3839813 / 10125000)), (16, (97687 / 2250000)), (17, (21469 / 1265625))]

def x7Wedge25D2K1G2 : ℕ → X7Evidence
  | 0 => x7Wedge25D2K1G2C0
  | 1 => x7Wedge25D2K1G2C0
  | 2 => x7Wedge25D2K1G2C0
  | 3 => x7Wedge25D2K1G2C1
  | 4 => x7Wedge25D2K1G2C2
  | 5 => x7Wedge25D2K1G2C3
  | 6 => x7Wedge25D2K1G2C4
  | 7 => x7Wedge25D2K1G2C5
  | 8 => x7Wedge25D2K1G2C6
  | 9 => x7Wedge25D2K1G2C7
  | 10 => x7Wedge25D2K1G2C8
  | 11 => x7Wedge25D2K1G2C9
  | _ => .floor []

def x7Wedge25D2K1G1C0 : X7Evidence := .floor [(0, (1667565 / 1496)), (1, (151569 / 136)), (2, (1 / 2)), (6, (1 / 2)), (10, (1 / 4))]

def x7Wedge25D2K1G1C1 : X7Evidence := .floor [(0, (309545 / 374)), (1, (14071 / 17)), (6, (1 / 2)), (11, (1 / 4))]

def x7Wedge25D2K1G1C2 : X7Evidence := .floor [(0, (61960 / 187)), (1, (11267 / 34)), (4, (1 / 6)), (6, (1 / 2)), (12, (1 / 6))]

def x7Wedge25D2K1G1C3 : X7Evidence := .floor [(0, (62215 / 748)), (1, (5659 / 68)), (4, (1 / 4)), (6, (1 / 2)), (13, (1 / 8))]

def x7Wedge25D2K1G1C4 : X7Evidence := .shell [(0, (5867699 / 54400)), (1, (728009 / 6800)), (3, (7 / 4))] [[(1, (71329 / 598400)), (3, (1 / 4))], [(0, (56735721 / 18688912)), (3, (53550 / 106187)), (4, (1910453 / 424748)), (5, (636209 / 424748)), (7, (1487531 / 212374))], [(1, (267169 / 119680)), (3, (5 / 4)), (5, 1), (6, 1)], [(1, (10125 / 24886)), (2, (612 / 12443)), (4, (262527 / 49772)), (5, (212755 / 49772)), (7, (36105 / 24886))]]

def x7Wedge25D2K1G1C5 : X7Evidence := .floor [(0, (119071 / 299200)), (3, (1 / 2)), (4, (3839813 / 10125000)), (13, (210187 / 4050000)), (14, (21469 / 2531250))]

def x7Wedge25D2K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge25D2K1G1C0
  | 1 => x7Wedge25D2K1G1C0
  | 2 => x7Wedge25D2K1G1C0
  | 3 => x7Wedge25D2K1G1C1
  | 4 => x7Wedge25D2K1G1C1
  | 5 => x7Wedge25D2K1G1C2
  | 6 => x7Wedge25D2K1G1C2
  | 7 => x7Wedge25D2K1G1C3
  | 8 => x7Wedge25D2K1G1C3
  | 9 => x7Wedge25D2K1G1C4
  | 10 => x7Wedge25D2K1G1C4
  | 11 => x7Wedge25D2K1G1C5
  | _ => .floor []

def x7Wedge25D2K2G2C0 : X7Evidence := .floor [(0, (253125 / 1241614)), (4, (27989 / 112874)), (6, (28295 / 112874)), (10, (153 / 225748))]

def x7Wedge25D2K2G2C1 : X7Evidence := .floor [(0, (30191373 / 148268384)), (3, (3825 / 4633387)), (4, (4587487 / 18533548)), (6, (4648687 / 18533548)), (11, (3825 / 4633387))]

def x7Wedge25D2K2G2C2 : X7Evidence := .floor [(0, (129605103 / 637661024)), (3, (225 / 106561)), (4, (105211 / 426244)), (6, (107011 / 426244)), (12, (225 / 213122))]

def x7Wedge25D2K2G2C3 : X7Evidence := .floor [(0, (186315309 / 919691872)), (3, (11475 / 2612761)), (4, (2566861 / 10451044)), (6, (2628061 / 10451044)), (13, (3825 / 2612761))]

def x7Wedge25D2K2G2C4 : X7Evidence := .floor [(0, (28355103 / 141015424)), (3, (3825 / 400612)), (4, (389137 / 1602448)), (6, (404437 / 1602448)), (14, (3825 / 1602448))]

def x7Wedge25D2K2G2C5 : X7Evidence := .floor [(0, (4055103 / 18265984)), (3, (3825 / 51892)), (4, (49597 / 207568)), (6, (46537 / 207568)), (14, (765 / 207568))]

def x7Wedge25D2K2G2C6 : X7Evidence := .floor [(0, (4055103 / 18265984)), (3, (3825 / 51892)), (4, (49597 / 207568)), (6, (46537 / 207568)), (14, (765 / 207568))]

def x7Wedge25D2K2G2C7 : X7Evidence := .floor [(0, (4055103 / 18265984)), (3, (3825 / 51892)), (4, (49597 / 207568)), (6, (46537 / 207568)), (14, (765 / 207568))]

def x7Wedge25D2K2G2 : ℕ → X7Evidence
  | 0 => x7Wedge25D2K2G2C0
  | 1 => x7Wedge25D2K2G2C0
  | 2 => x7Wedge25D2K2G2C0
  | 3 => x7Wedge25D2K2G2C0
  | 4 => x7Wedge25D2K2G2C0
  | 5 => x7Wedge25D2K2G2C1
  | 6 => x7Wedge25D2K2G2C2
  | 7 => x7Wedge25D2K2G2C3
  | 8 => x7Wedge25D2K2G2C4
  | 9 => x7Wedge25D2K2G2C5
  | 10 => x7Wedge25D2K2G2C6
  | 11 => x7Wedge25D2K2G2C7
  | _ => .floor []

def x7Wedge25D2K2G1C0 : X7Evidence := .floor [(0, (253125 / 1241614)), (4, (27989 / 112874)), (6, (28295 / 112874)), (10, (153 / 225748))]

def x7Wedge25D2K2G1C1 : X7Evidence := .floor [(0, (129605103 / 637661024)), (3, (225 / 106561)), (4, (105211 / 426244)), (6, (107011 / 426244)), (11, (225 / 213122))]

def x7Wedge25D2K2G1C2 : X7Evidence := .floor [(0, (28355103 / 141015424)), (3, (3825 / 400612)), (4, (389137 / 1602448)), (6, (404437 / 1602448)), (12, (3825 / 1602448))]

def x7Wedge25D2K2G1C3 : X7Evidence := .floor [(0, (4055103 / 18265984)), (3, (3825 / 51892)), (4, (49597 / 207568)), (6, (46537 / 207568)), (12, (765 / 207568))]

def x7Wedge25D2K2G1C4 : X7Evidence := .floor [(0, (4055103 / 18265984)), (3, (3825 / 51892)), (4, (49597 / 207568)), (6, (46537 / 207568)), (12, (765 / 207568))]

def x7Wedge25D2K2G1 : ℕ → X7Evidence
  | 0 => x7Wedge25D2K2G1C0
  | 1 => x7Wedge25D2K2G1C0
  | 2 => x7Wedge25D2K2G1C0
  | 3 => x7Wedge25D2K2G1C0
  | 4 => x7Wedge25D2K2G1C0
  | 5 => x7Wedge25D2K2G1C1
  | 6 => x7Wedge25D2K2G1C1
  | 7 => x7Wedge25D2K2G1C2
  | 8 => x7Wedge25D2K2G1C2
  | 9 => x7Wedge25D2K2G1C3
  | 10 => x7Wedge25D2K2G1C3
  | 11 => x7Wedge25D2K2G1C4
  | _ => .floor []

def x7Wedge25D3K1G3C0 : X7Evidence := .floor [(0, (432445 / 561)), (1, (39307 / 51)), (6, (1 / 3)), (10, (1 / 6))]

def x7Wedge25D3K1G3C1 : X7Evidence := .floor [(0, (246820 / 561)), (1, (22432 / 51)), (4, (1 / 9)), (6, (1 / 3)), (11, (1 / 9))]

def x7Wedge25D3K1G3C2 : X7Evidence := .floor [(0, (308015 / 1122)), (1, (27989 / 102)), (4, (1 / 6)), (6, (1 / 3)), (12, (1 / 12))]

def x7Wedge25D3K1G3C3 : X7Evidence := .floor [(0, (98320 / 561)), (1, (8932 / 51)), (4, (1 / 5)), (6, (1 / 3)), (13, (1 / 15))]

def x7Wedge25D3K1G3C4 : X7Evidence := .floor [(0, (61195 / 561)), (1, (5557 / 51)), (4, (2 / 9)), (6, (1 / 3)), (14, (1 / 18))]

def x7Wedge25D3K1G3C5 : X7Evidence := .floor [(0, (242740 / 3927)), (1, (22024 / 357)), (4, (5 / 21)), (6, (1 / 3)), (15, (1 / 21))]

def x7Wedge25D3K1G3C6 : X7Evidence := .floor [(0, (23880205 / 66015488)), (3, (732875 / 893592)), (4, (713893 / 3574368)), (15, (1 / 21)), (16, (137147 / 7148736))]

def x7Wedge25D3K1G3C7 : X7Evidence := .floor [(0, (28357 / 74800)), (3, (2 / 3)), (4, (622271 / 2531250)), (15, (21083 / 1265625)), (16, (137147 / 5062500))]

def x7Wedge25D3K1G3C8 : X7Evidence := .floor [(0, (28357 / 74800)), (3, (2 / 3)), (4, (622271 / 2531250)), (15, (21083 / 1265625)), (16, (137147 / 5062500))]

def x7Wedge25D3K1G3C9 : X7Evidence := .floor [(0, (28357 / 74800)), (3, (2 / 3)), (4, (622271 / 2531250)), (15, (21083 / 1265625)), (16, (137147 / 5062500))]

def x7Wedge25D3K1G3 : ℕ → X7Evidence
  | 0 => x7Wedge25D3K1G3C0
  | 1 => x7Wedge25D3K1G3C0
  | 2 => x7Wedge25D3K1G3C0
  | 3 => x7Wedge25D3K1G3C1
  | 4 => x7Wedge25D3K1G3C2
  | 5 => x7Wedge25D3K1G3C3
  | 6 => x7Wedge25D3K1G3C4
  | 7 => x7Wedge25D3K1G3C5
  | 8 => x7Wedge25D3K1G3C6
  | 9 => x7Wedge25D3K1G3C7
  | 10 => x7Wedge25D3K1G3C8
  | 11 => x7Wedge25D3K1G3C9
  | _ => .floor []

def x7Wedge25D3K1G1C0 : X7Evidence := .floor [(0, (246820 / 561)), (1, (22432 / 51)), (4, (1 / 9)), (6, (1 / 3)), (10, (1 / 9))]

def x7Wedge25D3K1G1C1 : X7Evidence := .floor [(0, (61195 / 561)), (1, (5557 / 51)), (4, (2 / 9)), (6, (1 / 3)), (11, (1 / 18))]

def x7Wedge25D3K1G1C2 : X7Evidence := .floor [(0, (100063 / 841038)), (3, (6800 / 344061)), (4, (789209 / 3096549)), (6, (1 / 3)), (12, (121487 / 3096549))]

def x7Wedge25D3K1G1C3 : X7Evidence := .floor [(0, (6904347 / 28631768)), (3, (39100 / 976083)), (4, (2685275 / 8784747)), (6, (67958 / 325361)), (12, (121487 / 8784747))]

def x7Wedge25D3K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge25D3K1G1C0
  | 1 => x7Wedge25D3K1G1C0
  | 2 => x7Wedge25D3K1G1C0
  | 3 => x7Wedge25D3K1G1C0
  | 4 => x7Wedge25D3K1G1C1
  | 5 => x7Wedge25D3K1G1C1
  | 6 => x7Wedge25D3K1G1C1
  | 7 => x7Wedge25D3K1G1C2
  | 8 => x7Wedge25D3K1G1C2
  | 9 => x7Wedge25D3K1G1C2
  | 10 => x7Wedge25D3K1G1C3
  | 11 => x7Wedge25D3K1G1C3
  | _ => .floor []

def x7Wedge25D4K1G4C0 : X7Evidence := .floor [(0, (189477 / 926816)), (3, (425 / 450243)), (4, (448543 / 1800972)), (6, (1 / 4)), (10, (425 / 900486))]

def x7Wedge25D4K1G4C1 : X7Evidence := .floor [(0, (6300189 / 30828512)), (3, (425 / 262743)), (4, (784829 / 3152916)), (6, (1 / 4)), (11, (425 / 788229))]

def x7Wedge25D4K1G4C2 : X7Evidence := .floor [(0, (40911 / 200288)), (3, (425 / 168993)), (4, (168143 / 675972)), (6, (1 / 4)), (12, (425 / 675972))]

def x7Wedge25D4K1G4C3 : X7Evidence := .floor [(0, (900063 / 4409504)), (3, (425 / 112743)), (4, (112063 / 450972)), (6, (1 / 4)), (13, (85 / 112743))]

def x7Wedge25D4K1G4C4 : X7Evidence := .floor [(0, (1800189 / 8828512)), (3, (425 / 75243)), (4, (224029 / 902916)), (6, (1 / 4)), (14, (425 / 451458))]

def x7Wedge25D4K1G4C5 : X7Evidence := .floor [(0, (900147 / 4422176)), (3, (175 / 19953)), (4, (19753 / 79812)), (6, (1 / 4)), (15, (25 / 19953))]

def x7Wedge25D4K1G4C6 : X7Evidence := .floor [(0, (194568515 / 528123904)), (3, (5441125 / 7148736)), (4, (5026667 / 28594944)), (15, (1 / 28)), (16, (79573 / 57189888))]

def x7Wedge25D4K1G4C7 : X7Evidence := .floor [(0, (221213 / 598400)), (3, (3 / 4)), (4, (3627439 / 20250000)), (15, (42359 / 1265625)), (16, (79573 / 40500000))]

def x7Wedge25D4K1G4C8 : X7Evidence := .floor [(0, (221213 / 598400)), (3, (3 / 4)), (4, (3627439 / 20250000)), (15, (42359 / 1265625)), (16, (79573 / 40500000))]

def x7Wedge25D4K1G4C9 : X7Evidence := .floor [(0, (221213 / 598400)), (3, (3 / 4)), (4, (3627439 / 20250000)), (15, (42359 / 1265625)), (16, (79573 / 40500000))]

def x7Wedge25D4K1G4 : ℕ → X7Evidence
  | 0 => x7Wedge25D4K1G4C0
  | 1 => x7Wedge25D4K1G4C0
  | 2 => x7Wedge25D4K1G4C0
  | 3 => x7Wedge25D4K1G4C1
  | 4 => x7Wedge25D4K1G4C2
  | 5 => x7Wedge25D4K1G4C3
  | 6 => x7Wedge25D4K1G4C4
  | 7 => x7Wedge25D4K1G4C5
  | 8 => x7Wedge25D4K1G4C6
  | 9 => x7Wedge25D4K1G4C7
  | 10 => x7Wedge25D4K1G4C8
  | 11 => x7Wedge25D4K1G4C9
  | _ => .floor []

def x7Wedge25D4K1G1C0 : X7Evidence := .floor [(0, (40911 / 200288)), (3, (425 / 168993)), (4, (168143 / 675972)), (6, (1 / 4)), (10, (425 / 675972))]

def x7Wedge25D4K1G1C1 : X7Evidence := .floor [(0, (225063 / 1109504)), (3, (425 / 28368)), (4, (27943 / 113472)), (6, (1 / 4)), (11, (425 / 226944))]

def x7Wedge25D4K1G1C2 : X7Evidence := .floor [(0, (14190309 / 65027072)), (3, (11475 / 184736)), (4, (180911 / 738944)), (6, (42359 / 184736)), (11, (3825 / 1477888))]

def x7Wedge25D4K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge25D4K1G1C0
  | 1 => x7Wedge25D4K1G1C0
  | 2 => x7Wedge25D4K1G1C0
  | 3 => x7Wedge25D4K1G1C0
  | 4 => x7Wedge25D4K1G1C0
  | 5 => x7Wedge25D4K1G1C1
  | 6 => x7Wedge25D4K1G1C1
  | 7 => x7Wedge25D4K1G1C1
  | 8 => x7Wedge25D4K1G1C1
  | 9 => x7Wedge25D4K1G1C2
  | 10 => x7Wedge25D4K1G1C2
  | 11 => x7Wedge25D4K1G1C2
  | _ => .floor []

def x7Wedge25D4K1G2C0 : X7Evidence := .floor [(0, (189477 / 926816)), (3, (425 / 450243)), (4, (448543 / 1800972)), (6, (1 / 4)), (10, (425 / 900486))]

def x7Wedge25D4K1G2C1 : X7Evidence := .floor [(0, (40911 / 200288)), (3, (425 / 168993)), (4, (168143 / 675972)), (6, (1 / 4)), (11, (425 / 675972))]

def x7Wedge25D4K1G2C2 : X7Evidence := .floor [(0, (1800189 / 8828512)), (3, (425 / 75243)), (4, (224029 / 902916)), (6, (1 / 4)), (12, (425 / 451458))]

def x7Wedge25D4K1G2C3 : X7Evidence := .floor [(0, (225063 / 1109504)), (3, (425 / 28368)), (4, (27943 / 113472)), (6, (1 / 4)), (13, (425 / 226944))]

def x7Wedge25D4K1G2C4 : X7Evidence := .floor [(0, (14190309 / 65027072)), (3, (11475 / 184736)), (4, (180911 / 738944)), (6, (42359 / 184736)), (13, (3825 / 1477888))]

def x7Wedge25D4K1G2C5 : X7Evidence := .floor [(0, (14190309 / 65027072)), (3, (11475 / 184736)), (4, (180911 / 738944)), (6, (42359 / 184736)), (13, (3825 / 1477888))]

def x7Wedge25D4K1G2 : ℕ → X7Evidence
  | 0 => x7Wedge25D4K1G2C0
  | 1 => x7Wedge25D4K1G2C0
  | 2 => x7Wedge25D4K1G2C0
  | 3 => x7Wedge25D4K1G2C1
  | 4 => x7Wedge25D4K1G2C1
  | 5 => x7Wedge25D4K1G2C2
  | 6 => x7Wedge25D4K1G2C2
  | 7 => x7Wedge25D4K1G2C3
  | 8 => x7Wedge25D4K1G2C3
  | 9 => x7Wedge25D4K1G2C4
  | 10 => x7Wedge25D4K1G2C4
  | 11 => x7Wedge25D4K1G2C5
  | _ => .floor []

def x7Wedge25D5K1G5C0 : X7Evidence := .floor [(0, (8171527 / 748000)), (1, (90887 / 8500)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge25D5K1G5C1 : X7Evidence := .floor [(0, (8171527 / 748000)), (1, (90887 / 8500)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge25D5K1G5C2 : X7Evidence := .floor [(0, (8171527 / 748000)), (1, (90887 / 8500)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge25D5K1G5C3 : X7Evidence := .floor [(0, (8171527 / 748000)), (1, (90887 / 8500)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge25D5K1G5C4 : X7Evidence := .floor [(0, (8171527 / 748000)), (1, (90887 / 8500)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge25D5K1G5C5 : X7Evidence := .floor [(0, (8171527 / 748000)), (1, (90887 / 8500)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge25D5K1G5C6 : X7Evidence := .floor [(0, (8171527 / 748000)), (1, (90887 / 8500)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge25D5K1G5C7 : X7Evidence := .floor [(0, (8171527 / 748000)), (1, (90887 / 8500)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge25D5K1G5C8 : X7Evidence := .floor [(0, (8171527 / 748000)), (1, (90887 / 8500)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge25D5K1G5C9 : X7Evidence := .floor [(0, (8171527 / 748000)), (1, (90887 / 8500)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge25D5K1G5 : ℕ → X7Evidence
  | 0 => x7Wedge25D5K1G5C0
  | 1 => x7Wedge25D5K1G5C0
  | 2 => x7Wedge25D5K1G5C0
  | 3 => x7Wedge25D5K1G5C1
  | 4 => x7Wedge25D5K1G5C2
  | 5 => x7Wedge25D5K1G5C3
  | 6 => x7Wedge25D5K1G5C4
  | 7 => x7Wedge25D5K1G5C5
  | 8 => x7Wedge25D5K1G5C6
  | 9 => x7Wedge25D5K1G5C7
  | 10 => x7Wedge25D5K1G5C8
  | 11 => x7Wedge25D5K1G5C9
  | _ => .floor []

def x7Wedge25D5K1G1C0 : X7Evidence := .floor [(0, (8171527 / 748000)), (1, (90887 / 8500)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge25D5K1G1C1 : X7Evidence := .floor [(0, (8171527 / 748000)), (1, (90887 / 8500)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge25D5K1G1C2 : X7Evidence := .floor [(0, (8171527 / 748000)), (1, (90887 / 8500)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge25D5K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge25D5K1G1C0
  | 1 => x7Wedge25D5K1G1C0
  | 2 => x7Wedge25D5K1G1C0
  | 3 => x7Wedge25D5K1G1C0
  | 4 => x7Wedge25D5K1G1C0
  | 5 => x7Wedge25D5K1G1C0
  | 6 => x7Wedge25D5K1G1C1
  | 7 => x7Wedge25D5K1G1C1
  | 8 => x7Wedge25D5K1G1C1
  | 9 => x7Wedge25D5K1G1C1
  | 10 => x7Wedge25D5K1G1C1
  | 11 => x7Wedge25D5K1G1C2
  | _ => .floor []

def x7Wedge25Cases : X7Type → ℕ → X7Evidence
  | ⟨1, 1, 0⟩ => x7Wedge25D1K1G1
  | ⟨1, 2, 0⟩ => x7Wedge25D1K2G1
  | ⟨1, 3, 0⟩ => x7Wedge25D1K3G1
  | ⟨1, 4, 0⟩ => x7Wedge25D1K4G1
  | ⟨1, 5, 0⟩ => x7Wedge25D1K5G1
  | ⟨2, 1, 0⟩ => x7Wedge25D2K1G2
  | ⟨2, 1, 1⟩ => x7Wedge25D2K1G1
  | ⟨2, 2, 0⟩ => x7Wedge25D2K2G2
  | ⟨2, 2, 1⟩ => x7Wedge25D2K2G1
  | ⟨3, 1, 0⟩ => x7Wedge25D3K1G3
  | ⟨3, 1, 1⟩ => x7Wedge25D3K1G1
  | ⟨3, 1, 2⟩ => x7Wedge25D3K1G1
  | ⟨4, 1, 0⟩ => x7Wedge25D4K1G4
  | ⟨4, 1, 1⟩ => x7Wedge25D4K1G1
  | ⟨4, 1, 2⟩ => x7Wedge25D4K1G2
  | ⟨4, 1, 3⟩ => x7Wedge25D4K1G1
  | ⟨5, 1, 0⟩ => x7Wedge25D5K1G5
  | ⟨5, 1, 1⟩ => x7Wedge25D5K1G1
  | ⟨5, 1, 2⟩ => x7Wedge25D5K1G1
  | ⟨5, 1, 3⟩ => x7Wedge25D5K1G1
  | ⟨5, 1, 4⟩ => x7Wedge25D5K1G1
  | _ => fun _ => .floor []

theorem x7Wedge25Cases_ok : ∀ ty ∈ x7Types, ∀ q ≤ 11,
    (x7Wedge25Cases ty q).ok x7Wedge25Cell ty q = true := by
  intro ty hty q hq
  simp only [x7Types, List.mem_cons, List.not_mem_nil, or_false] at hty
  rcases hty with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> interval_cases q <;> decide +kernel

def x7Wedge25Strip : X7Strip x7Types := ⟨x7Wedge25Cell, x7Wedge25Cases, x7Wedge25Cases_ok⟩

end Erdos361.Certificates.Row24Signed
