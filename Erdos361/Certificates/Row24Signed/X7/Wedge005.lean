module

public import Erdos361.Certificates.Row24Signed.X7Checker
import Mathlib.Tactic.IntervalCases

/-! # Donor cuts for the lower packing wedge -/

@[expose] public section

namespace Erdos361.Certificates.Row24Signed

def x7Wedge5Cell : Cell := ⟨(1483 / 3375), (44507 / 101250), (18 / 77), (-24 / 77), (-3277847 / 17000000), (8991 / 13600), 0⟩

def x7Wedge5D1K1G1C0 : X7Evidence := .floor [(0, (2828745 / 1309)), (1, (404325 / 187)), (2, 2), (6, 1), (10, (1 / 2))]

def x7Wedge5D1K1G1C1 : X7Evidence := .floor [(0, (2451579 / 1309)), (1, (350415 / 187)), (2, (3 / 2)), (6, 1), (11, (1 / 2))]

def x7Wedge5D1K1G1C2 : X7Evidence := .floor [(0, (188583 / 119)), (1, (26955 / 17)), (2, 1), (6, 1), (12, (1 / 2))]

def x7Wedge5D1K1G1C3 : X7Evidence := .floor [(0, (1697247 / 1309)), (1, (242595 / 187)), (2, (1 / 2)), (6, 1), (13, (1 / 2))]

def x7Wedge5D1K1G1C4 : X7Evidence := .floor [(0, (188583 / 187)), (1, (188685 / 187)), (6, 1), (14, (1 / 2))]

def x7Wedge5D1K1G1C5 : X7Evidence := .floor [(0, (763206 / 1309)), (1, (763920 / 1309)), (4, (1 / 7)), (6, 1), (15, (3 / 7))]

def x7Wedge5D1K1G1C6 : X7Evidence := .floor [(1, (79987 / 215866)), (3, (21180400 / 16970877)), (4, (6826955 / 16970877)), (15, (1 / 7)), (16, (2647550 / 16970877))]

def x7Wedge5D1K1G1C7 : X7Evidence := .floor [(1, (6180133 / 17935544)), (3, (1434700 / 1186911)), (4, (20568997 / 42728796)), (16, (1 / 8)), (17, (1434700 / 10682199))]

def x7Wedge5D1K1G1C8 : X7Evidence := .floor [(1, (1009 / 4862)), (3, (11600 / 11583)), (4, (6689 / 11583)), (17, (1 / 9)), (18, (1160 / 11583))]

def x7Wedge5D1K1G1C9 : X7Evidence := .floor [(0, (5 / 11)), (4, (5809 / 7425)), (17, (131 / 1485)), (18, (17 / 825))]

def x7Wedge5D1K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge5D1K1G1C0
  | 1 => x7Wedge5D1K1G1C0
  | 2 => x7Wedge5D1K1G1C0
  | 3 => x7Wedge5D1K1G1C1
  | 4 => x7Wedge5D1K1G1C2
  | 5 => x7Wedge5D1K1G1C3
  | 6 => x7Wedge5D1K1G1C4
  | 7 => x7Wedge5D1K1G1C5
  | 8 => x7Wedge5D1K1G1C6
  | 9 => x7Wedge5D1K1G1C7
  | 10 => x7Wedge5D1K1G1C8
  | 11 => x7Wedge5D1K1G1C9
  | _ => .floor []

def x7Wedge5D1K2G1C0 : X7Evidence := .floor [(1, (151875 / 397201)), (2, 1), (4, (168548 / 397201)), (6, (208618 / 397201)), (10, (20035 / 794402))]

def x7Wedge5D1K2G1C1 : X7Evidence := .floor [(0, (1476862 / 3927)), (1, (70415 / 187)), (2, (5 / 6)), (6, (2 / 3)), (11, (1 / 6))]

def x7Wedge5D1K2G1C2 : X7Evidence := .floor [(0, (64688 / 231)), (1, (3085 / 11)), (2, (2 / 3)), (6, (2 / 3)), (12, (1 / 6))]

def x7Wedge5D1K2G1C3 : X7Evidence := .floor [(0, (722530 / 3927)), (1, (34475 / 187)), (2, (1 / 2)), (6, (2 / 3)), (13, (1 / 6))]

def x7Wedge5D1K2G1C4 : X7Evidence := .floor [(0, (345364 / 3927)), (1, (16505 / 187)), (2, (1 / 3)), (6, (2 / 3)), (14, (1 / 6))]

def x7Wedge5D1K2G1C5 : X7Evidence := .floor [(1, (205879 / 2324597)), (3, (827200 / 1006911)), (4, (2108962 / 18460035)), (14, (8702777 / 110760210)), (15, (2769667 / 55380105))]

def x7Wedge5D1K2G1C6 : X7Evidence := .floor [(0, (28337360 / 168734027)), (3, (116180000 / 267989337)), (4, (26850221 / 89329779)), (14, (17045359 / 535978674)), (15, (1327427 / 38284191))]

def x7Wedge5D1K2G1C7 : X7Evidence := .floor [(0, (28337360 / 168734027)), (3, (116180000 / 267989337)), (4, (26850221 / 89329779)), (14, (17045359 / 535978674)), (15, (1327427 / 38284191))]

def x7Wedge5D1K2G1 : ℕ → X7Evidence
  | 0 => x7Wedge5D1K2G1C0
  | 1 => x7Wedge5D1K2G1C0
  | 2 => x7Wedge5D1K2G1C0
  | 3 => x7Wedge5D1K2G1C0
  | 4 => x7Wedge5D1K2G1C0
  | 5 => x7Wedge5D1K2G1C1
  | 6 => x7Wedge5D1K2G1C2
  | 7 => x7Wedge5D1K2G1C3
  | 8 => x7Wedge5D1K2G1C4
  | 9 => x7Wedge5D1K2G1C5
  | 10 => x7Wedge5D1K2G1C6
  | 11 => x7Wedge5D1K2G1C7
  | _ => .floor []

def x7Wedge5D1K3G1C0 : X7Evidence := .floor [(1, (16875 / 612709)), (2, (225190 / 612709)), (4, (162329 / 612709)), (6, (225190 / 612709)), (10, (62861 / 3676254))]

def x7Wedge5D1K3G1C1 : X7Evidence := .floor [(1, (16875 / 424126)), (2, (911113 / 2544756)), (4, (49734 / 212063)), (6, (162329 / 424126)), (11, (62861 / 2544756))]

def x7Wedge5D1K3G1C2 : X7Evidence := .floor [(1, (16875 / 235543)), (2, (1 / 3)), (4, (36607 / 235543)), (6, (99468 / 235543)), (12, (62861 / 1413258))]

def x7Wedge5D1K3G1C3 : X7Evidence := .floor [(0, (260 / 2994057)), (3, (29420000 / 42797403)), (4, (2707 / 42797403)), (12, (5349337 / 85594806)), (13, (297035 / 14265801))]

def x7Wedge5D1K3G1C4 : X7Evidence := .floor [(0, (2147245 / 25078009)), (3, (66680000 / 119489337)), (4, (13870663 / 119489337)), (12, (5598674 / 119489337)), (13, (297035 / 39829779))]

def x7Wedge5D1K3G1C5 : X7Evidence := .floor [(0, (2147245 / 25078009)), (3, (66680000 / 119489337)), (4, (13870663 / 119489337)), (12, (5598674 / 119489337)), (13, (297035 / 39829779))]

def x7Wedge5D1K3G1 : ℕ → X7Evidence
  | 0 => x7Wedge5D1K3G1C0
  | 1 => x7Wedge5D1K3G1C0
  | 2 => x7Wedge5D1K3G1C0
  | 3 => x7Wedge5D1K3G1C0
  | 4 => x7Wedge5D1K3G1C0
  | 5 => x7Wedge5D1K3G1C0
  | 6 => x7Wedge5D1K3G1C0
  | 7 => x7Wedge5D1K3G1C1
  | 8 => x7Wedge5D1K3G1C2
  | 9 => x7Wedge5D1K3G1C3
  | 10 => x7Wedge5D1K3G1C4
  | 11 => x7Wedge5D1K3G1C5
  | _ => .floor []

def x7Wedge5D1K4G1C0 : X7Evidence := .floor [(0, (3375 / 23912)), (2, (51 / 854)), (4, (599 / 3416)), (6, (1007 / 3416)), (10, (51 / 3416))]

def x7Wedge5D1K4G1C1 : X7Evidence := .floor [(0, (614439 / 7392044)), (3, (918000 / 1848011)), (4, (318011 / 7392044)), (6, (318011 / 7392044)), (10, (76500 / 1848011))]

def x7Wedge5D1K4G1C2 : X7Evidence := .floor [(0, (614439 / 7392044)), (3, (918000 / 1848011)), (4, (318011 / 7392044)), (6, (318011 / 7392044)), (10, (76500 / 1848011))]

def x7Wedge5D1K4G1C3 : X7Evidence := .floor [(0, (614439 / 7392044)), (3, (918000 / 1848011)), (4, (318011 / 7392044)), (6, (318011 / 7392044)), (10, (76500 / 1848011))]

def x7Wedge5D1K4G1 : ℕ → X7Evidence
  | 0 => x7Wedge5D1K4G1C0
  | 1 => x7Wedge5D1K4G1C0
  | 2 => x7Wedge5D1K4G1C0
  | 3 => x7Wedge5D1K4G1C0
  | 4 => x7Wedge5D1K4G1C0
  | 5 => x7Wedge5D1K4G1C0
  | 6 => x7Wedge5D1K4G1C0
  | 7 => x7Wedge5D1K4G1C0
  | 8 => x7Wedge5D1K4G1C0
  | 9 => x7Wedge5D1K4G1C1
  | 10 => x7Wedge5D1K4G1C2
  | 11 => x7Wedge5D1K4G1C3
  | _ => .floor []

def x7Wedge5D1K5G1C0 : X7Evidence := .floor [(0, (634751 / 74800)), (1, (6256011 / 748000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge5D1K5G1C1 : X7Evidence := .floor [(0, (634751 / 74800)), (1, (6256011 / 748000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge5D1K5G1 : ℕ → X7Evidence
  | 0 => x7Wedge5D1K5G1C0
  | 1 => x7Wedge5D1K5G1C0
  | 2 => x7Wedge5D1K5G1C0
  | 3 => x7Wedge5D1K5G1C0
  | 4 => x7Wedge5D1K5G1C0
  | 5 => x7Wedge5D1K5G1C0
  | 6 => x7Wedge5D1K5G1C0
  | 7 => x7Wedge5D1K5G1C0
  | 8 => x7Wedge5D1K5G1C0
  | 9 => x7Wedge5D1K5G1C0
  | 10 => x7Wedge5D1K5G1C0
  | 11 => x7Wedge5D1K5G1C1
  | _ => .floor []

def x7Wedge5D2K1G2C0 : X7Evidence := .floor [(0, (1461704 / 1309)), (1, (417705 / 374)), (2, (1 / 2)), (6, (1 / 2)), (10, (1 / 4))]

def x7Wedge5D2K1G2C1 : X7Evidence := .floor [(0, (1273121 / 1309)), (1, (363795 / 374)), (2, (1 / 4)), (6, (1 / 2)), (11, (1 / 4))]

def x7Wedge5D2K1G2C2 : X7Evidence := .floor [(0, (154934 / 187)), (1, (309885 / 374)), (6, (1 / 2)), (12, (1 / 4))]

def x7Wedge5D2K1G2C3 : X7Evidence := .floor [(0, (198493 / 374)), (1, (99255 / 187)), (4, (1 / 10)), (6, (1 / 2)), (13, (1 / 5))]

def x7Wedge5D2K1G2C4 : X7Evidence := .floor [(0, (124243 / 374)), (1, (62130 / 187)), (4, (1 / 6)), (6, (1 / 2)), (14, (1 / 6))]

def x7Wedge5D2K1G2C5 : X7Evidence := .floor [(0, (498451 / 2618)), (1, (249285 / 1309)), (4, (3 / 14)), (6, (1 / 2)), (15, (1 / 7))]

def x7Wedge5D2K1G2C6 : X7Evidence := .floor [(1, (265271 / 1726928)), (3, (15611650 / 16970877)), (4, (34235797 / 135767016)), (15, (1 / 14)), (16, (14252423 / 271534032))]

def x7Wedge5D2K1G2C7 : X7Evidence := .floor [(0, (11795 / 180849944)), (3, (2742500 / 3989337)), (4, (95746795 / 287232264)), (16, (1 / 16)), (17, (1495663 / 71808066))]

def x7Wedge5D2K1G2C8 : X7Evidence := .floor [(0, (37099 / 299200)), (3, (1 / 2)), (4, (112870663 / 297000000)), (16, (2629337 / 66000000)), (17, (1495663 / 74250000))]

def x7Wedge5D2K1G2C9 : X7Evidence := .floor [(0, (37099 / 299200)), (3, (1 / 2)), (4, (112870663 / 297000000)), (16, (2629337 / 66000000)), (17, (1495663 / 74250000))]

def x7Wedge5D2K1G2 : ℕ → X7Evidence
  | 0 => x7Wedge5D2K1G2C0
  | 1 => x7Wedge5D2K1G2C0
  | 2 => x7Wedge5D2K1G2C0
  | 3 => x7Wedge5D2K1G2C1
  | 4 => x7Wedge5D2K1G2C2
  | 5 => x7Wedge5D2K1G2C3
  | 6 => x7Wedge5D2K1G2C4
  | 7 => x7Wedge5D2K1G2C5
  | 8 => x7Wedge5D2K1G2C6
  | 9 => x7Wedge5D2K1G2C7
  | 10 => x7Wedge5D2K1G2C8
  | 11 => x7Wedge5D2K1G2C9
  | _ => .floor []

def x7Wedge5D2K1G1C0 : X7Evidence := .floor [(0, (1461704 / 1309)), (1, (417705 / 374)), (2, (1 / 2)), (6, (1 / 2)), (10, (1 / 4))]

def x7Wedge5D2K1G1C1 : X7Evidence := .floor [(0, (154934 / 187)), (1, (309885 / 374)), (6, (1 / 2)), (11, (1 / 4))]

def x7Wedge5D2K1G1C2 : X7Evidence := .floor [(0, (124243 / 374)), (1, (62130 / 187)), (4, (1 / 6)), (6, (1 / 2)), (12, (1 / 6))]

def x7Wedge5D2K1G1C3 : X7Evidence := .floor [(0, (62861 / 748)), (1, (62895 / 748)), (4, (1 / 4)), (6, (1 / 2)), (13, (1 / 8))]

def x7Wedge5D2K1G1C4 : X7Evidence := .floor [(1, (411949 / 661232)), (3, (320950 / 196911)), (4, (1173709 / 7876440)), (13, (1 / 16)), (14, (444989 / 3938220))]

def x7Wedge5D2K1G1C5 : X7Evidence := .floor [(0, (37099 / 299200)), (3, (1 / 2)), (4, (112870663 / 297000000)), (13, (5929337 / 118800000)), (14, (1495663 / 148500000))]

def x7Wedge5D2K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge5D2K1G1C0
  | 1 => x7Wedge5D2K1G1C0
  | 2 => x7Wedge5D2K1G1C0
  | 3 => x7Wedge5D2K1G1C1
  | 4 => x7Wedge5D2K1G1C1
  | 5 => x7Wedge5D2K1G1C2
  | 6 => x7Wedge5D2K1G1C2
  | 7 => x7Wedge5D2K1G1C3
  | 8 => x7Wedge5D2K1G1C3
  | 9 => x7Wedge5D2K1G1C4
  | 10 => x7Wedge5D2K1G1C4
  | 11 => x7Wedge5D2K1G1C5
  | _ => .floor []

def x7Wedge5D2K2G2C0 : X7Evidence := .floor [(0, (16875 / 83248)), (4, (20353 / 83248)), (6, (20965 / 83248)), (10, (153 / 83248))]

def x7Wedge5D2K2G2C1 : X7Evidence := .floor [(0, (110454813 / 549941348)), (3, (306000 / 137485337)), (4, (133813337 / 549941348)), (6, (138709337 / 549941348)), (11, (306000 / 137485337))]

def x7Wedge5D2K2G2C2 : X7Evidence := .floor [(0, (3904983 / 19722668)), (3, (306000 / 54237337)), (4, (52401337 / 216949348)), (6, (54849337 / 216949348)), (12, (153000 / 54237337))]

def x7Wedge5D2K2G2C3 : X7Evidence := .floor [(0, (61364439 / 317856044)), (3, (918000 / 79464011)), (4, (75792011 / 317856044)), (6, (80688011 / 317856044)), (13, (306000 / 79464011))]

def x7Wedge5D2K2G2C4 : X7Evidence := .floor [(0, (9204813 / 50453348)), (3, (18000 / 741961)), (4, (687961 / 2967844)), (6, (759961 / 2967844)), (14, (4500 / 741961))]

def x7Wedge5D2K2G2C5 : X7Evidence := .floor [(0, (1104813 / 7262948)), (3, (306000 / 1815737)), (4, (1632137 / 7262948)), (6, (198191 / 1037564)), (14, (15300 / 1815737))]

def x7Wedge5D2K2G2C6 : X7Evidence := .floor [(0, (1104813 / 7262948)), (3, (306000 / 1815737)), (4, (1632137 / 7262948)), (6, (198191 / 1037564)), (14, (15300 / 1815737))]

def x7Wedge5D2K2G2C7 : X7Evidence := .floor [(0, (1104813 / 7262948)), (3, (306000 / 1815737)), (4, (1632137 / 7262948)), (6, (198191 / 1037564)), (14, (15300 / 1815737))]

def x7Wedge5D2K2G2 : ℕ → X7Evidence
  | 0 => x7Wedge5D2K2G2C0
  | 1 => x7Wedge5D2K2G2C0
  | 2 => x7Wedge5D2K2G2C0
  | 3 => x7Wedge5D2K2G2C0
  | 4 => x7Wedge5D2K2G2C0
  | 5 => x7Wedge5D2K2G2C1
  | 6 => x7Wedge5D2K2G2C2
  | 7 => x7Wedge5D2K2G2C3
  | 8 => x7Wedge5D2K2G2C4
  | 9 => x7Wedge5D2K2G2C5
  | 10 => x7Wedge5D2K2G2C6
  | 11 => x7Wedge5D2K2G2C7
  | _ => .floor []

def x7Wedge5D2K2G1C0 : X7Evidence := .floor [(0, (16875 / 83248)), (4, (20353 / 83248)), (6, (20965 / 83248)), (10, (153 / 83248))]

def x7Wedge5D2K2G1C1 : X7Evidence := .floor [(0, (3904983 / 19722668)), (3, (306000 / 54237337)), (4, (52401337 / 216949348)), (6, (54849337 / 216949348)), (11, (153000 / 54237337))]

def x7Wedge5D2K2G1C2 : X7Evidence := .floor [(0, (9204813 / 50453348)), (3, (18000 / 741961)), (4, (687961 / 2967844)), (6, (759961 / 2967844)), (12, (4500 / 741961))]

def x7Wedge5D2K2G1C3 : X7Evidence := .floor [(0, (1104813 / 7262948)), (3, (306000 / 1815737)), (4, (1632137 / 7262948)), (6, (198191 / 1037564)), (12, (15300 / 1815737))]

def x7Wedge5D2K2G1C4 : X7Evidence := .floor [(0, (1104813 / 7262948)), (3, (306000 / 1815737)), (4, (1632137 / 7262948)), (6, (198191 / 1037564)), (12, (15300 / 1815737))]

def x7Wedge5D2K2G1 : ℕ → X7Evidence
  | 0 => x7Wedge5D2K2G1C0
  | 1 => x7Wedge5D2K2G1C0
  | 2 => x7Wedge5D2K2G1C0
  | 3 => x7Wedge5D2K2G1C0
  | 4 => x7Wedge5D2K2G1C0
  | 5 => x7Wedge5D2K2G1C1
  | 6 => x7Wedge5D2K2G1C1
  | 7 => x7Wedge5D2K2G1C2
  | 8 => x7Wedge5D2K2G1C2
  | 9 => x7Wedge5D2K2G1C3
  | 10 => x7Wedge5D2K2G1C3
  | 11 => x7Wedge5D2K2G1C4
  | _ => .floor []

def x7Wedge5D3K1G3C0 : X7Evidence := .floor [(0, (431153 / 561)), (1, (143695 / 187)), (6, (1 / 3)), (10, (1 / 6))]

def x7Wedge5D3K1G3C1 : X7Evidence := .floor [(0, (245528 / 561)), (1, (81820 / 187)), (4, (1 / 9)), (6, (1 / 3)), (11, (1 / 9))]

def x7Wedge5D3K1G3C2 : X7Evidence := .floor [(0, (305431 / 1122)), (1, (101765 / 374)), (4, (1 / 6)), (6, (1 / 3)), (12, (1 / 12))]

def x7Wedge5D3K1G3C3 : X7Evidence := .floor [(0, (97028 / 561)), (1, (32320 / 187)), (4, (1 / 5)), (6, (1 / 3)), (13, (1 / 15))]

def x7Wedge5D3K1G3C4 : X7Evidence := .floor [(0, (59903 / 561)), (1, (19945 / 187)), (4, (2 / 9)), (6, (1 / 3)), (14, (1 / 18))]

def x7Wedge5D3K1G3C5 : X7Evidence := .floor [(0, (233696 / 3927)), (1, (77740 / 1309)), (4, (5 / 21)), (6, (1 / 3)), (15, (1 / 21))]

def x7Wedge5D3K1G3C6 : X7Evidence := .floor [(1, (35099 / 431732)), (3, (13755400 / 16970877)), (4, (6860629 / 33941754)), (15, (1 / 21)), (16, (1220741 / 67883508))]

def x7Wedge5D3K1G3C7 : X7Evidence := .floor [(0, (1033 / 74800)), (3, (2 / 3)), (4, (18260221 / 74250000)), (15, (302279 / 18562500)), (16, (4071547 / 148500000))]

def x7Wedge5D3K1G3C8 : X7Evidence := .floor [(0, (1033 / 74800)), (3, (2 / 3)), (4, (18260221 / 74250000)), (15, (302279 / 18562500)), (16, (4071547 / 148500000))]

def x7Wedge5D3K1G3C9 : X7Evidence := .floor [(0, (1033 / 74800)), (3, (2 / 3)), (4, (18260221 / 74250000)), (15, (302279 / 18562500)), (16, (4071547 / 148500000))]

def x7Wedge5D3K1G3 : ℕ → X7Evidence
  | 0 => x7Wedge5D3K1G3C0
  | 1 => x7Wedge5D3K1G3C0
  | 2 => x7Wedge5D3K1G3C0
  | 3 => x7Wedge5D3K1G3C1
  | 4 => x7Wedge5D3K1G3C2
  | 5 => x7Wedge5D3K1G3C3
  | 6 => x7Wedge5D3K1G3C4
  | 7 => x7Wedge5D3K1G3C5
  | 8 => x7Wedge5D3K1G3C6
  | 9 => x7Wedge5D3K1G3C7
  | 10 => x7Wedge5D3K1G3C8
  | 11 => x7Wedge5D3K1G3C9
  | _ => .floor []

def x7Wedge5D3K1G1C0 : X7Evidence := .floor [(0, (245528 / 561)), (1, (81820 / 187)), (4, (1 / 9)), (6, (1 / 3)), (10, (1 / 9))]

def x7Wedge5D3K1G1C1 : X7Evidence := .floor [(0, (59903 / 561)), (1, (19945 / 187)), (4, (2 / 9)), (6, (1 / 3)), (11, (1 / 18))]

def x7Wedge5D3K1G1C2 : X7Evidence := .floor [(0, (363676 / 3989337)), (3, (544000 / 11968011)), (4, (26837359 / 107712099)), (6, (1 / 3)), (12, (4533337 / 107712099))]

def x7Wedge5D3K1G1C3 : X7Evidence := .floor [(0, (2091137 / 10472011)), (3, (3128000 / 31416033)), (4, (85181425 / 282744297)), (6, (1979558 / 10472011)), (12, (4533337 / 282744297))]

def x7Wedge5D3K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge5D3K1G1C0
  | 1 => x7Wedge5D3K1G1C0
  | 2 => x7Wedge5D3K1G1C0
  | 3 => x7Wedge5D3K1G1C0
  | 4 => x7Wedge5D3K1G1C1
  | 5 => x7Wedge5D3K1G1C1
  | 6 => x7Wedge5D3K1G1C1
  | 7 => x7Wedge5D3K1G1C2
  | 8 => x7Wedge5D3K1G1C2
  | 9 => x7Wedge5D3K1G1C2
  | 10 => x7Wedge5D3K1G1C3
  | 11 => x7Wedge5D3K1G1C3
  | _ => .floor []

def x7Wedge5D4K1G4C0 : X7Evidence := .floor [(0, (1196973 / 5900708)), (3, (34000 / 13276593)), (4, (13140593 / 53106372)), (6, (1 / 4)), (10, (17000 / 13276593))]

def x7Wedge5D4K1G4C1 : X7Evidence := .floor [(0, (6272757 / 31106372)), (3, (34000 / 7776593)), (4, (23057779 / 93319116)), (6, (1 / 4)), (11, (34000 / 23329779))]

def x7Wedge5D4K1G4C2 : X7Evidence := .floor [(0, (1340919 / 6702124)), (3, (34000 / 5026593)), (4, (4958593 / 20106372)), (6, (1 / 4)), (12, (8500 / 5026593))]

def x7Wedge5D4K1G4C3 : X7Evidence := .floor [(0, (98991 / 500236)), (3, (34000 / 3376593)), (4, (3322193 / 13506372)), (6, (1 / 4)), (13, (6800 / 3376593))]

def x7Wedge5D4K1G4C4 : X7Evidence := .floor [(0, (1772757 / 9106372)), (3, (34000 / 2276593)), (4, (6693779 / 27319116)), (6, (1 / 4)), (14, (17000 / 6829779))]

def x7Wedge5D4K1G4C5 : X7Evidence := .floor [(0, (2636433 / 13914868)), (3, (238000 / 10436151)), (4, (10164151 / 41744604)), (6, (1 / 4)), (15, (34000 / 10436151))]

def x7Wedge5D4K1G4C6 : X7Evidence := .floor [(1, (155917 / 3453856)), (3, (12827275 / 16970877)), (4, (48091751 / 271534032)), (15, (1 / 28)), (16, (396469 / 543068064))]

def x7Wedge5D4K1G4C7 : X7Evidence := .floor [(1, (24703 / 598400)), (3, (3 / 4)), (4, (31878067 / 178200000)), (15, (1534433 / 44550000)), (16, (396469 / 356400000))]

def x7Wedge5D4K1G4C8 : X7Evidence := .floor [(1, (24703 / 598400)), (3, (3 / 4)), (4, (31878067 / 178200000)), (15, (1534433 / 44550000)), (16, (396469 / 356400000))]

def x7Wedge5D4K1G4C9 : X7Evidence := .floor [(1, (24703 / 598400)), (3, (3 / 4)), (4, (31878067 / 178200000)), (15, (1534433 / 44550000)), (16, (396469 / 356400000))]

def x7Wedge5D4K1G4 : ℕ → X7Evidence
  | 0 => x7Wedge5D4K1G4C0
  | 1 => x7Wedge5D4K1G4C0
  | 2 => x7Wedge5D4K1G4C0
  | 3 => x7Wedge5D4K1G4C1
  | 4 => x7Wedge5D4K1G4C2
  | 5 => x7Wedge5D4K1G4C3
  | 6 => x7Wedge5D4K1G4C4
  | 7 => x7Wedge5D4K1G4C5
  | 8 => x7Wedge5D4K1G4C6
  | 9 => x7Wedge5D4K1G4C7
  | 10 => x7Wedge5D4K1G4C8
  | 11 => x7Wedge5D4K1G4C9
  | _ => .floor []

def x7Wedge5D4K1G1C0 : X7Evidence := .floor [(0, (1340919 / 6702124)), (3, (34000 / 5026593)), (4, (4958593 / 20106372)), (6, (1 / 4)), (10, (8500 / 5026593))]

def x7Wedge5D4K1G1C1 : X7Evidence := .floor [(0, (6543 / 36428)), (3, (34000 / 901593)), (4, (867593 / 3606372)), (6, (1 / 4)), (11, (4250 / 901593))]

def x7Wedge5D4K1G1C2 : X7Evidence := .floor [(0, (3989439 / 25388044)), (3, (918000 / 6347011)), (4, (6041011 / 25388044)), (6, (5123011 / 25388044)), (11, (38250 / 6347011))]

def x7Wedge5D4K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge5D4K1G1C0
  | 1 => x7Wedge5D4K1G1C0
  | 2 => x7Wedge5D4K1G1C0
  | 3 => x7Wedge5D4K1G1C0
  | 4 => x7Wedge5D4K1G1C0
  | 5 => x7Wedge5D4K1G1C1
  | 6 => x7Wedge5D4K1G1C1
  | 7 => x7Wedge5D4K1G1C1
  | 8 => x7Wedge5D4K1G1C1
  | 9 => x7Wedge5D4K1G1C2
  | 10 => x7Wedge5D4K1G1C2
  | 11 => x7Wedge5D4K1G1C2
  | _ => .floor []

def x7Wedge5D4K1G2C0 : X7Evidence := .floor [(0, (1196973 / 5900708)), (3, (34000 / 13276593)), (4, (13140593 / 53106372)), (6, (1 / 4)), (10, (17000 / 13276593))]

def x7Wedge5D4K1G2C1 : X7Evidence := .floor [(0, (1340919 / 6702124)), (3, (34000 / 5026593)), (4, (4958593 / 20106372)), (6, (1 / 4)), (11, (8500 / 5026593))]

def x7Wedge5D4K1G2C2 : X7Evidence := .floor [(0, (1772757 / 9106372)), (3, (34000 / 2276593)), (4, (6693779 / 27319116)), (6, (1 / 4)), (12, (17000 / 6829779))]

def x7Wedge5D4K1G2C3 : X7Evidence := .floor [(0, (6543 / 36428)), (3, (34000 / 901593)), (4, (867593 / 3606372)), (6, (1 / 4)), (13, (4250 / 901593))]

def x7Wedge5D4K1G2C4 : X7Evidence := .floor [(0, (3989439 / 25388044)), (3, (918000 / 6347011)), (4, (6041011 / 25388044)), (6, (5123011 / 25388044)), (13, (38250 / 6347011))]

def x7Wedge5D4K1G2C5 : X7Evidence := .floor [(0, (3989439 / 25388044)), (3, (918000 / 6347011)), (4, (6041011 / 25388044)), (6, (5123011 / 25388044)), (13, (38250 / 6347011))]

def x7Wedge5D4K1G2 : ℕ → X7Evidence
  | 0 => x7Wedge5D4K1G2C0
  | 1 => x7Wedge5D4K1G2C0
  | 2 => x7Wedge5D4K1G2C0
  | 3 => x7Wedge5D4K1G2C1
  | 4 => x7Wedge5D4K1G2C1
  | 5 => x7Wedge5D4K1G2C2
  | 6 => x7Wedge5D4K1G2C2
  | 7 => x7Wedge5D4K1G2C3
  | 8 => x7Wedge5D4K1G2C3
  | 9 => x7Wedge5D4K1G2C4
  | 10 => x7Wedge5D4K1G2C4
  | 11 => x7Wedge5D4K1G2C5
  | _ => .floor []

def x7Wedge5D5K1G5C0 : X7Evidence := .floor [(0, (634751 / 74800)), (1, (6256011 / 748000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge5D5K1G5C1 : X7Evidence := .floor [(0, (634751 / 74800)), (1, (6256011 / 748000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge5D5K1G5C2 : X7Evidence := .floor [(0, (634751 / 74800)), (1, (6256011 / 748000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge5D5K1G5C3 : X7Evidence := .floor [(0, (634751 / 74800)), (1, (6256011 / 748000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge5D5K1G5C4 : X7Evidence := .floor [(0, (634751 / 74800)), (1, (6256011 / 748000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge5D5K1G5C5 : X7Evidence := .floor [(0, (634751 / 74800)), (1, (6256011 / 748000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge5D5K1G5C6 : X7Evidence := .floor [(0, (634751 / 74800)), (1, (6256011 / 748000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge5D5K1G5C7 : X7Evidence := .floor [(0, (634751 / 74800)), (1, (6256011 / 748000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge5D5K1G5C8 : X7Evidence := .floor [(0, (634751 / 74800)), (1, (6256011 / 748000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge5D5K1G5C9 : X7Evidence := .floor [(0, (634751 / 74800)), (1, (6256011 / 748000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge5D5K1G5 : ℕ → X7Evidence
  | 0 => x7Wedge5D5K1G5C0
  | 1 => x7Wedge5D5K1G5C0
  | 2 => x7Wedge5D5K1G5C0
  | 3 => x7Wedge5D5K1G5C1
  | 4 => x7Wedge5D5K1G5C2
  | 5 => x7Wedge5D5K1G5C3
  | 6 => x7Wedge5D5K1G5C4
  | 7 => x7Wedge5D5K1G5C5
  | 8 => x7Wedge5D5K1G5C6
  | 9 => x7Wedge5D5K1G5C7
  | 10 => x7Wedge5D5K1G5C8
  | 11 => x7Wedge5D5K1G5C9
  | _ => .floor []

def x7Wedge5D5K1G1C0 : X7Evidence := .floor [(0, (634751 / 74800)), (1, (6256011 / 748000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge5D5K1G1C1 : X7Evidence := .floor [(0, (634751 / 74800)), (1, (6256011 / 748000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge5D5K1G1C2 : X7Evidence := .floor [(0, (634751 / 74800)), (1, (6256011 / 748000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge5D5K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge5D5K1G1C0
  | 1 => x7Wedge5D5K1G1C0
  | 2 => x7Wedge5D5K1G1C0
  | 3 => x7Wedge5D5K1G1C0
  | 4 => x7Wedge5D5K1G1C0
  | 5 => x7Wedge5D5K1G1C0
  | 6 => x7Wedge5D5K1G1C1
  | 7 => x7Wedge5D5K1G1C1
  | 8 => x7Wedge5D5K1G1C1
  | 9 => x7Wedge5D5K1G1C1
  | 10 => x7Wedge5D5K1G1C1
  | 11 => x7Wedge5D5K1G1C2
  | _ => .floor []

def x7Wedge5Cases : X7Type → ℕ → X7Evidence
  | ⟨1, 1, 0⟩ => x7Wedge5D1K1G1
  | ⟨1, 2, 0⟩ => x7Wedge5D1K2G1
  | ⟨1, 3, 0⟩ => x7Wedge5D1K3G1
  | ⟨1, 4, 0⟩ => x7Wedge5D1K4G1
  | ⟨1, 5, 0⟩ => x7Wedge5D1K5G1
  | ⟨2, 1, 0⟩ => x7Wedge5D2K1G2
  | ⟨2, 1, 1⟩ => x7Wedge5D2K1G1
  | ⟨2, 2, 0⟩ => x7Wedge5D2K2G2
  | ⟨2, 2, 1⟩ => x7Wedge5D2K2G1
  | ⟨3, 1, 0⟩ => x7Wedge5D3K1G3
  | ⟨3, 1, 1⟩ => x7Wedge5D3K1G1
  | ⟨3, 1, 2⟩ => x7Wedge5D3K1G1
  | ⟨4, 1, 0⟩ => x7Wedge5D4K1G4
  | ⟨4, 1, 1⟩ => x7Wedge5D4K1G1
  | ⟨4, 1, 2⟩ => x7Wedge5D4K1G2
  | ⟨4, 1, 3⟩ => x7Wedge5D4K1G1
  | ⟨5, 1, 0⟩ => x7Wedge5D5K1G5
  | ⟨5, 1, 1⟩ => x7Wedge5D5K1G1
  | ⟨5, 1, 2⟩ => x7Wedge5D5K1G1
  | ⟨5, 1, 3⟩ => x7Wedge5D5K1G1
  | ⟨5, 1, 4⟩ => x7Wedge5D5K1G1
  | _ => fun _ => .floor []

theorem x7Wedge5Cases_ok : ∀ ty ∈ x7Types, ∀ q ≤ 11,
    (x7Wedge5Cases ty q).ok x7Wedge5Cell ty q = true := by
  intro ty hty q hq
  simp only [x7Types, List.mem_cons, List.not_mem_nil, or_false] at hty
  rcases hty with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> interval_cases q <;> decide +kernel

def x7Wedge5Strip : X7Strip x7Types := ⟨x7Wedge5Cell, x7Wedge5Cases, x7Wedge5Cases_ok⟩

end Erdos361.Certificates.Row24Signed
