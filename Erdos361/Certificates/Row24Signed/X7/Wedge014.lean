module

public import Erdos361.Certificates.Row24Signed.X7Checker
import Mathlib.Tactic.IntervalCases

/-! # Donor cuts for the lower packing wedge -/

@[expose] public section

namespace Erdos361.Certificates.Row24Signed

def x7Wedge14Cell : Cell := ⟨(14881 / 33750), (4466 / 10125), (18 / 77), (-24 / 77), (-3277847 / 17000000), (8991 / 13600), 0⟩

def x7Wedge14D1K1G1C0 : X7Evidence := .floor [(0, (2814975 / 1309)), (1, (2816505 / 1309)), (2, 2), (6, 1), (10, (1 / 2))]

def x7Wedge14D1K1G1C1 : X7Evidence := .floor [(0, (2439645 / 1309)), (1, (2440971 / 1309)), (2, (3 / 2)), (6, 1), (11, (1 / 2))]

def x7Wedge14D1K1G1C2 : X7Evidence := .floor [(0, (187665 / 119)), (1, (187767 / 119)), (2, 1), (6, 1), (12, (1 / 2))]

def x7Wedge14D1K1G1C3 : X7Evidence := .floor [(0, (1688985 / 1309)), (1, (1689903 / 1309)), (2, (1 / 2)), (6, 1), (13, (1 / 2))]

def x7Wedge14D1K1G1C4 : X7Evidence := .floor [(0, (187665 / 187)), (1, (187767 / 187)), (6, 1), (14, (1 / 2))]

def x7Wedge14D1K1G1C5 : X7Evidence := .floor [(0, (756780 / 1309)), (1, (757494 / 1309)), (4, (1 / 7)), (6, 1), (15, (3 / 7))]

def x7Wedge14D1K1G1C6 : X7Evidence := .floor [(1, (399935 / 1039703)), (3, (207520000 / 163478007)), (4, (64890005 / 163478007)), (15, (1 / 7)), (16, (25940000 / 163478007))]

def x7Wedge14D1K1G1C7 : X7Evidence := .floor [(1, (30900665 / 82952452)), (3, (13735000 / 10979001)), (4, (186553027 / 395244036)), (16, (1 / 8)), (17, (13735000 / 98811009))]

def x7Wedge14D1K1G1C8 : X7Evidence := .floor [(1, (5045 / 13321)), (3, (1360000 / 1079001)), (4, (567223 / 1079001)), (17, (1 / 9)), (18, (136000 / 1079001))]

def x7Wedge14D1K1G1C9 : X7Evidence := .floor [(0, (5 / 11)), (4, (28994 / 37125)), (17, (706 / 7425)), (18, (119 / 8250))]

def x7Wedge14D1K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge14D1K1G1C0
  | 1 => x7Wedge14D1K1G1C0
  | 2 => x7Wedge14D1K1G1C0
  | 3 => x7Wedge14D1K1G1C1
  | 4 => x7Wedge14D1K1G1C2
  | 5 => x7Wedge14D1K1G1C3
  | 6 => x7Wedge14D1K1G1C4
  | 7 => x7Wedge14D1K1G1C5
  | 8 => x7Wedge14D1K1G1C6
  | 9 => x7Wedge14D1K1G1C7
  | 10 => x7Wedge14D1K1G1C8
  | 11 => x7Wedge14D1K1G1C9
  | _ => .floor []

def x7Wedge14D1K2G1C0 : X7Evidence := .floor [(1, (30375 / 79226)), (2, 1), (4, (33373 / 79226)), (6, (41693 / 79226)), (10, (1040 / 39613))]

def x7Wedge14D1K2G1C1 : X7Evidence := .floor [(0, (1460185 / 3927)), (1, (487346 / 1309)), (2, (5 / 6)), (6, (2 / 3)), (11, (1 / 6))]

def x7Wedge14D1K2G1C2 : X7Evidence := .floor [(0, (63815 / 231)), (1, (21304 / 77)), (2, (2 / 3)), (6, (2 / 3)), (12, (1 / 6))]

def x7Wedge14D1K2G1C3 : X7Evidence := .floor [(0, (709525 / 3927)), (1, (236990 / 1309)), (2, (1 / 2)), (6, (2 / 3)), (13, (1 / 6))]

def x7Wedge14D1K2G1C4 : X7Evidence := .floor [(0, (334195 / 3927)), (1, (111812 / 1309)), (2, (1 / 3)), (6, (2 / 3)), (14, (1 / 6))]

def x7Wedge14D1K2G1C5 : X7Evidence := .floor [(1, (2058790 / 21191027)), (3, (7660000 / 9179001)), (4, (18271342 / 168281685)), (14, (79573007 / 1009690110)), (15, (26082997 / 504845055))]

def x7Wedge14D1K2G1C6 : X7Evidence := .floor [(0, (745720 / 4435453)), (3, (3052000 / 7044543)), (4, (703819 / 2348181)), (14, (479801 / 14089086)), (15, (230371 / 7044543))]

def x7Wedge14D1K2G1C7 : X7Evidence := .floor [(0, (745720 / 4435453)), (3, (3052000 / 7044543)), (4, (703819 / 2348181)), (14, (479801 / 14089086)), (15, (230371 / 7044543))]

def x7Wedge14D1K2G1 : ℕ → X7Evidence
  | 0 => x7Wedge14D1K2G1C0
  | 1 => x7Wedge14D1K2G1C0
  | 2 => x7Wedge14D1K2G1C0
  | 3 => x7Wedge14D1K2G1C0
  | 4 => x7Wedge14D1K2G1C0
  | 5 => x7Wedge14D1K2G1C1
  | 6 => x7Wedge14D1K2G1C2
  | 7 => x7Wedge14D1K2G1C3
  | 8 => x7Wedge14D1K2G1C4
  | 9 => x7Wedge14D1K2G1C5
  | 10 => x7Wedge14D1K2G1C6
  | 11 => x7Wedge14D1K2G1C7
  | _ => .floor []

def x7Wedge14D1K3G1C0 : X7Evidence := .floor [(1, (6750 / 241993)), (2, (89005 / 241993)), (4, (63983 / 241993)), (6, (89005 / 241993)), (10, (12511 / 725979))]

def x7Wedge14D1K3G1C1 : X7Evidence := .floor [(1, (6750 / 166927)), (2, (179438 / 500781)), (4, (38961 / 166927)), (6, (63983 / 166927)), (11, (12511 / 500781))]

def x7Wedge14D1K3G1C2 : X7Evidence := .floor [(1, (6750 / 91861)), (2, (1 / 3)), (4, (13939 / 91861)), (6, (38961 / 91861)), (12, (12511 / 275583))]

def x7Wedge14D1K3G1C3 : X7Evidence := .floor [(0, (130 / 1299837)), (3, (12772000 / 18580023)), (4, (1487 / 18580023)), (12, (2322317 / 37160046)), (13, (128935 / 6193341))]

def x7Wedge14D1K3G1C4 : X7Evidence := .floor [(0, (2147245 / 25015738)), (3, (33238000 / 59596317)), (4, (6879683 / 59596317)), (12, (2859634 / 59596317)), (13, (128935 / 19865439))]

def x7Wedge14D1K3G1C5 : X7Evidence := .floor [(0, (2147245 / 25015738)), (3, (33238000 / 59596317)), (4, (6879683 / 59596317)), (12, (2859634 / 59596317)), (13, (128935 / 19865439))]

def x7Wedge14D1K3G1 : ℕ → X7Evidence
  | 0 => x7Wedge14D1K3G1C0
  | 1 => x7Wedge14D1K3G1C0
  | 2 => x7Wedge14D1K3G1C0
  | 3 => x7Wedge14D1K3G1C0
  | 4 => x7Wedge14D1K3G1C0
  | 5 => x7Wedge14D1K3G1C0
  | 6 => x7Wedge14D1K3G1C0
  | 7 => x7Wedge14D1K3G1C1
  | 8 => x7Wedge14D1K3G1C2
  | 9 => x7Wedge14D1K3G1C3
  | 10 => x7Wedge14D1K3G1C4
  | 11 => x7Wedge14D1K3G1C5
  | _ => .floor []

def x7Wedge14D1K4G1C0 : X7Evidence := .floor [(0, (16875 / 108442)), (2, (2499 / 54221)), (4, (20863 / 108442)), (6, (30859 / 108442)), (10, (2499 / 216884))]

def x7Wedge14D1K4G1C1 : X7Evidence := .floor [(0, (87777 / 867944)), (3, (45900 / 108493)), (4, (31993 / 433972)), (6, (31993 / 433972)), (10, (3825 / 108493))]

def x7Wedge14D1K4G1C2 : X7Evidence := .floor [(0, (87777 / 867944)), (3, (45900 / 108493)), (4, (31993 / 433972)), (6, (31993 / 433972)), (10, (3825 / 108493))]

def x7Wedge14D1K4G1C3 : X7Evidence := .floor [(0, (87777 / 867944)), (3, (45900 / 108493)), (4, (31993 / 433972)), (6, (31993 / 433972)), (10, (3825 / 108493))]

def x7Wedge14D1K4G1 : ℕ → X7Evidence
  | 0 => x7Wedge14D1K4G1C0
  | 1 => x7Wedge14D1K4G1C0
  | 2 => x7Wedge14D1K4G1C0
  | 3 => x7Wedge14D1K4G1C0
  | 4 => x7Wedge14D1K4G1C0
  | 5 => x7Wedge14D1K4G1C0
  | 6 => x7Wedge14D1K4G1C0
  | 7 => x7Wedge14D1K4G1C0
  | 8 => x7Wedge14D1K4G1C0
  | 9 => x7Wedge14D1K4G1C1
  | 10 => x7Wedge14D1K4G1C2
  | 11 => x7Wedge14D1K4G1C3
  | _ => .floor []

def x7Wedge14D1K5G1C0 : X7Evidence := .floor [(0, (7171001 / 748000)), (1, (3539751 / 374000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge14D1K5G1C1 : X7Evidence := .floor [(0, (7171001 / 748000)), (1, (3539751 / 374000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge14D1K5G1 : ℕ → X7Evidence
  | 0 => x7Wedge14D1K5G1C0
  | 1 => x7Wedge14D1K5G1C0
  | 2 => x7Wedge14D1K5G1C0
  | 3 => x7Wedge14D1K5G1C0
  | 4 => x7Wedge14D1K5G1C0
  | 5 => x7Wedge14D1K5G1C0
  | 6 => x7Wedge14D1K5G1C0
  | 7 => x7Wedge14D1K5G1C0
  | 8 => x7Wedge14D1K5G1C0
  | 9 => x7Wedge14D1K5G1C0
  | 10 => x7Wedge14D1K5G1C0
  | 11 => x7Wedge14D1K5G1C1
  | _ => .floor []

def x7Wedge14D2K1G2C0 : X7Evidence := .floor [(0, (2918665 / 2618)), (1, (1459596 / 1309)), (2, (1 / 2)), (6, (1 / 2)), (10, (1 / 4))]

def x7Wedge14D2K1G2C1 : X7Evidence := .floor [(0, (2543335 / 2618)), (1, (1271829 / 1309)), (2, (1 / 4)), (6, (1 / 2)), (11, (1 / 4))]

def x7Wedge14D2K1G2C2 : X7Evidence := .floor [(0, (309715 / 374)), (1, (154866 / 187)), (6, (1 / 2)), (12, (1 / 4))]

def x7Wedge14D2K1G2C3 : X7Evidence := .floor [(0, (99170 / 187)), (1, (198357 / 374)), (4, (1 / 10)), (6, (1 / 2)), (13, (1 / 5))]

def x7Wedge14D2K1G2C4 : X7Evidence := .floor [(0, (62045 / 187)), (1, (124107 / 374)), (4, (1 / 6)), (6, (1 / 2)), (14, (1 / 6))]

def x7Wedge14D2K1G2C5 : X7Evidence := .floor [(0, (248690 / 1309)), (1, (497499 / 2618)), (4, (3 / 14)), (6, (1 / 2)), (15, (1 / 7))]

def x7Wedge14D2K1G2C6 : X7Evidence := .floor [(1, (1326355 / 8317624)), (3, (151832500 / 163478007)), (4, (326893027 / 1307824056)), (15, (1 / 14)), (16, (140186993 / 2615648112))]

def x7Wedge14D2K1G2C7 : X7Evidence := .floor [(0, (11795 / 167399408)), (3, (1269250 / 1846317)), (4, (44313095 / 132934824)), (16, (1 / 16)), (17, (692183 / 33233706))]

def x7Wedge14D2K1G2C8 : X7Evidence := .floor [(0, (37099 / 299200)), (3, (1 / 2)), (4, (56379683 / 148500000)), (16, (1370317 / 33000000)), (17, (692183 / 37125000))]

def x7Wedge14D2K1G2C9 : X7Evidence := .floor [(0, (37099 / 299200)), (3, (1 / 2)), (4, (56379683 / 148500000)), (16, (1370317 / 33000000)), (17, (692183 / 37125000))]

def x7Wedge14D2K1G2 : ℕ → X7Evidence
  | 0 => x7Wedge14D2K1G2C0
  | 1 => x7Wedge14D2K1G2C0
  | 2 => x7Wedge14D2K1G2C0
  | 3 => x7Wedge14D2K1G2C1
  | 4 => x7Wedge14D2K1G2C2
  | 5 => x7Wedge14D2K1G2C3
  | 6 => x7Wedge14D2K1G2C4
  | 7 => x7Wedge14D2K1G2C5
  | 8 => x7Wedge14D2K1G2C6
  | 9 => x7Wedge14D2K1G2C7
  | 10 => x7Wedge14D2K1G2C8
  | 11 => x7Wedge14D2K1G2C9
  | _ => .floor []

def x7Wedge14D2K1G1C0 : X7Evidence := .floor [(0, (2918665 / 2618)), (1, (1459596 / 1309)), (2, (1 / 2)), (6, (1 / 2)), (10, (1 / 4))]

def x7Wedge14D2K1G1C1 : X7Evidence := .floor [(0, (309715 / 374)), (1, (154866 / 187)), (6, (1 / 2)), (11, (1 / 4))]

def x7Wedge14D2K1G1C2 : X7Evidence := .floor [(0, (62045 / 187)), (1, (124107 / 374)), (4, (1 / 6)), (6, (1 / 2)), (12, (1 / 6))]

def x7Wedge14D2K1G1C3 : X7Evidence := .floor [(0, (62555 / 748)), (1, (62589 / 748)), (4, (1 / 4)), (6, (1 / 2)), (13, (1 / 8))]

def x7Wedge14D2K1G1C4 : X7Evidence := .shell [(0, (5898637 / 54400)), (1, (2953587 / 27200)), (3, (7 / 4))] [[(1, (153301 / 598400)), (3, (1 / 4))], [(0, (17183691 / 6433268)), (3, (1499400 / 1608317)), (4, (27559223 / 6433268)), (5, (8259419 / 6433268)), (7, (23906921 / 3216634))], [(1, (349141 / 119680)), (3, (5 / 4)), (5, 1), (6, 1)], [(1, (10125 / 20738)), (2, (1071 / 10369)), (4, (219891 / 41476)), (5, (178415 / 41476)), (7, (28965 / 20738))]]

def x7Wedge14D2K1G1C5 : X7Evidence := .floor [(0, (37099 / 299200)), (3, (1 / 2)), (4, (56379683 / 148500000)), (13, (3020317 / 59400000)), (14, (692183 / 74250000))]

def x7Wedge14D2K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge14D2K1G1C0
  | 1 => x7Wedge14D2K1G1C0
  | 2 => x7Wedge14D2K1G1C0
  | 3 => x7Wedge14D2K1G1C1
  | 4 => x7Wedge14D2K1G1C1
  | 5 => x7Wedge14D2K1G1C2
  | 6 => x7Wedge14D2K1G1C2
  | 7 => x7Wedge14D2K1G1C3
  | 8 => x7Wedge14D2K1G1C3
  | 9 => x7Wedge14D2K1G1C4
  | 10 => x7Wedge14D2K1G1C4
  | 11 => x7Wedge14D2K1G1C5
  | _ => .floor []

def x7Wedge14D2K2G2C0 : X7Evidence := .floor [(0, (84375 / 415118)), (4, (102173 / 415118)), (6, (104315 / 415118)), (10, (1071 / 830236))]

def x7Wedge14D2K2G2C1 : X7Evidence := .floor [(0, (15779259 / 78137048)), (3, (15300 / 9767131)), (4, (9583531 / 39068524)), (6, (9828331 / 39068524)), (11, (15300 / 9767131))]

def x7Wedge14D2K2G2C2 : X7Evidence := .floor [(0, (3904983 / 19533176)), (3, (107100 / 26858117)), (4, (26215517 / 107432468)), (6, (27072317 / 107432468)), (12, (53550 / 26858117))]

def x7Wedge14D2K2G2C3 : X7Evidence := .floor [(0, (61364439 / 312500408)), (3, (321300 / 39062551)), (4, (37777351 / 156250204)), (6, (39490951 / 156250204)), (13, (107100 / 39062551))]

def x7Wedge14D2K2G2C4 : X7Evidence := .floor [(0, (9204813 / 48817736)), (3, (107100 / 6102217)), (4, (5780917 / 24408868)), (6, (6209317 / 24408868)), (14, (26775 / 6102217))]

def x7Wedge14D2K2G2C5 : X7Evidence := .floor [(0, (1104813 / 6704456)), (3, (107100 / 838057)), (4, (773797 / 3352228)), (6, (688117 / 3352228)), (14, (5355 / 838057))]

def x7Wedge14D2K2G2C6 : X7Evidence := .floor [(0, (1104813 / 6704456)), (3, (107100 / 838057)), (4, (773797 / 3352228)), (6, (688117 / 3352228)), (14, (5355 / 838057))]

def x7Wedge14D2K2G2C7 : X7Evidence := .floor [(0, (1104813 / 6704456)), (3, (107100 / 838057)), (4, (773797 / 3352228)), (6, (688117 / 3352228)), (14, (5355 / 838057))]

def x7Wedge14D2K2G2 : ℕ → X7Evidence
  | 0 => x7Wedge14D2K2G2C0
  | 1 => x7Wedge14D2K2G2C0
  | 2 => x7Wedge14D2K2G2C0
  | 3 => x7Wedge14D2K2G2C0
  | 4 => x7Wedge14D2K2G2C0
  | 5 => x7Wedge14D2K2G2C1
  | 6 => x7Wedge14D2K2G2C2
  | 7 => x7Wedge14D2K2G2C3
  | 8 => x7Wedge14D2K2G2C4
  | 9 => x7Wedge14D2K2G2C5
  | 10 => x7Wedge14D2K2G2C6
  | 11 => x7Wedge14D2K2G2C7
  | _ => .floor []

def x7Wedge14D2K2G1C0 : X7Evidence := .floor [(0, (84375 / 415118)), (4, (102173 / 415118)), (6, (104315 / 415118)), (10, (1071 / 830236))]

def x7Wedge14D2K2G1C1 : X7Evidence := .floor [(0, (3904983 / 19533176)), (3, (107100 / 26858117)), (4, (26215517 / 107432468)), (6, (27072317 / 107432468)), (11, (53550 / 26858117))]

def x7Wedge14D2K2G1C2 : X7Evidence := .floor [(0, (9204813 / 48817736)), (3, (107100 / 6102217)), (4, (5780917 / 24408868)), (6, (6209317 / 24408868)), (12, (26775 / 6102217))]

def x7Wedge14D2K2G1C3 : X7Evidence := .floor [(0, (1104813 / 6704456)), (3, (107100 / 838057)), (4, (773797 / 3352228)), (6, (688117 / 3352228)), (12, (5355 / 838057))]

def x7Wedge14D2K2G1C4 : X7Evidence := .floor [(0, (1104813 / 6704456)), (3, (107100 / 838057)), (4, (773797 / 3352228)), (6, (688117 / 3352228)), (12, (5355 / 838057))]

def x7Wedge14D2K2G1 : ℕ → X7Evidence
  | 0 => x7Wedge14D2K2G1C0
  | 1 => x7Wedge14D2K2G1C0
  | 2 => x7Wedge14D2K2G1C0
  | 3 => x7Wedge14D2K2G1C0
  | 4 => x7Wedge14D2K2G1C0
  | 5 => x7Wedge14D2K2G1C1
  | 6 => x7Wedge14D2K2G1C1
  | 7 => x7Wedge14D2K2G1C2
  | 8 => x7Wedge14D2K2G1C2
  | 9 => x7Wedge14D2K2G1C3
  | 10 => x7Wedge14D2K2G1C3
  | 11 => x7Wedge14D2K2G1C4
  | _ => .floor []

def x7Wedge14D3K1G3C0 : X7Evidence := .floor [(0, (431765 / 561)), (1, (143899 / 187)), (6, (1 / 3)), (10, (1 / 6))]

def x7Wedge14D3K1G3C1 : X7Evidence := .floor [(0, (246140 / 561)), (1, (82024 / 187)), (4, (1 / 9)), (6, (1 / 3)), (11, (1 / 9))]

def x7Wedge14D3K1G3C2 : X7Evidence := .floor [(0, (306655 / 1122)), (1, (102173 / 374)), (4, (1 / 6)), (6, (1 / 3)), (12, (1 / 12))]

def x7Wedge14D3K1G3C3 : X7Evidence := .floor [(0, (97640 / 561)), (1, (32524 / 187)), (4, (1 / 5)), (6, (1 / 3)), (13, (1 / 15))]

def x7Wedge14D3K1G3C4 : X7Evidence := .floor [(0, (60515 / 561)), (1, (20149 / 187)), (4, (2 / 9)), (6, (1 / 3)), (14, (1 / 18))]

def x7Wedge14D3K1G3C5 : X7Evidence := .floor [(0, (237980 / 3927)), (1, (79168 / 1309)), (4, (5 / 21)), (6, (1 / 3)), (15, (1 / 21))]

def x7Wedge14D3K1G3C6 : X7Evidence := .floor [(1, (175495 / 2079406)), (3, (133270000 / 163478007)), (4, (65704339 / 326956014)), (15, (1 / 21)), (16, (12142331 / 653912028))]

def x7Wedge14D3K1G3C7 : X7Evidence := .floor [(0, (1033 / 74800)), (3, (2 / 3)), (4, (9128561 / 37125000)), (15, (152689 / 9281250)), (16, (2024927 / 74250000))]

def x7Wedge14D3K1G3C8 : X7Evidence := .floor [(0, (1033 / 74800)), (3, (2 / 3)), (4, (9128561 / 37125000)), (15, (152689 / 9281250)), (16, (2024927 / 74250000))]

def x7Wedge14D3K1G3C9 : X7Evidence := .floor [(0, (1033 / 74800)), (3, (2 / 3)), (4, (9128561 / 37125000)), (15, (152689 / 9281250)), (16, (2024927 / 74250000))]

def x7Wedge14D3K1G3 : ℕ → X7Evidence
  | 0 => x7Wedge14D3K1G3C0
  | 1 => x7Wedge14D3K1G3C0
  | 2 => x7Wedge14D3K1G3C0
  | 3 => x7Wedge14D3K1G3C1
  | 4 => x7Wedge14D3K1G3C2
  | 5 => x7Wedge14D3K1G3C3
  | 6 => x7Wedge14D3K1G3C4
  | 7 => x7Wedge14D3K1G3C5
  | 8 => x7Wedge14D3K1G3C6
  | 9 => x7Wedge14D3K1G3C7
  | 10 => x7Wedge14D3K1G3C8
  | 11 => x7Wedge14D3K1G3C9
  | _ => .floor []

def x7Wedge14D3K1G1C0 : X7Evidence := .floor [(0, (246140 / 561)), (1, (82024 / 187)), (4, (1 / 9)), (6, (1 / 3)), (10, (1 / 9))]

def x7Wedge14D3K1G1C1 : X7Evidence := .floor [(0, (60515 / 561)), (1, (20149 / 187)), (4, (2 / 9)), (6, (1 / 3)), (11, (1 / 18))]

def x7Wedge14D3K1G1C2 : X7Evidence := .floor [(0, (181838 / 1846317)), (3, (190400 / 5538951)), (4, (12543419 / 49850559)), (6, (1 / 3)), (12, (2036717 / 49850559))]

def x7Wedge14D3K1G1C3 : X7Evidence := .floor [(0, (2091137 / 10030702)), (3, (1094800 / 15046053)), (4, (41064725 / 135414477)), (6, (992878 / 5015351)), (12, (2036717 / 135414477))]

def x7Wedge14D3K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge14D3K1G1C0
  | 1 => x7Wedge14D3K1G1C0
  | 2 => x7Wedge14D3K1G1C0
  | 3 => x7Wedge14D3K1G1C0
  | 4 => x7Wedge14D3K1G1C1
  | 5 => x7Wedge14D3K1G1C1
  | 6 => x7Wedge14D3K1G1C1
  | 7 => x7Wedge14D3K1G1C2
  | 8 => x7Wedge14D3K1G1C2
  | 9 => x7Wedge14D3K1G1C2
  | 10 => x7Wedge14D3K1G1C3
  | 11 => x7Wedge14D3K1G1C3
  | _ => .floor []

def x7Wedge14D4K1G4C0 : X7Evidence := .floor [(0, (1196973 / 5886056)), (3, (11900 / 6621813)), (4, (6574213 / 26487252)), (6, (1 / 4)), (10, (5950 / 6621813))]

def x7Wedge14D4K1G4C1 : X7Evidence := .floor [(0, (6272757 / 30974504)), (3, (11900 / 3871813)), (4, (11520239 / 46461756)), (6, (1 / 4)), (11, (11900 / 11615439))]

def x7Wedge14D4K1G4C2 : X7Evidence := .floor [(0, (1340919 / 6658168)), (3, (11900 / 2496813)), (4, (2473013 / 9987252)), (6, (1 / 4)), (12, (2975 / 2496813))]

def x7Wedge14D4K1G4C3 : X7Evidence := .floor [(0, (98991 / 495352)), (3, (11900 / 1671813)), (4, (1652773 / 6687252)), (6, (1 / 4)), (13, (2380 / 1671813))]

def x7Wedge14D4K1G4C4 : X7Evidence := .floor [(0, (253251 / 1282072)), (3, (100 / 9427)), (4, (27881 / 113124)), (6, (1 / 4)), (14, (50 / 28281))]

def x7Wedge14D4K1G4C5 : X7Evidence := .floor [(0, (2636433 / 13607176)), (3, (83300 / 5102691)), (4, (5007491 / 20410764)), (6, (1 / 4)), (15, (11900 / 5102691))]

def x7Wedge14D4K1G4C6 : X7Evidence := .floor [(1, (779585 / 16635248)), (3, (123988750 / 163478007)), (4, (461559041 / 2615648112)), (15, (1 / 28)), (16, (5520979 / 5231296224))]

def x7Wedge14D4K1G4C7 : X7Evidence := .floor [(1, (24703 / 598400)), (3, (3 / 4)), (4, (319002997 / 1782000000)), (15, (15122003 / 445500000)), (16, (5520979 / 3564000000))]

def x7Wedge14D4K1G4C8 : X7Evidence := .floor [(1, (24703 / 598400)), (3, (3 / 4)), (4, (319002997 / 1782000000)), (15, (15122003 / 445500000)), (16, (5520979 / 3564000000))]

def x7Wedge14D4K1G4C9 : X7Evidence := .floor [(1, (24703 / 598400)), (3, (3 / 4)), (4, (319002997 / 1782000000)), (15, (15122003 / 445500000)), (16, (5520979 / 3564000000))]

def x7Wedge14D4K1G4 : ℕ → X7Evidence
  | 0 => x7Wedge14D4K1G4C0
  | 1 => x7Wedge14D4K1G4C0
  | 2 => x7Wedge14D4K1G4C0
  | 3 => x7Wedge14D4K1G4C1
  | 4 => x7Wedge14D4K1G4C2
  | 5 => x7Wedge14D4K1G4C3
  | 6 => x7Wedge14D4K1G4C4
  | 7 => x7Wedge14D4K1G4C5
  | 8 => x7Wedge14D4K1G4C6
  | 9 => x7Wedge14D4K1G4C7
  | 10 => x7Wedge14D4K1G4C8
  | 11 => x7Wedge14D4K1G4C9
  | _ => .floor []

def x7Wedge14D4K1G1C0 : X7Evidence := .floor [(0, (1340919 / 6658168)), (3, (11900 / 2496813)), (4, (2473013 / 9987252)), (6, (1 / 4)), (10, (2975 / 2496813))]

def x7Wedge14D4K1G1C1 : X7Evidence := .floor [(0, (6543 / 35096)), (3, (11900 / 434313)), (4, (422413 / 1737252)), (6, (1 / 4)), (11, (2975 / 868626))]

def x7Wedge14D4K1G1C2 : X7Evidence := .floor [(0, (3989439 / 23622808)), (3, (321300 / 2952851)), (4, (2845751 / 11811404)), (6, (2524451 / 11811404)), (11, (26775 / 5905702))]

def x7Wedge14D4K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge14D4K1G1C0
  | 1 => x7Wedge14D4K1G1C0
  | 2 => x7Wedge14D4K1G1C0
  | 3 => x7Wedge14D4K1G1C0
  | 4 => x7Wedge14D4K1G1C0
  | 5 => x7Wedge14D4K1G1C1
  | 6 => x7Wedge14D4K1G1C1
  | 7 => x7Wedge14D4K1G1C1
  | 8 => x7Wedge14D4K1G1C1
  | 9 => x7Wedge14D4K1G1C2
  | 10 => x7Wedge14D4K1G1C2
  | 11 => x7Wedge14D4K1G1C2
  | _ => .floor []

def x7Wedge14D4K1G2C0 : X7Evidence := .floor [(0, (1196973 / 5886056)), (3, (11900 / 6621813)), (4, (6574213 / 26487252)), (6, (1 / 4)), (10, (5950 / 6621813))]

def x7Wedge14D4K1G2C1 : X7Evidence := .floor [(0, (1340919 / 6658168)), (3, (11900 / 2496813)), (4, (2473013 / 9987252)), (6, (1 / 4)), (11, (2975 / 2496813))]

def x7Wedge14D4K1G2C2 : X7Evidence := .floor [(0, (253251 / 1282072)), (3, (100 / 9427)), (4, (27881 / 113124)), (6, (1 / 4)), (12, (50 / 28281))]

def x7Wedge14D4K1G2C3 : X7Evidence := .floor [(0, (6543 / 35096)), (3, (11900 / 434313)), (4, (422413 / 1737252)), (6, (1 / 4)), (13, (2975 / 868626))]

def x7Wedge14D4K1G2C4 : X7Evidence := .floor [(0, (3989439 / 23622808)), (3, (321300 / 2952851)), (4, (2845751 / 11811404)), (6, (2524451 / 11811404)), (13, (26775 / 5905702))]

def x7Wedge14D4K1G2C5 : X7Evidence := .floor [(0, (3989439 / 23622808)), (3, (321300 / 2952851)), (4, (2845751 / 11811404)), (6, (2524451 / 11811404)), (13, (26775 / 5905702))]

def x7Wedge14D4K1G2 : ℕ → X7Evidence
  | 0 => x7Wedge14D4K1G2C0
  | 1 => x7Wedge14D4K1G2C0
  | 2 => x7Wedge14D4K1G2C0
  | 3 => x7Wedge14D4K1G2C1
  | 4 => x7Wedge14D4K1G2C1
  | 5 => x7Wedge14D4K1G2C2
  | 6 => x7Wedge14D4K1G2C2
  | 7 => x7Wedge14D4K1G2C3
  | 8 => x7Wedge14D4K1G2C3
  | 9 => x7Wedge14D4K1G2C4
  | 10 => x7Wedge14D4K1G2C4
  | 11 => x7Wedge14D4K1G2C5
  | _ => .floor []

def x7Wedge14D5K1G5C0 : X7Evidence := .floor [(0, (7171001 / 748000)), (1, (3539751 / 374000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge14D5K1G5C1 : X7Evidence := .floor [(0, (7171001 / 748000)), (1, (3539751 / 374000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge14D5K1G5C2 : X7Evidence := .floor [(0, (7171001 / 748000)), (1, (3539751 / 374000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge14D5K1G5C3 : X7Evidence := .floor [(0, (7171001 / 748000)), (1, (3539751 / 374000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge14D5K1G5C4 : X7Evidence := .floor [(0, (7171001 / 748000)), (1, (3539751 / 374000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge14D5K1G5C5 : X7Evidence := .floor [(0, (7171001 / 748000)), (1, (3539751 / 374000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge14D5K1G5C6 : X7Evidence := .floor [(0, (7171001 / 748000)), (1, (3539751 / 374000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge14D5K1G5C7 : X7Evidence := .floor [(0, (7171001 / 748000)), (1, (3539751 / 374000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge14D5K1G5C8 : X7Evidence := .floor [(0, (7171001 / 748000)), (1, (3539751 / 374000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge14D5K1G5C9 : X7Evidence := .floor [(0, (7171001 / 748000)), (1, (3539751 / 374000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge14D5K1G5 : ℕ → X7Evidence
  | 0 => x7Wedge14D5K1G5C0
  | 1 => x7Wedge14D5K1G5C0
  | 2 => x7Wedge14D5K1G5C0
  | 3 => x7Wedge14D5K1G5C1
  | 4 => x7Wedge14D5K1G5C2
  | 5 => x7Wedge14D5K1G5C3
  | 6 => x7Wedge14D5K1G5C4
  | 7 => x7Wedge14D5K1G5C5
  | 8 => x7Wedge14D5K1G5C6
  | 9 => x7Wedge14D5K1G5C7
  | 10 => x7Wedge14D5K1G5C8
  | 11 => x7Wedge14D5K1G5C9
  | _ => .floor []

def x7Wedge14D5K1G1C0 : X7Evidence := .floor [(0, (7171001 / 748000)), (1, (3539751 / 374000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge14D5K1G1C1 : X7Evidence := .floor [(0, (7171001 / 748000)), (1, (3539751 / 374000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge14D5K1G1C2 : X7Evidence := .floor [(0, (7171001 / 748000)), (1, (3539751 / 374000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge14D5K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge14D5K1G1C0
  | 1 => x7Wedge14D5K1G1C0
  | 2 => x7Wedge14D5K1G1C0
  | 3 => x7Wedge14D5K1G1C0
  | 4 => x7Wedge14D5K1G1C0
  | 5 => x7Wedge14D5K1G1C0
  | 6 => x7Wedge14D5K1G1C1
  | 7 => x7Wedge14D5K1G1C1
  | 8 => x7Wedge14D5K1G1C1
  | 9 => x7Wedge14D5K1G1C1
  | 10 => x7Wedge14D5K1G1C1
  | 11 => x7Wedge14D5K1G1C2
  | _ => .floor []

def x7Wedge14Cases : X7Type → ℕ → X7Evidence
  | ⟨1, 1, 0⟩ => x7Wedge14D1K1G1
  | ⟨1, 2, 0⟩ => x7Wedge14D1K2G1
  | ⟨1, 3, 0⟩ => x7Wedge14D1K3G1
  | ⟨1, 4, 0⟩ => x7Wedge14D1K4G1
  | ⟨1, 5, 0⟩ => x7Wedge14D1K5G1
  | ⟨2, 1, 0⟩ => x7Wedge14D2K1G2
  | ⟨2, 1, 1⟩ => x7Wedge14D2K1G1
  | ⟨2, 2, 0⟩ => x7Wedge14D2K2G2
  | ⟨2, 2, 1⟩ => x7Wedge14D2K2G1
  | ⟨3, 1, 0⟩ => x7Wedge14D3K1G3
  | ⟨3, 1, 1⟩ => x7Wedge14D3K1G1
  | ⟨3, 1, 2⟩ => x7Wedge14D3K1G1
  | ⟨4, 1, 0⟩ => x7Wedge14D4K1G4
  | ⟨4, 1, 1⟩ => x7Wedge14D4K1G1
  | ⟨4, 1, 2⟩ => x7Wedge14D4K1G2
  | ⟨4, 1, 3⟩ => x7Wedge14D4K1G1
  | ⟨5, 1, 0⟩ => x7Wedge14D5K1G5
  | ⟨5, 1, 1⟩ => x7Wedge14D5K1G1
  | ⟨5, 1, 2⟩ => x7Wedge14D5K1G1
  | ⟨5, 1, 3⟩ => x7Wedge14D5K1G1
  | ⟨5, 1, 4⟩ => x7Wedge14D5K1G1
  | _ => fun _ => .floor []

theorem x7Wedge14Cases_ok : ∀ ty ∈ x7Types, ∀ q ≤ 11,
    (x7Wedge14Cases ty q).ok x7Wedge14Cell ty q = true := by
  intro ty hty q hq
  simp only [x7Types, List.mem_cons, List.not_mem_nil, or_false] at hty
  rcases hty with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> interval_cases q <;> decide +kernel

def x7Wedge14Strip : X7Strip x7Types := ⟨x7Wedge14Cell, x7Wedge14Cases, x7Wedge14Cases_ok⟩

end Erdos361.Certificates.Row24Signed
