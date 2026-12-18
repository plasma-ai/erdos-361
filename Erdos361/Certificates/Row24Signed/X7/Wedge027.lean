module

public import Erdos361.Certificates.Row24Signed.X7Checker
import Mathlib.Tactic.IntervalCases

/-! # Donor cuts for the lower packing wedge -/

@[expose] public section

namespace Erdos361.Certificates.Row24Signed

def x7Wedge27Cell : Cell := ⟨(1661 / 3750), (22432 / 50625), (-1 / 8), (1 / 2), (800051 / 17000000), (81 / 680), 0⟩

def x7Wedge27D1K1G1C0 : X7Evidence := .floor [(0, (803015 / 374)), (1, (802845 / 374)), (2, 2), (6, 1), (10, (1 / 2))]

def x7Wedge27D1K1G1C1 : X7Evidence := .floor [(0, (2781927 / 1496)), (1, (2781621 / 1496)), (2, (3 / 2)), (6, 1), (11, (1 / 2))]

def x7Wedge27D1K1G1C2 : X7Evidence := .floor [(0, (1175897 / 748)), (1, (1175931 / 748)), (2, 1), (6, 1), (12, (1 / 2))]

def x7Wedge27D1K1G1C3 : X7Evidence := .floor [(0, (1921661 / 1496)), (1, (1922103 / 1496)), (2, (1 / 2)), (6, 1), (13, (1 / 2))]

def x7Wedge27D1K1G1C4 : X7Evidence := .floor [(0, (186441 / 187)), (1, (186543 / 187)), (6, 1), (14, (1 / 2))]

def x7Wedge27D1K1G1C5 : X7Evidence := .floor [(0, (748212 / 1309)), (1, (748926 / 1309)), (4, (1 / 7)), (6, 1), (15, (3 / 7))]

def x7Wedge27D1K1G1C6 : X7Evidence := .floor [(0, (9923215 / 32956693)), (3, (7492000 / 5815887)), (4, (2281205 / 5815887)), (15, (1 / 7)), (16, (936500 / 5815887))]

def x7Wedge27D1K1G1C7 : X7Evidence := .floor [(0, (5713330 / 18997891)), (3, (1443000 / 1117523)), (4, (6209707 / 13410276)), (16, (1 / 8)), (17, (481000 / 3352569))]

def x7Wedge27D1K1G1C8 : X7Evidence := .floor [(1, (15 / 1727)), (3, (544000 / 139887)), (4, (1 / 139887)), (17, (1 / 9)), (18, (54400 / 139887))]

def x7Wedge27D1K1G1C9 : X7Evidence := .floor [(0, (5 / 11)), (4, (3214 / 4125)), (17, (86 / 825)), (18, (17 / 2750))]

def x7Wedge27D1K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge27D1K1G1C0
  | 1 => x7Wedge27D1K1G1C0
  | 2 => x7Wedge27D1K1G1C0
  | 3 => x7Wedge27D1K1G1C1
  | 4 => x7Wedge27D1K1G1C2
  | 5 => x7Wedge27D1K1G1C3
  | 6 => x7Wedge27D1K1G1C4
  | 7 => x7Wedge27D1K1G1C5
  | 8 => x7Wedge27D1K1G1C6
  | 9 => x7Wedge27D1K1G1C7
  | 10 => x7Wedge27D1K1G1C8
  | 11 => x7Wedge27D1K1G1C9
  | _ => .floor []

def x7Wedge27D1K2G1C0 : X7Evidence := .floor [(0, (39375 / 91916)), (2, 1), (4, (38743 / 91916)), (6, (48363 / 91916)), (10, (2405 / 91916))]

def x7Wedge27D1K2G1C1 : X7Evidence := .floor [(0, (554427 / 1496)), (1, (554121 / 1496)), (2, (5 / 6)), (6, (2 / 3)), (11, (1 / 6))]

def x7Wedge27D1K2G1C2 : X7Evidence := .floor [(0, (308287 / 1122)), (1, (102717 / 374)), (2, (2 / 3)), (6, (2 / 3)), (12, (1 / 6))]

def x7Wedge27D1K2G1C3 : X7Evidence := .floor [(0, (803015 / 4488)), (1, (267615 / 1496)), (2, (1 / 2)), (6, (2 / 3)), (13, (1 / 6))]

def x7Wedge27D1K2G1C4 : X7Evidence := .floor [(0, (62147 / 748)), (1, (62181 / 748)), (2, (1 / 3)), (6, (2 / 3)), (14, (1 / 6))]

def x7Wedge27D1K2G1C5 : X7Evidence := .floor [(0, (6764695 / 19064089)), (3, (256000 / 305841)), (4, (602622 / 5607085)), (14, (2652887 / 33642510)), (15, (874477 / 16821255))]

def x7Wedge27D1K2G1C6 : X7Evidence := .floor [(0, (22612415 / 56111033)), (3, (12856000 / 29705841)), (4, (2954053 / 9901947)), (14, (2244887 / 59411682)), (15, (874477 / 29705841))]

def x7Wedge27D1K2G1C7 : X7Evidence := .floor [(0, (22612415 / 56111033)), (3, (12856000 / 29705841)), (4, (2954053 / 9901947)), (14, (2244887 / 59411682)), (15, (874477 / 29705841))]

def x7Wedge27D1K2G1 : ℕ → X7Evidence
  | 0 => x7Wedge27D1K2G1C0
  | 1 => x7Wedge27D1K2G1C0
  | 2 => x7Wedge27D1K2G1C0
  | 3 => x7Wedge27D1K2G1C0
  | 4 => x7Wedge27D1K2G1C0
  | 5 => x7Wedge27D1K2G1C1
  | 6 => x7Wedge27D1K2G1C2
  | 7 => x7Wedge27D1K2G1C3
  | 8 => x7Wedge27D1K2G1C4
  | 9 => x7Wedge27D1K2G1C5
  | 10 => x7Wedge27D1K2G1C6
  | 11 => x7Wedge27D1K2G1C7
  | _ => .floor []

def x7Wedge27D1K3G1C0 : X7Evidence := .floor [(0, (625 / 2303)), (2, (9280 / 25333)), (4, (6773 / 25333)), (6, (9280 / 25333)), (10, (2507 / 151998))]

def x7Wedge27D1K3G1C1 : X7Evidence := .floor [(0, (8750 / 34749)), (2, (37256 / 104247)), (4, (24721 / 104247)), (6, (39763 / 104247)), (11, (2507 / 104247))]

def x7Wedge27D1K3G1C2 : X7Evidence := .floor [(0, (1875 / 9416)), (2, (1 / 3)), (4, (2201 / 14124)), (6, (11923 / 28248)), (12, (2507 / 56496))]

def x7Wedge27D1K3G1C3 : X7Evidence := .floor [(0, (7257655 / 19328881)), (3, (2264000 / 3410979)), (4, (68251 / 3410979)), (12, (417841 / 6821958)), (13, (58265 / 3410979))]

def x7Wedge27D1K3G1C4 : X7Evidence := .floor [(0, (29049745 / 74833099)), (3, (2452000 / 4401947)), (4, (502053 / 4401947)), (12, (221894 / 4401947)), (13, (58265 / 13205841))]

def x7Wedge27D1K3G1C5 : X7Evidence := .floor [(0, (29049745 / 74833099)), (3, (2452000 / 4401947)), (4, (502053 / 4401947)), (12, (221894 / 4401947)), (13, (58265 / 13205841))]

def x7Wedge27D1K3G1 : ℕ → X7Evidence
  | 0 => x7Wedge27D1K3G1C0
  | 1 => x7Wedge27D1K3G1C0
  | 2 => x7Wedge27D1K3G1C0
  | 3 => x7Wedge27D1K3G1C0
  | 4 => x7Wedge27D1K3G1C0
  | 5 => x7Wedge27D1K3G1C0
  | 6 => x7Wedge27D1K3G1C0
  | 7 => x7Wedge27D1K3G1C1
  | 8 => x7Wedge27D1K3G1C2
  | 9 => x7Wedge27D1K3G1C3
  | 10 => x7Wedge27D1K3G1C4
  | 11 => x7Wedge27D1K3G1C5
  | _ => .floor []

def x7Wedge27D1K4G1C0 : X7Evidence := .floor [(0, (1875 / 9416)), (2, (51 / 2354)), (4, (2099 / 9416)), (6, (2507 / 9416)), (10, (51 / 9416))]

def x7Wedge27D1K4G1C1 : X7Evidence := .floor [(0, (149757 / 554092)), (3, (30600 / 138523)), (4, (87523 / 554092)), (6, (87523 / 554092)), (10, (2550 / 138523))]

def x7Wedge27D1K4G1C2 : X7Evidence := .floor [(0, (149757 / 554092)), (3, (30600 / 138523)), (4, (87523 / 554092)), (6, (87523 / 554092)), (10, (2550 / 138523))]

def x7Wedge27D1K4G1C3 : X7Evidence := .floor [(0, (149757 / 554092)), (3, (30600 / 138523)), (4, (87523 / 554092)), (6, (87523 / 554092)), (10, (2550 / 138523))]

def x7Wedge27D1K4G1 : ℕ → X7Evidence
  | 0 => x7Wedge27D1K4G1C0
  | 1 => x7Wedge27D1K4G1C0
  | 2 => x7Wedge27D1K4G1C0
  | 3 => x7Wedge27D1K4G1C0
  | 4 => x7Wedge27D1K4G1C0
  | 5 => x7Wedge27D1K4G1C0
  | 6 => x7Wedge27D1K4G1C0
  | 7 => x7Wedge27D1K4G1C0
  | 8 => x7Wedge27D1K4G1C0
  | 9 => x7Wedge27D1K4G1C1
  | 10 => x7Wedge27D1K4G1C2
  | 11 => x7Wedge27D1K4G1C3
  | _ => .floor []

def x7Wedge27D1K5G1C0 : X7Evidence := .floor [(0, (8516687 / 748000)), (1, (8344107 / 748000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge27D1K5G1C1 : X7Evidence := .floor [(0, (8516687 / 748000)), (1, (8344107 / 748000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge27D1K5G1 : ℕ → X7Evidence
  | 0 => x7Wedge27D1K5G1C0
  | 1 => x7Wedge27D1K5G1C0
  | 2 => x7Wedge27D1K5G1C0
  | 3 => x7Wedge27D1K5G1C0
  | 4 => x7Wedge27D1K5G1C0
  | 5 => x7Wedge27D1K5G1C0
  | 6 => x7Wedge27D1K5G1C0
  | 7 => x7Wedge27D1K5G1C0
  | 8 => x7Wedge27D1K5G1C0
  | 9 => x7Wedge27D1K5G1C0
  | 10 => x7Wedge27D1K5G1C0
  | 11 => x7Wedge27D1K5G1C1
  | _ => .floor []

def x7Wedge27D2K1G2C0 : X7Evidence := .floor [(0, (1668177 / 1496)), (1, (1667871 / 1496)), (2, (1 / 2)), (6, (1 / 2)), (10, (1 / 4))]

def x7Wedge27D2K1G2C1 : X7Evidence := .floor [(0, (2906221 / 2992)), (1, (2905983 / 2992)), (2, (1 / 4)), (6, (1 / 2)), (11, (1 / 4))]

def x7Wedge27D2K1G2C2 : X7Evidence := .floor [(0, (309511 / 374)), (1, (154764 / 187)), (6, (1 / 2)), (12, (1 / 4))]

def x7Wedge27D2K1G2C3 : X7Evidence := .floor [(0, (99068 / 187)), (1, (198153 / 374)), (4, (1 / 10)), (6, (1 / 2)), (13, (1 / 5))]

def x7Wedge27D2K1G2C4 : X7Evidence := .floor [(0, (61943 / 187)), (1, (123903 / 374)), (4, (1 / 6)), (6, (1 / 2)), (14, (1 / 6))]

def x7Wedge27D2K1G2C5 : X7Evidence := .floor [(0, (247976 / 1309)), (1, (496071 / 2618)), (4, (3 / 14)), (6, (1 / 2)), (15, (1 / 7))]

def x7Wedge27D2K1G2C6 : X7Evidence := .floor [(0, (22630805 / 65913386)), (3, (5429500 / 5815887)), (4, (11573707 / 46527096)), (15, (1 / 14)), (16, (5043113 / 93054192))]

def x7Wedge27D2K1G2C7 : X7Evidence := .floor [(0, (14211035 / 37995782)), (3, (755500 / 1117523)), (4, (9008435 / 26820552)), (16, (1 / 16)), (17, (131159 / 6705138))]

def x7Wedge27D2K1G2C8 : X7Evidence := .floor [(0, (5909 / 14960)), (3, (1 / 2)), (4, (12506159 / 33000000)), (16, (981523 / 22000000)), (17, (131159 / 8250000))]

def x7Wedge27D2K1G2C9 : X7Evidence := .floor [(0, (5909 / 14960)), (3, (1 / 2)), (4, (12506159 / 33000000)), (16, (981523 / 22000000)), (17, (131159 / 8250000))]

def x7Wedge27D2K1G2 : ℕ → X7Evidence
  | 0 => x7Wedge27D2K1G2C0
  | 1 => x7Wedge27D2K1G2C0
  | 2 => x7Wedge27D2K1G2C0
  | 3 => x7Wedge27D2K1G2C1
  | 4 => x7Wedge27D2K1G2C2
  | 5 => x7Wedge27D2K1G2C3
  | 6 => x7Wedge27D2K1G2C4
  | 7 => x7Wedge27D2K1G2C5
  | 8 => x7Wedge27D2K1G2C6
  | 9 => x7Wedge27D2K1G2C7
  | 10 => x7Wedge27D2K1G2C8
  | 11 => x7Wedge27D2K1G2C9
  | _ => .floor []

def x7Wedge27D2K1G1C0 : X7Evidence := .floor [(0, (1668177 / 1496)), (1, (1667871 / 1496)), (2, (1 / 2)), (6, (1 / 2)), (10, (1 / 4))]

def x7Wedge27D2K1G1C1 : X7Evidence := .floor [(0, (309511 / 374)), (1, (154764 / 187)), (6, (1 / 2)), (11, (1 / 4))]

def x7Wedge27D2K1G1C2 : X7Evidence := .floor [(0, (61943 / 187)), (1, (123903 / 374)), (4, (1 / 6)), (6, (1 / 2)), (12, (1 / 6))]

def x7Wedge27D2K1G1C3 : X7Evidence := .floor [(0, (62147 / 748)), (1, (62181 / 748)), (4, (1 / 4)), (6, (1 / 2)), (13, (1 / 8))]

def x7Wedge27D2K1G1C4 : X7Evidence := .shell [(0, (5953819 / 54400)), (1, (5910759 / 54400)), (3, (7 / 4))] [[(1, (3611 / 29920)), (3, (1 / 4))], [(0, (2099433 / 699682)), (3, (142800 / 349841)), (4, (6361379 / 1399364)), (5, (2163287 / 1399364)), (7, (4833533 / 699682))], [(1, (13403 / 5984)), (3, (5 / 4)), (5, 1), (6, 1)], [(1, (50625 / 124294)), (2, (2448 / 62147)), (4, (1309983 / 248588)), (5, (1061395 / 248588)), (7, (181545 / 124294))]]

def x7Wedge27D2K1G1C5 : X7Evidence := .floor [(0, (5909 / 14960)), (3, (1 / 2)), (4, (12506159 / 33000000)), (13, (693841 / 13200000)), (14, (131159 / 16500000))]

def x7Wedge27D2K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge27D2K1G1C0
  | 1 => x7Wedge27D2K1G1C0
  | 2 => x7Wedge27D2K1G1C0
  | 3 => x7Wedge27D2K1G1C1
  | 4 => x7Wedge27D2K1G1C1
  | 5 => x7Wedge27D2K1G1C2
  | 6 => x7Wedge27D2K1G1C2
  | 7 => x7Wedge27D2K1G1C3
  | 8 => x7Wedge27D2K1G1C3
  | 9 => x7Wedge27D2K1G1C4
  | 10 => x7Wedge27D2K1G1C4
  | 11 => x7Wedge27D2K1G1C5
  | _ => .floor []

def x7Wedge27D2K2G2C0 : X7Evidence := .floor [(0, (9375 / 45958)), (4, (11413 / 45958)), (6, (11515 / 45958)), (10, (51 / 91916))]

def x7Wedge27D2K2G2C1 : X7Evidence := .floor [(0, (12299919 / 60356164)), (3, (10200 / 15089041)), (4, (14966641 / 60356164)), (6, (15129841 / 60356164)), (11, (10200 / 15089041))]

def x7Wedge27D2K2G2C2 : X7Evidence := .floor [(0, (4799919 / 23589764)), (3, (10200 / 5897441)), (4, (5836241 / 23589764)), (6, (5917841 / 23589764)), (12, (5100 / 5897441))]

def x7Wedge27D2K2G2C3 : X7Evidence := .floor [(0, (6899757 / 34002892)), (3, (30600 / 8500723)), (4, (8378323 / 34002892)), (6, (8541523 / 34002892)), (13, (10200 / 8500723))]

def x7Wedge27D2K2G2C4 : X7Evidence := .floor [(0, (1049919 / 5206564)), (3, (10200 / 1301641)), (4, (1271041 / 5206564)), (6, (1311841 / 5206564)), (14, (2550 / 1301641))]

def x7Wedge27D2K2G2C5 : X7Evidence := .floor [(0, (13629 / 62444)), (3, (10200 / 171721)), (4, (165601 / 686884)), (6, (157441 / 686884)), (14, (510 / 171721))]

def x7Wedge27D2K2G2C6 : X7Evidence := .floor [(0, (13629 / 62444)), (3, (10200 / 171721)), (4, (165601 / 686884)), (6, (157441 / 686884)), (14, (510 / 171721))]

def x7Wedge27D2K2G2C7 : X7Evidence := .floor [(0, (13629 / 62444)), (3, (10200 / 171721)), (4, (165601 / 686884)), (6, (157441 / 686884)), (14, (510 / 171721))]

def x7Wedge27D2K2G2 : ℕ → X7Evidence
  | 0 => x7Wedge27D2K2G2C0
  | 1 => x7Wedge27D2K2G2C0
  | 2 => x7Wedge27D2K2G2C0
  | 3 => x7Wedge27D2K2G2C0
  | 4 => x7Wedge27D2K2G2C0
  | 5 => x7Wedge27D2K2G2C1
  | 6 => x7Wedge27D2K2G2C2
  | 7 => x7Wedge27D2K2G2C3
  | 8 => x7Wedge27D2K2G2C4
  | 9 => x7Wedge27D2K2G2C5
  | 10 => x7Wedge27D2K2G2C6
  | 11 => x7Wedge27D2K2G2C7
  | _ => .floor []

def x7Wedge27D2K2G1C0 : X7Evidence := .floor [(0, (9375 / 45958)), (4, (11413 / 45958)), (6, (11515 / 45958)), (10, (51 / 91916))]

def x7Wedge27D2K2G1C1 : X7Evidence := .floor [(0, (4799919 / 23589764)), (3, (10200 / 5897441)), (4, (5836241 / 23589764)), (6, (5917841 / 23589764)), (11, (5100 / 5897441))]

def x7Wedge27D2K2G1C2 : X7Evidence := .floor [(0, (1049919 / 5206564)), (3, (10200 / 1301641)), (4, (1271041 / 5206564)), (6, (1311841 / 5206564)), (12, (2550 / 1301641))]

def x7Wedge27D2K2G1C3 : X7Evidence := .floor [(0, (13629 / 62444)), (3, (10200 / 171721)), (4, (165601 / 686884)), (6, (157441 / 686884)), (12, (510 / 171721))]

def x7Wedge27D2K2G1C4 : X7Evidence := .floor [(0, (13629 / 62444)), (3, (10200 / 171721)), (4, (165601 / 686884)), (6, (157441 / 686884)), (12, (510 / 171721))]

def x7Wedge27D2K2G1 : ℕ → X7Evidence
  | 0 => x7Wedge27D2K2G1C0
  | 1 => x7Wedge27D2K2G1C0
  | 2 => x7Wedge27D2K2G1C0
  | 3 => x7Wedge27D2K2G1C0
  | 4 => x7Wedge27D2K2G1C0
  | 5 => x7Wedge27D2K2G1C1
  | 6 => x7Wedge27D2K2G1C1
  | 7 => x7Wedge27D2K2G1C2
  | 8 => x7Wedge27D2K2G1C2
  | 9 => x7Wedge27D2K2G1C3
  | 10 => x7Wedge27D2K2G1C3
  | 11 => x7Wedge27D2K2G1C4
  | _ => .floor []

def x7Wedge27D3K1G3C0 : X7Evidence := .floor [(0, (432581 / 561)), (1, (144171 / 187)), (6, (1 / 3)), (10, (1 / 6))]

def x7Wedge27D3K1G3C1 : X7Evidence := .floor [(0, (246956 / 561)), (1, (82296 / 187)), (4, (1 / 9)), (6, (1 / 3)), (11, (1 / 9))]

def x7Wedge27D3K1G3C2 : X7Evidence := .floor [(0, (308287 / 1122)), (1, (102717 / 374)), (4, (1 / 6)), (6, (1 / 3)), (12, (1 / 12))]

def x7Wedge27D3K1G3C3 : X7Evidence := .floor [(0, (98456 / 561)), (1, (32796 / 187)), (4, (1 / 5)), (6, (1 / 3)), (13, (1 / 15))]

def x7Wedge27D3K1G3C4 : X7Evidence := .floor [(0, (61331 / 561)), (1, (20421 / 187)), (4, (2 / 9)), (6, (1 / 3)), (14, (1 / 18))]

def x7Wedge27D3K1G3C5 : X7Evidence := .floor [(0, (243692 / 3927)), (1, (81072 / 1309)), (4, (5 / 21)), (6, (1 / 3)), (15, (1 / 21))]

def x7Wedge27D3K1G3C6 : X7Evidence := .floor [(0, (11779465 / 32956693)), (3, (4742000 / 5815887)), (4, (779033 / 3877258)), (15, (1 / 21)), (16, (432371 / 23263548))]

def x7Wedge27D3K1G3C7 : X7Evidence := .floor [(0, (1403 / 3740)), (3, (2 / 3)), (4, (675351 / 2750000)), (15, (12149 / 687500)), (16, (432371 / 16500000))]

def x7Wedge27D3K1G3C8 : X7Evidence := .floor [(0, (1403 / 3740)), (3, (2 / 3)), (4, (675351 / 2750000)), (15, (12149 / 687500)), (16, (432371 / 16500000))]

def x7Wedge27D3K1G3C9 : X7Evidence := .floor [(0, (1403 / 3740)), (3, (2 / 3)), (4, (675351 / 2750000)), (15, (12149 / 687500)), (16, (432371 / 16500000))]

def x7Wedge27D3K1G3 : ℕ → X7Evidence
  | 0 => x7Wedge27D3K1G3C0
  | 1 => x7Wedge27D3K1G3C0
  | 2 => x7Wedge27D3K1G3C0
  | 3 => x7Wedge27D3K1G3C1
  | 4 => x7Wedge27D3K1G3C2
  | 5 => x7Wedge27D3K1G3C3
  | 6 => x7Wedge27D3K1G3C4
  | 7 => x7Wedge27D3K1G3C5
  | 8 => x7Wedge27D3K1G3C6
  | 9 => x7Wedge27D3K1G3C7
  | 10 => x7Wedge27D3K1G3C8
  | 11 => x7Wedge27D3K1G3C9
  | _ => .floor []

def x7Wedge27D3K1G1C0 : X7Evidence := .floor [(0, (246956 / 561)), (1, (82296 / 187)), (4, (1 / 9)), (6, (1 / 3)), (10, (1 / 9))]

def x7Wedge27D3K1G1C1 : X7Evidence := .floor [(0, (61331 / 561)), (1, (20421 / 187)), (4, (2 / 9)), (6, (1 / 3)), (11, (1 / 18))]

def x7Wedge27D3K1G1C2 : X7Evidence := .floor [(0, (399892 / 3352569)), (3, (54400 / 3352569)), (4, (2571287 / 10057707)), (6, (1 / 3)), (12, (390641 / 10057707))]

def x7Wedge27D3K1G1C3 : X7Evidence := .floor [(0, (2299379 / 9608907)), (3, (312800 / 9608907)), (4, (8827625 / 28826721)), (6, (2031046 / 9608907)), (12, (390641 / 28826721))]

def x7Wedge27D3K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge27D3K1G1C0
  | 1 => x7Wedge27D3K1G1C0
  | 2 => x7Wedge27D3K1G1C0
  | 3 => x7Wedge27D3K1G1C0
  | 4 => x7Wedge27D3K1G1C1
  | 5 => x7Wedge27D3K1G1C1
  | 6 => x7Wedge27D3K1G1C1
  | 7 => x7Wedge27D3K1G1C2
  | 8 => x7Wedge27D3K1G1C2
  | 9 => x7Wedge27D3K1G1C2
  | 10 => x7Wedge27D3K1G1C3
  | 11 => x7Wedge27D3K1G1C3
  | _ => .floor []

def x7Wedge27D4K1G4C0 : X7Evidence := .floor [(0, (3599973 / 17607788)), (3, (3400 / 4401947)), (4, (4388347 / 17607788)), (6, (1 / 4)), (10, (1700 / 4401947))]

def x7Wedge27D4K1G4C1 : X7Evidence := .floor [(0, (6299919 / 30823364)), (3, (10200 / 7705841)), (4, (7678641 / 30823364)), (6, (1 / 4)), (11, (3400 / 7705841))]

def x7Wedge27D4K1G4C2 : X7Evidence := .floor [(0, (449991 / 2202596)), (3, (3400 / 1651947)), (4, (1645147 / 6607788)), (6, (1 / 4)), (12, (850 / 1651947))]

def x7Wedge27D4K1G4C3 : X7Evidence := .floor [(0, (899973 / 4407788)), (3, (3400 / 1101947)), (4, (1096507 / 4407788)), (6, (1 / 4)), (13, (680 / 1101947))]

def x7Wedge27D4K1G4C4 : X7Evidence := .floor [(0, (163629 / 802124)), (3, (10200 / 2205841)), (4, (2192241 / 8823364)), (6, (1 / 4)), (14, (1700 / 2205841))]

def x7Wedge27D4K1G4C5 : X7Evidence := .floor [(0, (33331 / 163636)), (3, (23800 / 3313629)), (4, (3286429 / 13254516)), (6, (1 / 4)), (15, (3400 / 3313629))]

def x7Wedge27D4K1G4C6 : X7Evidence := .floor [(0, (48045985 / 131826772)), (3, (4398250 / 5815887)), (4, (16471481 / 93054192)), (15, (1 / 28)), (16, (145339 / 186108384))]

def x7Wedge27D4K1G4C7 : X7Evidence := .floor [(0, (10927 / 29920)), (3, (3 / 4)), (4, (11806477 / 66000000)), (15, (568523 / 16500000)), (16, (145339 / 132000000))]

def x7Wedge27D4K1G4C8 : X7Evidence := .floor [(0, (10927 / 29920)), (3, (3 / 4)), (4, (11806477 / 66000000)), (15, (568523 / 16500000)), (16, (145339 / 132000000))]

def x7Wedge27D4K1G4C9 : X7Evidence := .floor [(0, (10927 / 29920)), (3, (3 / 4)), (4, (11806477 / 66000000)), (15, (568523 / 16500000)), (16, (145339 / 132000000))]

def x7Wedge27D4K1G4 : ℕ → X7Evidence
  | 0 => x7Wedge27D4K1G4C0
  | 1 => x7Wedge27D4K1G4C0
  | 2 => x7Wedge27D4K1G4C0
  | 3 => x7Wedge27D4K1G4C1
  | 4 => x7Wedge27D4K1G4C2
  | 5 => x7Wedge27D4K1G4C3
  | 6 => x7Wedge27D4K1G4C4
  | 7 => x7Wedge27D4K1G4C5
  | 8 => x7Wedge27D4K1G4C6
  | 9 => x7Wedge27D4K1G4C7
  | 10 => x7Wedge27D4K1G4C8
  | 11 => x7Wedge27D4K1G4C9
  | _ => .floor []

def x7Wedge27D4K1G1C0 : X7Evidence := .floor [(0, (449991 / 2202596)), (3, (3400 / 1651947)), (4, (1645147 / 6607788)), (6, (1 / 4)), (10, (850 / 1651947))]

def x7Wedge27D4K1G1C1 : X7Evidence := .floor [(0, (224973 / 1107788)), (3, (200 / 16291)), (4, (16091 / 65164)), (6, (1 / 4)), (11, (25 / 16291))]

def x7Wedge27D4K1G1C2 : X7Evidence := .floor [(0, (524757 / 2437292)), (3, (30600 / 609323)), (4, (599123 / 2437292)), (6, (568523 / 2437292)), (11, (1275 / 609323))]

def x7Wedge27D4K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge27D4K1G1C0
  | 1 => x7Wedge27D4K1G1C0
  | 2 => x7Wedge27D4K1G1C0
  | 3 => x7Wedge27D4K1G1C0
  | 4 => x7Wedge27D4K1G1C0
  | 5 => x7Wedge27D4K1G1C1
  | 6 => x7Wedge27D4K1G1C1
  | 7 => x7Wedge27D4K1G1C1
  | 8 => x7Wedge27D4K1G1C1
  | 9 => x7Wedge27D4K1G1C2
  | 10 => x7Wedge27D4K1G1C2
  | 11 => x7Wedge27D4K1G1C2
  | _ => .floor []

def x7Wedge27D4K1G2C0 : X7Evidence := .floor [(0, (3599973 / 17607788)), (3, (3400 / 4401947)), (4, (4388347 / 17607788)), (6, (1 / 4)), (10, (1700 / 4401947))]

def x7Wedge27D4K1G2C1 : X7Evidence := .floor [(0, (449991 / 2202596)), (3, (3400 / 1651947)), (4, (1645147 / 6607788)), (6, (1 / 4)), (11, (850 / 1651947))]

def x7Wedge27D4K1G2C2 : X7Evidence := .floor [(0, (163629 / 802124)), (3, (10200 / 2205841)), (4, (2192241 / 8823364)), (6, (1 / 4)), (12, (1700 / 2205841))]

def x7Wedge27D4K1G2C3 : X7Evidence := .floor [(0, (224973 / 1107788)), (3, (200 / 16291)), (4, (16091 / 65164)), (6, (1 / 4)), (13, (25 / 16291))]

def x7Wedge27D4K1G2C4 : X7Evidence := .floor [(0, (524757 / 2437292)), (3, (30600 / 609323)), (4, (599123 / 2437292)), (6, (568523 / 2437292)), (13, (1275 / 609323))]

def x7Wedge27D4K1G2C5 : X7Evidence := .floor [(0, (524757 / 2437292)), (3, (30600 / 609323)), (4, (599123 / 2437292)), (6, (568523 / 2437292)), (13, (1275 / 609323))]

def x7Wedge27D4K1G2 : ℕ → X7Evidence
  | 0 => x7Wedge27D4K1G2C0
  | 1 => x7Wedge27D4K1G2C0
  | 2 => x7Wedge27D4K1G2C0
  | 3 => x7Wedge27D4K1G2C1
  | 4 => x7Wedge27D4K1G2C1
  | 5 => x7Wedge27D4K1G2C2
  | 6 => x7Wedge27D4K1G2C2
  | 7 => x7Wedge27D4K1G2C3
  | 8 => x7Wedge27D4K1G2C3
  | 9 => x7Wedge27D4K1G2C4
  | 10 => x7Wedge27D4K1G2C4
  | 11 => x7Wedge27D4K1G2C5
  | _ => .floor []

def x7Wedge27D5K1G5C0 : X7Evidence := .floor [(0, (8516687 / 748000)), (1, (8344107 / 748000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge27D5K1G5C1 : X7Evidence := .floor [(0, (8516687 / 748000)), (1, (8344107 / 748000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge27D5K1G5C2 : X7Evidence := .floor [(0, (8516687 / 748000)), (1, (8344107 / 748000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge27D5K1G5C3 : X7Evidence := .floor [(0, (8516687 / 748000)), (1, (8344107 / 748000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge27D5K1G5C4 : X7Evidence := .floor [(0, (8516687 / 748000)), (1, (8344107 / 748000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge27D5K1G5C5 : X7Evidence := .floor [(0, (8516687 / 748000)), (1, (8344107 / 748000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge27D5K1G5C6 : X7Evidence := .floor [(0, (8516687 / 748000)), (1, (8344107 / 748000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge27D5K1G5C7 : X7Evidence := .floor [(0, (8516687 / 748000)), (1, (8344107 / 748000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge27D5K1G5C8 : X7Evidence := .floor [(0, (8516687 / 748000)), (1, (8344107 / 748000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge27D5K1G5C9 : X7Evidence := .floor [(0, (8516687 / 748000)), (1, (8344107 / 748000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge27D5K1G5 : ℕ → X7Evidence
  | 0 => x7Wedge27D5K1G5C0
  | 1 => x7Wedge27D5K1G5C0
  | 2 => x7Wedge27D5K1G5C0
  | 3 => x7Wedge27D5K1G5C1
  | 4 => x7Wedge27D5K1G5C2
  | 5 => x7Wedge27D5K1G5C3
  | 6 => x7Wedge27D5K1G5C4
  | 7 => x7Wedge27D5K1G5C5
  | 8 => x7Wedge27D5K1G5C6
  | 9 => x7Wedge27D5K1G5C7
  | 10 => x7Wedge27D5K1G5C8
  | 11 => x7Wedge27D5K1G5C9
  | _ => .floor []

def x7Wedge27D5K1G1C0 : X7Evidence := .floor [(0, (8516687 / 748000)), (1, (8344107 / 748000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge27D5K1G1C1 : X7Evidence := .floor [(0, (8516687 / 748000)), (1, (8344107 / 748000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge27D5K1G1C2 : X7Evidence := .floor [(0, (8516687 / 748000)), (1, (8344107 / 748000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge27D5K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge27D5K1G1C0
  | 1 => x7Wedge27D5K1G1C0
  | 2 => x7Wedge27D5K1G1C0
  | 3 => x7Wedge27D5K1G1C0
  | 4 => x7Wedge27D5K1G1C0
  | 5 => x7Wedge27D5K1G1C0
  | 6 => x7Wedge27D5K1G1C1
  | 7 => x7Wedge27D5K1G1C1
  | 8 => x7Wedge27D5K1G1C1
  | 9 => x7Wedge27D5K1G1C1
  | 10 => x7Wedge27D5K1G1C1
  | 11 => x7Wedge27D5K1G1C2
  | _ => .floor []

def x7Wedge27Cases : X7Type → ℕ → X7Evidence
  | ⟨1, 1, 0⟩ => x7Wedge27D1K1G1
  | ⟨1, 2, 0⟩ => x7Wedge27D1K2G1
  | ⟨1, 3, 0⟩ => x7Wedge27D1K3G1
  | ⟨1, 4, 0⟩ => x7Wedge27D1K4G1
  | ⟨1, 5, 0⟩ => x7Wedge27D1K5G1
  | ⟨2, 1, 0⟩ => x7Wedge27D2K1G2
  | ⟨2, 1, 1⟩ => x7Wedge27D2K1G1
  | ⟨2, 2, 0⟩ => x7Wedge27D2K2G2
  | ⟨2, 2, 1⟩ => x7Wedge27D2K2G1
  | ⟨3, 1, 0⟩ => x7Wedge27D3K1G3
  | ⟨3, 1, 1⟩ => x7Wedge27D3K1G1
  | ⟨3, 1, 2⟩ => x7Wedge27D3K1G1
  | ⟨4, 1, 0⟩ => x7Wedge27D4K1G4
  | ⟨4, 1, 1⟩ => x7Wedge27D4K1G1
  | ⟨4, 1, 2⟩ => x7Wedge27D4K1G2
  | ⟨4, 1, 3⟩ => x7Wedge27D4K1G1
  | ⟨5, 1, 0⟩ => x7Wedge27D5K1G5
  | ⟨5, 1, 1⟩ => x7Wedge27D5K1G1
  | ⟨5, 1, 2⟩ => x7Wedge27D5K1G1
  | ⟨5, 1, 3⟩ => x7Wedge27D5K1G1
  | ⟨5, 1, 4⟩ => x7Wedge27D5K1G1
  | _ => fun _ => .floor []

theorem x7Wedge27Cases_ok : ∀ ty ∈ x7Types, ∀ q ≤ 11,
    (x7Wedge27Cases ty q).ok x7Wedge27Cell ty q = true := by
  intro ty hty q hq
  simp only [x7Types, List.mem_cons, List.not_mem_nil, or_false] at hty
  rcases hty with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> interval_cases q <;> decide +kernel

def x7Wedge27Strip : X7Strip x7Types := ⟨x7Wedge27Cell, x7Wedge27Cases, x7Wedge27Cases_ok⟩

end Erdos361.Certificates.Row24Signed
