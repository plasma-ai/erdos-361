module

public import Erdos361.Certificates.Row24Signed.X7Checker
import Mathlib.Tactic.IntervalCases

/-! # Donor cuts for the lower packing reduction -/

@[expose] public section

namespace Erdos361.Certificates.Row24Signed

def x7Reduce10Cell : Cell := ⟨(61463 / 140000), (11533 / 26250), (18 / 77), (-24 / 77), (-43623263 / 139000000), (3297 / 3475), 0⟩

def x7Reduce10D1K2G1C0 : X7Evidence := .floor [(1, (5625 / 14717)), (2, 1), (4, (43762 / 103019)), (6, (54092 / 103019)), (10, (5165 / 206038))]

def x7Reduce10D1K2G1C1 : X7Evidence := .floor [(0, (6136448 / 32109)), (1, (2050533 / 10703)), (2, (5 / 6)), (6, (2 / 3)), (11, (1 / 6))]

def x7Reduce10D1K2G1C2 : X7Evidence := .floor [(0, (4570784 / 32109)), (1, (1528089 / 10703)), (2, (2 / 3)), (6, (2 / 3)), (12, (1 / 6))]

def x7Reduce10D1K2G1C3 : X7Evidence := .floor [(0, (3005120 / 32109)), (1, (1005645 / 10703)), (2, (1 / 2)), (6, (2 / 3)), (13, (1 / 6))]

def x7Reduce10D1K2G1C4 : X7Evidence := .floor [(0, (1439456 / 32109)), (1, (483201 / 10703)), (2, (1 / 3)), (6, (2 / 3)), (14, (1 / 6))]

def x7Reduce10D1K2G1C5 : X7Evidence := .floor [(1, (114650015 / 65427439)), (3, (7664000 / 3294907)), (5, (5172022 / 9884721)), (14, (980153 / 6589814)), (15, (2763235 / 9884721))]

def x7Reduce10D1K2G1C6 : X7Evidence := .floor [(0, (18632105 / 457325429)), (3, (10044750 / 23030777)), (4, (7103473 / 23030777)), (14, (499439 / 46061554)), (15, (174417 / 3290111))]

def x7Reduce10D1K2G1C7 : X7Evidence := .floor [(0, (18632105 / 457325429)), (3, (10044750 / 23030777)), (4, (7103473 / 23030777)), (14, (499439 / 46061554)), (15, (174417 / 3290111))]

def x7Reduce10D1K2G1 : ℕ → X7Evidence
  | 0 => x7Reduce10D1K2G1C0
  | 1 => x7Reduce10D1K2G1C0
  | 2 => x7Reduce10D1K2G1C0
  | 3 => x7Reduce10D1K2G1C0
  | 4 => x7Reduce10D1K2G1C0
  | 5 => x7Reduce10D1K2G1C1
  | 6 => x7Reduce10D1K2G1C2
  | 7 => x7Reduce10D1K2G1C3
  | 8 => x7Reduce10D1K2G1C4
  | 9 => x7Reduce10D1K2G1C5
  | 10 => x7Reduce10D1K2G1C6
  | 11 => x7Reduce10D1K2G1C7
  | _ => .floor []

def x7Reduce10D1K5G1C0 : X7Evidence := .floor [(0, (374059 / 382250)), (1, (349293 / 382250)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce10D1K5G1C1 : X7Evidence := .floor [(0, (374059 / 382250)), (1, (349293 / 382250)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce10D1K5G1 : ℕ → X7Evidence
  | 0 => x7Reduce10D1K5G1C0
  | 1 => x7Reduce10D1K5G1C0
  | 2 => x7Reduce10D1K5G1C0
  | 3 => x7Reduce10D1K5G1C0
  | 4 => x7Reduce10D1K5G1C0
  | 5 => x7Reduce10D1K5G1C0
  | 6 => x7Reduce10D1K5G1C0
  | 7 => x7Reduce10D1K5G1C0
  | 8 => x7Reduce10D1K5G1C0
  | 9 => x7Reduce10D1K5G1C0
  | 10 => x7Reduce10D1K5G1C0
  | 11 => x7Reduce10D1K5G1C1
  | _ => .floor []

def x7Reduce10D2K1G2C0 : X7Evidence := .floor [(0, (6064816 / 10703)), (1, (12133941 / 21406)), (2, (1 / 2)), (6, (1 / 2)), (10, (1 / 4))]

def x7Reduce10D2K1G2C1 : X7Evidence := .floor [(0, (5281984 / 10703)), (1, (10566609 / 21406)), (2, (1 / 4)), (6, (1 / 2)), (11, (1 / 4))]

def x7Reduce10D2K1G2C2 : X7Evidence := .floor [(0, (4624 / 11)), (1, (9249 / 22)), (6, (1 / 2)), (12, (1 / 4))]

def x7Reduce10D2K1G2C3 : X7Evidence := .floor [(0, (411736 / 1529)), (1, (823611 / 3058)), (4, (1 / 10)), (6, (1 / 2)), (13, (1 / 5))]

def x7Reduce10D2K1G2C4 : X7Evidence := .floor [(0, (257736 / 1529)), (1, (515611 / 3058)), (4, (1 / 6)), (6, (1 / 2)), (14, (1 / 6))]

def x7Reduce10D2K1G2C5 : X7Evidence := .floor [(0, (147736 / 1529)), (1, (295611 / 3058)), (4, (3 / 14)), (6, (1 / 2)), (15, (1 / 7))]

def x7Reduce10D2K1G2C6 : X7Evidence := .floor [(0, (65236 / 1529)), (1, (130611 / 3058)), (4, (1 / 4)), (6, (1 / 2)), (16, (1 / 8))]

def x7Reduce10D2K1G2C7 : X7Evidence := .floor [(1, (70220665 / 111465629)), (3, (6416500 / 5613377)), (4, (31268065 / 134721048)), (16, (1 / 16)), (17, (2406541 / 33680262))]

def x7Reduce10D2K1G2C8 : X7Evidence := .floor [(1, (1517 / 76450)), (3, (1 / 2)), (4, (89031541 / 231000000)), (16, (2405377 / 154000000)), (17, (2406541 / 57750000))]

def x7Reduce10D2K1G2C9 : X7Evidence := .floor [(1, (1517 / 76450)), (3, (1 / 2)), (4, (89031541 / 231000000)), (16, (2405377 / 154000000)), (17, (2406541 / 57750000))]

def x7Reduce10D2K1G2 : ℕ → X7Evidence
  | 0 => x7Reduce10D2K1G2C0
  | 1 => x7Reduce10D2K1G2C0
  | 2 => x7Reduce10D2K1G2C0
  | 3 => x7Reduce10D2K1G2C1
  | 4 => x7Reduce10D2K1G2C2
  | 5 => x7Reduce10D2K1G2C3
  | 6 => x7Reduce10D2K1G2C4
  | 7 => x7Reduce10D2K1G2C5
  | 8 => x7Reduce10D2K1G2C6
  | 9 => x7Reduce10D2K1G2C7
  | 10 => x7Reduce10D2K1G2C8
  | 11 => x7Reduce10D2K1G2C9
  | _ => .floor []

def x7Reduce10D2K1G1C0 : X7Evidence := .floor [(0, (6064816 / 10703)), (1, (12133941 / 21406)), (2, (1 / 2)), (6, (1 / 2)), (10, (1 / 4))]

def x7Reduce10D2K1G1C1 : X7Evidence := .floor [(0, (4624 / 11)), (1, (9249 / 22)), (6, (1 / 2)), (11, (1 / 4))]

def x7Reduce10D2K1G1C2 : X7Evidence := .floor [(0, (257736 / 1529)), (1, (515611 / 3058)), (4, (1 / 6)), (6, (1 / 2)), (12, (1 / 6))]

def x7Reduce10D2K1G1C3 : X7Evidence := .floor [(0, (65236 / 1529)), (1, (130611 / 3058)), (4, (1 / 4)), (6, (1 / 2)), (13, (1 / 8))]

def x7Reduce10D2K1G1C4 : X7Evidence := .shell [(0, (762983 / 27800)), (1, (781341 / 27800)), (3, (7 / 4))] [[(1, (50167 / 152900)), (3, (1 / 4))], [(0, (200378983 / 127346518)), (3, (1195775 / 458081)), (4, (6311989 / 1832324)), (5, (815017 / 1832324)), (7, (8346603 / 916162))], [(1, (100207 / 30580)), (3, (5 / 4)), (5, 1), (6, 1)], [(1, (13125 / 24197)), (2, (8421 / 48394)), (4, (258279 / 48394)), (5, (209885 / 48394)), (7, (32085 / 24197))]]

def x7Reduce10D2K1G1C5 : X7Evidence := .floor [(1, (1517 / 76450)), (3, (1 / 2)), (4, (89031541 / 231000000)), (13, (3368459 / 92400000)), (14, (2406541 / 115500000))]

def x7Reduce10D2K1G1 : ℕ → X7Evidence
  | 0 => x7Reduce10D2K1G1C0
  | 1 => x7Reduce10D2K1G1C0
  | 2 => x7Reduce10D2K1G1C0
  | 3 => x7Reduce10D2K1G1C1
  | 4 => x7Reduce10D2K1G1C1
  | 5 => x7Reduce10D2K1G1C2
  | 6 => x7Reduce10D2K1G1C2
  | 7 => x7Reduce10D2K1G1C3
  | 8 => x7Reduce10D2K1G1C3
  | 9 => x7Reduce10D2K1G1C4
  | 10 => x7Reduce10D2K1G1C4
  | 11 => x7Reduce10D2K1G1C5
  | _ => .floor []

def x7Reduce10D2K2G2C0 : X7Evidence := .floor [(0, (175000 / 863907)), (4, (70284 / 287969)), (6, (217685 / 863907)), (10, (6833 / 3455628))]

def x7Reduce10D2K2G2C1 : X7Evidence := .floor [(0, (3920625569 / 19619950636)), (3, (170825 / 70575362)), (4, (34262731 / 141150724)), (6, (35629331 / 141150724)), (11, (170825 / 70575362))]

def x7Reduce10D2K2G2C2 : X7Evidence := .floor [(0, (1488125569 / 7611643336)), (3, (170825 / 27380012)), (4, (13177531 / 54760024)), (6, (13860831 / 54760024)), (12, (170825 / 54760024))]

def x7Reduce10D2K2G2C3 : X7Evidence := .floor [(0, (2031876707 / 10826622708)), (3, (170825 / 12981562)), (4, (6149131 / 25963124)), (6, (19813993 / 77889372)), (13, (170825 / 38944686))]

def x7Reduce10D2K2G2C4 : X7Evidence := .floor [(0, (271875569 / 1607489686)), (3, (170825 / 5782337)), (4, (2634931 / 11564674)), (6, (2976581 / 11564674)), (14, (170825 / 23129348))]

def x7Reduce10D2K2G2C5 : X7Evidence := .floor [(1, (30750535 / 102257991)), (3, (1118000 / 1404459)), (4, (551965 / 5149683)), (14, (2298859 / 61796196)), (15, (22963 / 2207007))]

def x7Reduce10D2K2G2C6 : X7Evidence := .floor [(1, (306773685 / 1371496181)), (3, (148118000 / 207204459)), (4, (9981694 / 69068153)), (14, (25926557 / 828817836)), (15, (114815 / 29600637))]

def x7Reduce10D2K2G2C7 : X7Evidence := .floor [(1, (306773685 / 1371496181)), (3, (148118000 / 207204459)), (4, (9981694 / 69068153)), (14, (25926557 / 828817836)), (15, (114815 / 29600637))]

def x7Reduce10D2K2G2 : ℕ → X7Evidence
  | 0 => x7Reduce10D2K2G2C0
  | 1 => x7Reduce10D2K2G2C0
  | 2 => x7Reduce10D2K2G2C0
  | 3 => x7Reduce10D2K2G2C0
  | 4 => x7Reduce10D2K2G2C0
  | 5 => x7Reduce10D2K2G2C1
  | 6 => x7Reduce10D2K2G2C2
  | 7 => x7Reduce10D2K2G2C3
  | 8 => x7Reduce10D2K2G2C4
  | 9 => x7Reduce10D2K2G2C5
  | 10 => x7Reduce10D2K2G2C6
  | 11 => x7Reduce10D2K2G2C7
  | _ => .floor []

def x7Reduce10D2K2G1C0 : X7Evidence := .floor [(0, (175000 / 863907)), (4, (70284 / 287969)), (6, (217685 / 863907)), (10, (6833 / 3455628))]

def x7Reduce10D2K2G1C1 : X7Evidence := .floor [(0, (1488125569 / 7611643336)), (3, (170825 / 27380012)), (4, (13177531 / 54760024)), (6, (13860831 / 54760024)), (11, (170825 / 54760024))]

def x7Reduce10D2K2G1C2 : X7Evidence := .floor [(0, (271875569 / 1607489686)), (3, (170825 / 5782337)), (4, (2634931 / 11564674)), (6, (2976581 / 11564674)), (12, (170825 / 23129348))]

def x7Reduce10D2K2G1C3 : X7Evidence := .shell [(0, (762983 / 27800)), (1, (781341 / 27800)), (3, (7 / 4))] [[(1, (50167 / 152900)), (3, (1 / 4))], [(0, (200378983 / 127346518)), (3, (1195775 / 458081)), (4, (8144313 / 1832324)), (5, (6311989 / 1832324)), (7, (8346603 / 916162))], [(1, (91875 / 79946)), (2, (58947 / 159892)), (5, (64703 / 79946)), (6, (255081 / 79946)), (7, (285567 / 39973))], [(1, (13125 / 24197)), (2, (8421 / 48394)), (4, (113097 / 48394)), (5, (258279 / 48394)), (7, (32085 / 24197))]]

def x7Reduce10D2K2G1C4 : X7Evidence := .floor [(1, (306773685 / 1371496181)), (3, (148118000 / 207204459)), (4, (9981694 / 69068153)), (12, (9177989 / 276272612)), (13, (114815 / 59201274))]

def x7Reduce10D2K2G1 : ℕ → X7Evidence
  | 0 => x7Reduce10D2K2G1C0
  | 1 => x7Reduce10D2K2G1C0
  | 2 => x7Reduce10D2K2G1C0
  | 3 => x7Reduce10D2K2G1C0
  | 4 => x7Reduce10D2K2G1C0
  | 5 => x7Reduce10D2K2G1C1
  | 6 => x7Reduce10D2K2G1C1
  | 7 => x7Reduce10D2K2G1C2
  | 8 => x7Reduce10D2K2G1C2
  | 9 => x7Reduce10D2K2G1C3
  | 10 => x7Reduce10D2K2G1C3
  | 11 => x7Reduce10D2K2G1C4
  | _ => .floor []

def x7Reduce10D3K1G3C0 : X7Evidence := .floor [(0, (1788112 / 4587)), (1, (595852 / 1529)), (6, (1 / 3)), (10, (1 / 6))]

def x7Reduce10D3K1G3C1 : X7Evidence := .floor [(0, (1018112 / 4587)), (1, (1017556 / 4587)), (4, (1 / 9)), (6, (1 / 3)), (11, (1 / 9))]

def x7Reduce10D3K1G3C2 : X7Evidence := .floor [(0, (633112 / 4587)), (1, (210852 / 1529)), (4, (1 / 6)), (6, (1 / 3)), (12, (1 / 12))]

def x7Reduce10D3K1G3C3 : X7Evidence := .floor [(0, (402112 / 4587)), (1, (133852 / 1529)), (4, (1 / 5)), (6, (1 / 3)), (13, (1 / 15))]

def x7Reduce10D3K1G3C4 : X7Evidence := .floor [(0, (82704 / 1529)), (1, (247556 / 4587)), (4, (2 / 9)), (6, (1 / 3)), (14, (1 / 18))]

def x7Reduce10D3K1G3C5 : X7Evidence := .floor [(0, (138112 / 4587)), (1, (45852 / 1529)), (4, (5 / 21)), (6, (1 / 3)), (15, (1 / 21))]

def x7Reduce10D3K1G3C6 : X7Evidence := .floor [(0, (55612 / 4587)), (1, (18352 / 1529)), (4, (1 / 4)), (6, (1 / 3)), (16, (1 / 24))]

def x7Reduce10D3K1G3C7 : X7Evidence := .floor [(1, (39998165 / 111465629)), (3, (14437000 / 16840131)), (4, (4662193 / 22453508)), (16, (1 / 24)), (17, (118898 / 5613377))]

def x7Reduce10D3K1G3C8 : X7Evidence := .floor [(1, (6803 / 38225)), (3, (2 / 3)), (4, (4871949 / 19250000)), (16, (3207377 / 115500000)), (17, (59449 / 4812500))]

def x7Reduce10D3K1G3C9 : X7Evidence := .floor [(1, (6803 / 38225)), (3, (2 / 3)), (4, (4871949 / 19250000)), (16, (3207377 / 115500000)), (17, (59449 / 4812500))]

def x7Reduce10D3K1G3 : ℕ → X7Evidence
  | 0 => x7Reduce10D3K1G3C0
  | 1 => x7Reduce10D3K1G3C0
  | 2 => x7Reduce10D3K1G3C0
  | 3 => x7Reduce10D3K1G3C1
  | 4 => x7Reduce10D3K1G3C2
  | 5 => x7Reduce10D3K1G3C3
  | 6 => x7Reduce10D3K1G3C4
  | 7 => x7Reduce10D3K1G3C5
  | 8 => x7Reduce10D3K1G3C6
  | 9 => x7Reduce10D3K1G3C7
  | 10 => x7Reduce10D3K1G3C8
  | 11 => x7Reduce10D3K1G3C9
  | _ => .floor []

def x7Reduce10D3K1G1C0 : X7Evidence := .floor [(0, (1018112 / 4587)), (1, (1017556 / 4587)), (4, (1 / 9)), (6, (1 / 3)), (10, (1 / 9))]

def x7Reduce10D3K1G1C1 : X7Evidence := .floor [(0, (82704 / 1529)), (1, (247556 / 4587)), (4, (2 / 9)), (6, (1 / 3)), (11, (1 / 18))]

def x7Reduce10D3K1G1C2 : X7Evidence := .floor [(0, (16357468 / 347359749)), (3, (1366600 / 17492937)), (4, (4231517 / 17492937)), (6, (1 / 3)), (12, (266577 / 5830979))]

def x7Reduce10D3K1G1C3 : X7Evidence := .floor [(0, (658388087 / 5727406179)), (3, (7857950 / 41204361)), (4, (12135325 / 41204361)), (6, (6537208 / 41204361)), (12, (266577 / 13734787))]

def x7Reduce10D3K1G1 : ℕ → X7Evidence
  | 0 => x7Reduce10D3K1G1C0
  | 1 => x7Reduce10D3K1G1C0
  | 2 => x7Reduce10D3K1G1C0
  | 3 => x7Reduce10D3K1G1C0
  | 4 => x7Reduce10D3K1G1C1
  | 5 => x7Reduce10D3K1G1C1
  | 6 => x7Reduce10D3K1G1C1
  | 7 => x7Reduce10D3K1G1C2
  | 8 => x7Reduce10D3K1G1C2
  | 9 => x7Reduce10D3K1G1C2
  | 10 => x7Reduce10D3K1G1C3
  | 11 => x7Reduce10D3K1G1C3
  | _ => .floor []

def x7Reduce10D4K1G4C0 : X7Evidence := .floor [(0, (490589367 / 2429905148)), (3, (170825 / 61184662)), (4, (30250681 / 122369324)), (6, (1 / 4)), (10, (170825 / 122369324))]

def x7Reduce10D4K1G4C1 : X7Evidence := .floor [(0, (846268101 / 4231715444)), (3, (512475 / 106553986)), (4, (52593693 / 213107972)), (6, (1 / 4)), (11, (170825 / 106553986))]

def x7Reduce10D4K1G4C2 : X7Evidence := .floor [(0, (59279789 / 300301716)), (3, (170825 / 22684662)), (4, (5585753 / 22684662)), (6, (1 / 4)), (12, (170825 / 90738648))]

def x7Reduce10D4K1G4C3 : X7Evidence := .floor [(0, (115289367 / 595105148)), (3, (170825 / 14984662)), (4, (7355671 / 29969324)), (6, (1 / 4)), (13, (34165 / 14984662))]

def x7Reduce10D4K1G4C4 : X7Evidence := .floor [(0, (220768101 / 1173715444)), (3, (512475 / 29553986)), (4, (14435343 / 59107972)), (6, (1 / 4)), (14, (170825 / 59107972))]

def x7Reduce10D4K1G4C5 : X7Evidence := .floor [(0, (102208523 / 573112012)), (3, (170825 / 6184662)), (4, (20963017 / 86585268)), (6, (1 / 4)), (15, (170825 / 43292634))]

def x7Reduce10D4K1G4C6 : X7Evidence := .floor [(0, (21464367 / 136405148)), (3, (170825 / 3434662)), (4, (3263837 / 13738648)), (6, (1 / 4)), (16, (170825 / 27477296))]

def x7Reduce10D4K1G4C7 : X7Evidence := .floor [(1, (107244879 / 683200012)), (3, (721800 / 1228777)), (4, (988177 / 4915108)), (6, (266377 / 4915108)), (16, (30075 / 1228777))]

def x7Reduce10D4K1G4C8 : X7Evidence := .floor [(1, (107244879 / 683200012)), (3, (721800 / 1228777)), (4, (988177 / 4915108)), (6, (266377 / 4915108)), (16, (30075 / 1228777))]

def x7Reduce10D4K1G4C9 : X7Evidence := .floor [(1, (107244879 / 683200012)), (3, (721800 / 1228777)), (4, (988177 / 4915108)), (6, (266377 / 4915108)), (16, (30075 / 1228777))]

def x7Reduce10D4K1G4 : ℕ → X7Evidence
  | 0 => x7Reduce10D4K1G4C0
  | 1 => x7Reduce10D4K1G4C0
  | 2 => x7Reduce10D4K1G4C0
  | 3 => x7Reduce10D4K1G4C1
  | 4 => x7Reduce10D4K1G4C2
  | 5 => x7Reduce10D4K1G4C3
  | 6 => x7Reduce10D4K1G4C4
  | 7 => x7Reduce10D4K1G4C5
  | 8 => x7Reduce10D4K1G4C6
  | 9 => x7Reduce10D4K1G4C7
  | 10 => x7Reduce10D4K1G4C8
  | 11 => x7Reduce10D4K1G4C9
  | _ => .floor []

def x7Reduce10D5K1G5C0 : X7Evidence := .floor [(0, (374059 / 382250)), (1, (349293 / 382250)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce10D5K1G5C1 : X7Evidence := .floor [(0, (374059 / 382250)), (1, (349293 / 382250)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce10D5K1G5C2 : X7Evidence := .floor [(0, (374059 / 382250)), (1, (349293 / 382250)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce10D5K1G5C3 : X7Evidence := .floor [(0, (374059 / 382250)), (1, (349293 / 382250)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce10D5K1G5C4 : X7Evidence := .floor [(0, (374059 / 382250)), (1, (349293 / 382250)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce10D5K1G5C5 : X7Evidence := .floor [(0, (374059 / 382250)), (1, (349293 / 382250)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce10D5K1G5C6 : X7Evidence := .floor [(0, (374059 / 382250)), (1, (349293 / 382250)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce10D5K1G5C7 : X7Evidence := .floor [(0, (374059 / 382250)), (1, (349293 / 382250)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce10D5K1G5C8 : X7Evidence := .floor [(0, (374059 / 382250)), (1, (349293 / 382250)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce10D5K1G5C9 : X7Evidence := .floor [(0, (374059 / 382250)), (1, (349293 / 382250)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce10D5K1G5 : ℕ → X7Evidence
  | 0 => x7Reduce10D5K1G5C0
  | 1 => x7Reduce10D5K1G5C0
  | 2 => x7Reduce10D5K1G5C0
  | 3 => x7Reduce10D5K1G5C1
  | 4 => x7Reduce10D5K1G5C2
  | 5 => x7Reduce10D5K1G5C3
  | 6 => x7Reduce10D5K1G5C4
  | 7 => x7Reduce10D5K1G5C5
  | 8 => x7Reduce10D5K1G5C6
  | 9 => x7Reduce10D5K1G5C7
  | 10 => x7Reduce10D5K1G5C8
  | 11 => x7Reduce10D5K1G5C9
  | _ => .floor []

def x7Reduce10D5K1G1C0 : X7Evidence := .floor [(0, (374059 / 382250)), (1, (349293 / 382250)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce10D5K1G1C1 : X7Evidence := .floor [(0, (374059 / 382250)), (1, (349293 / 382250)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce10D5K1G1C2 : X7Evidence := .floor [(0, (374059 / 382250)), (1, (349293 / 382250)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce10D5K1G1 : ℕ → X7Evidence
  | 0 => x7Reduce10D5K1G1C0
  | 1 => x7Reduce10D5K1G1C0
  | 2 => x7Reduce10D5K1G1C0
  | 3 => x7Reduce10D5K1G1C0
  | 4 => x7Reduce10D5K1G1C0
  | 5 => x7Reduce10D5K1G1C0
  | 6 => x7Reduce10D5K1G1C1
  | 7 => x7Reduce10D5K1G1C1
  | 8 => x7Reduce10D5K1G1C1
  | 9 => x7Reduce10D5K1G1C1
  | 10 => x7Reduce10D5K1G1C1
  | 11 => x7Reduce10D5K1G1C2
  | _ => .floor []

def x7Reduce10Cases : X7Type → ℕ → X7Evidence
  | ⟨1, 2, 0⟩ => x7Reduce10D1K2G1
  | ⟨1, 5, 0⟩ => x7Reduce10D1K5G1
  | ⟨2, 1, 0⟩ => x7Reduce10D2K1G2
  | ⟨2, 1, 1⟩ => x7Reduce10D2K1G1
  | ⟨2, 2, 0⟩ => x7Reduce10D2K2G2
  | ⟨2, 2, 1⟩ => x7Reduce10D2K2G1
  | ⟨3, 1, 0⟩ => x7Reduce10D3K1G3
  | ⟨3, 1, 1⟩ => x7Reduce10D3K1G1
  | ⟨3, 1, 2⟩ => x7Reduce10D3K1G1
  | ⟨4, 1, 0⟩ => x7Reduce10D4K1G4
  | ⟨5, 1, 0⟩ => x7Reduce10D5K1G5
  | ⟨5, 1, 1⟩ => x7Reduce10D5K1G1
  | ⟨5, 1, 2⟩ => x7Reduce10D5K1G1
  | ⟨5, 1, 3⟩ => x7Reduce10D5K1G1
  | ⟨5, 1, 4⟩ => x7Reduce10D5K1G1
  | _ => fun _ => .floor []

theorem x7Reduce10Cases_ok : ∀ ty ∈ x7NonSurvivors, ∀ q ≤ 11,
    (x7Reduce10Cases ty q).ok x7Reduce10Cell ty q = true := by
  intro ty hty q hq
  simp only [x7NonSurvivors, List.mem_cons, List.not_mem_nil, or_false] at hty
  rcases hty with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> interval_cases q <;> decide +kernel

def x7Reduce10Strip : X7Strip x7NonSurvivors := ⟨x7Reduce10Cell, x7Reduce10Cases, x7Reduce10Cases_ok⟩

end Erdos361.Certificates.Row24Signed
