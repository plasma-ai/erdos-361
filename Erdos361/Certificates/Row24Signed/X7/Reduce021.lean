module

public import Erdos361.Certificates.Row24Signed.X7Checker
import Mathlib.Tactic.IntervalCases

/-! # Donor cuts for the lower packing reduction -/

@[expose] public section

namespace Erdos361.Certificates.Row24Signed

def x7Reduce21Cell : Cell := ⟨(331 / 750), (92681 / 210000), (18 / 77), (-24 / 77), (-63611 / 100000), (42 / 25), 0⟩

def x7Reduce21D1K2G1C0 : X7Evidence := .floor [(1, (45000 / 117319)), (2, 1), (4, (345509 / 821233)), (6, (432319 / 821233)), (10, (43405 / 1642466))]

def x7Reduce21D1K2G1C1 : X7Evidence := .floor [(0, (3022771 / 231)), (1, (431840 / 33)), (2, (5 / 6)), (6, (2 / 3)), (11, (1 / 6))]

def x7Reduce21D1K2G1C2 : X7Evidence := .floor [(0, (2244943 / 231)), (1, (320720 / 33)), (2, (2 / 3)), (6, (2 / 3)), (12, (1 / 6))]

def x7Reduce21D1K2G1C3 : X7Evidence := .floor [(0, (1467115 / 231)), (1, (209600 / 33)), (2, (1 / 2)), (6, (2 / 3)), (13, (1 / 6))]

def x7Reduce21D1K2G1C4 : X7Evidence := .floor [(0, (689287 / 231)), (1, (98480 / 33)), (2, (1 / 3)), (6, (2 / 3)), (14, (1 / 6))]

def x7Reduce21D1K2G1C5 : X7Evidence := .floor [(1, (14000 / 34147)), (2, (13699 / 170735)), (5, (88541 / 512205)), (6, (143337 / 170735)), (15, (129638 / 512205))]

def x7Reduce21D1K2G1C6 : X7Evidence := .floor [(0, (25449 / 713306)), (3, (71400 / 356653)), (4, (244987 / 713306)), (6, (58877 / 713306)), (15, (18611 / 356653))]

def x7Reduce21D1K2G1C7 : X7Evidence := .floor [(0, (25449 / 713306)), (3, (71400 / 356653)), (4, (244987 / 713306)), (6, (58877 / 713306)), (15, (18611 / 356653))]

def x7Reduce21D1K2G1 : ℕ → X7Evidence
  | 0 => x7Reduce21D1K2G1C0
  | 1 => x7Reduce21D1K2G1C0
  | 2 => x7Reduce21D1K2G1C0
  | 3 => x7Reduce21D1K2G1C0
  | 4 => x7Reduce21D1K2G1C0
  | 5 => x7Reduce21D1K2G1C1
  | 6 => x7Reduce21D1K2G1C2
  | 7 => x7Reduce21D1K2G1C3
  | 8 => x7Reduce21D1K2G1C4
  | 9 => x7Reduce21D1K2G1C5
  | 10 => x7Reduce21D1K2G1C6
  | 11 => x7Reduce21D1K2G1C7
  | _ => .floor []

def x7Reduce21D1K5G1C0 : X7Evidence := .floor [(0, (210161 / 2750)), (1, (42077 / 550)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce21D1K5G1C1 : X7Evidence := .floor [(0, (210161 / 2750)), (1, (42077 / 550)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce21D1K5G1 : ℕ → X7Evidence
  | 0 => x7Reduce21D1K5G1C0
  | 1 => x7Reduce21D1K5G1C0
  | 2 => x7Reduce21D1K5G1C0
  | 3 => x7Reduce21D1K5G1C0
  | 4 => x7Reduce21D1K5G1C0
  | 5 => x7Reduce21D1K5G1C0
  | 6 => x7Reduce21D1K5G1C0
  | 7 => x7Reduce21D1K5G1C0
  | 8 => x7Reduce21D1K5G1C0
  | 9 => x7Reduce21D1K5G1C0
  | 10 => x7Reduce21D1K5G1C0
  | 11 => x7Reduce21D1K5G1C1
  | _ => .floor []

def x7Reduce21D2K1G2C0 : X7Evidence := .floor [(0, (6051889 / 154)), (1, (432280 / 11)), (2, (1 / 2)), (6, (1 / 2)), (10, (1 / 4))]

def x7Reduce21D2K1G2C1 : X7Evidence := .floor [(0, (5274061 / 154)), (1, (376720 / 11)), (2, (1 / 4)), (6, (1 / 2)), (11, (1 / 4))]

def x7Reduce21D2K1G2C2 : X7Evidence := .floor [(0, (642319 / 22)), (1, (321160 / 11)), (6, (1 / 2)), (12, (1 / 4))]

def x7Reduce21D2K1G2C3 : X7Evidence := .floor [(0, (411319 / 22)), (1, (205660 / 11)), (4, (1 / 10)), (6, (1 / 2)), (13, (1 / 5))]

def x7Reduce21D2K1G2C4 : X7Evidence := .floor [(0, (257319 / 22)), (1, (128660 / 11)), (4, (1 / 6)), (6, (1 / 2)), (14, (1 / 6))]

def x7Reduce21D2K1G2C5 : X7Evidence := .floor [(0, (147319 / 22)), (1, (73660 / 11)), (4, (3 / 14)), (6, (1 / 2)), (15, (1 / 7))]

def x7Reduce21D2K1G2C6 : X7Evidence := .floor [(0, (64819 / 22)), (1, (32410 / 11)), (4, (1 / 4)), (6, (1 / 2)), (16, (1 / 8))]

def x7Reduce21D2K1G2C7 : X7Evidence := .floor [(1, (565025 / 285769)), (3, (2895500 / 2000383)), (4, (7895135 / 48009192)), (16, (1 / 16)), (17, (1263539 / 12002298))]

def x7Reduce21D2K1G2C8 : X7Evidence := .floor [(1, (106 / 275)), (3, (1 / 2)), (4, (44576039 / 115500000)), (16, (1021883 / 77000000)), (17, (1263539 / 28875000))]

def x7Reduce21D2K1G2C9 : X7Evidence := .floor [(1, (106 / 275)), (3, (1 / 2)), (4, (44576039 / 115500000)), (16, (1021883 / 77000000)), (17, (1263539 / 28875000))]

def x7Reduce21D2K1G2 : ℕ → X7Evidence
  | 0 => x7Reduce21D2K1G2C0
  | 1 => x7Reduce21D2K1G2C0
  | 2 => x7Reduce21D2K1G2C0
  | 3 => x7Reduce21D2K1G2C1
  | 4 => x7Reduce21D2K1G2C2
  | 5 => x7Reduce21D2K1G2C3
  | 6 => x7Reduce21D2K1G2C4
  | 7 => x7Reduce21D2K1G2C5
  | 8 => x7Reduce21D2K1G2C6
  | 9 => x7Reduce21D2K1G2C7
  | 10 => x7Reduce21D2K1G2C8
  | 11 => x7Reduce21D2K1G2C9
  | _ => .floor []

def x7Reduce21D2K1G1C0 : X7Evidence := .floor [(0, (6051889 / 154)), (1, (432280 / 11)), (2, (1 / 2)), (6, (1 / 2)), (10, (1 / 4))]

def x7Reduce21D2K1G1C1 : X7Evidence := .floor [(0, (642319 / 22)), (1, (321160 / 11)), (6, (1 / 2)), (11, (1 / 4))]

def x7Reduce21D2K1G1C2 : X7Evidence := .floor [(0, (257319 / 22)), (1, (128660 / 11)), (4, (1 / 6)), (6, (1 / 2)), (12, (1 / 6))]

def x7Reduce21D2K1G1C3 : X7Evidence := .floor [(0, (64819 / 22)), (1, (32410 / 11)), (4, (1 / 4)), (6, (1 / 2)), (13, (1 / 8))]

def x7Reduce21D2K1G1C4 : X7Evidence := .shell [(0, (293857 / 200)), (1, (58849 / 40)), (3, (7 / 4))] [[(1, (281 / 550)), (3, (1 / 4))], [(0, (10479 / 28822)), (3, (29400 / 14411)), (4, (215009 / 57644)), (5, (42077 / 57644)), (7, (246143 / 28822))], [(1, (461 / 110)), (3, (5 / 4)), (5, 1), (6, 1)], [(1, (105000 / 218179)), (2, (41097 / 436358)), (4, (1155714 / 218179)), (5, (937535 / 218179)), (7, (306720 / 218179))]]

def x7Reduce21D2K1G1C5 : X7Evidence := .floor [(1, (106 / 275)), (3, (1 / 2)), (4, (44576039 / 115500000)), (13, (1623961 / 46200000)), (14, (1263539 / 57750000))]

def x7Reduce21D2K1G1 : ℕ → X7Evidence
  | 0 => x7Reduce21D2K1G1C0
  | 1 => x7Reduce21D2K1G1C0
  | 2 => x7Reduce21D2K1G1C0
  | 3 => x7Reduce21D2K1G1C1
  | 4 => x7Reduce21D2K1G1C1
  | 5 => x7Reduce21D2K1G1C2
  | 6 => x7Reduce21D2K1G1C2
  | 7 => x7Reduce21D2K1G1C3
  | 8 => x7Reduce21D2K1G1C3
  | 9 => x7Reduce21D2K1G1C4
  | 10 => x7Reduce21D2K1G1C4
  | 11 => x7Reduce21D2K1G1C5
  | _ => .floor []

def x7Reduce21D2K2G2C0 : X7Evidence := .floor [(0, (1875 / 9218)), (4, (2273 / 9218)), (6, (2315 / 9218)), (10, (21 / 18436))]

def x7Reduce21D2K2G2C1 : X7Evidence := .floor [(0, (109227 / 544004)), (3, (2100 / 1496011)), (4, (1470811 / 5984044)), (6, (1504411 / 5984044)), (11, (2100 / 1496011))]

def x7Reduce21D2K2G2C2 : X7Evidence := .floor [(0, (451497 / 2296844)), (3, (2100 / 574211)), (4, (561611 / 2296844)), (6, (578411 / 2296844)), (12, (1050 / 574211))]

def x7Reduce21D2K2G2C3 : X7Evidence := .floor [(0, (604491 / 3203332)), (3, (6300 / 800833)), (4, (775633 / 3203332)), (6, (809233 / 3203332)), (13, (2100 / 800833))]

def x7Reduce21D2K2G2C4 : X7Evidence := .floor [(0, (76497 / 453244)), (3, (2100 / 113311)), (4, (107011 / 453244)), (6, (115411 / 453244)), (14, (525 / 113311))]

def x7Reduce21D2K2G2C5 : X7Evidence := .floor [(0, (1497 / 84524)), (3, (2100 / 21131)), (4, (16091 / 84524)), (6, (22811 / 84524)), (15, (420 / 21131))]

def x7Reduce21D2K2G2C6 : X7Evidence := .floor [(0, (34431 / 1426612)), (3, (48300 / 356653)), (4, (331453 / 1426612)), (6, (289453 / 1426612)), (15, (2100 / 356653))]

def x7Reduce21D2K2G2C7 : X7Evidence := .floor [(0, (34431 / 1426612)), (3, (48300 / 356653)), (4, (331453 / 1426612)), (6, (289453 / 1426612)), (15, (2100 / 356653))]

def x7Reduce21D2K2G2 : ℕ → X7Evidence
  | 0 => x7Reduce21D2K2G2C0
  | 1 => x7Reduce21D2K2G2C0
  | 2 => x7Reduce21D2K2G2C0
  | 3 => x7Reduce21D2K2G2C0
  | 4 => x7Reduce21D2K2G2C0
  | 5 => x7Reduce21D2K2G2C1
  | 6 => x7Reduce21D2K2G2C2
  | 7 => x7Reduce21D2K2G2C3
  | 8 => x7Reduce21D2K2G2C4
  | 9 => x7Reduce21D2K2G2C5
  | 10 => x7Reduce21D2K2G2C6
  | 11 => x7Reduce21D2K2G2C7
  | _ => .floor []

def x7Reduce21D2K2G1C0 : X7Evidence := .floor [(0, (1875 / 9218)), (4, (2273 / 9218)), (6, (2315 / 9218)), (10, (21 / 18436))]

def x7Reduce21D2K2G1C1 : X7Evidence := .floor [(0, (451497 / 2296844)), (3, (2100 / 574211)), (4, (561611 / 2296844)), (6, (578411 / 2296844)), (11, (1050 / 574211))]

def x7Reduce21D2K2G1C2 : X7Evidence := .floor [(0, (76497 / 453244)), (3, (2100 / 113311)), (4, (107011 / 453244)), (6, (115411 / 453244)), (12, (525 / 113311))]

def x7Reduce21D2K2G1C3 : X7Evidence := .shell [(0, (293857 / 200)), (1, (58849 / 40)), (3, (7 / 4))] [[(1, (281 / 550)), (3, (1 / 4))], [(0, (10479 / 28822)), (3, (29400 / 14411)), (4, (272653 / 57644)), (5, (215009 / 57644)), (7, (246143 / 28822))], [(1, (367500 / 395261)), (2, (287679 / 1581044)), (5, (282998 / 395261)), (6, (1298046 / 395261)), (7, (3045144 / 395261))], [(1, (105000 / 218179)), (2, (41097 / 436358)), (4, (501177 / 218179)), (5, (1155714 / 218179)), (7, (306720 / 218179))]]

def x7Reduce21D2K2G1C4 : X7Evidence := .floor [(0, (56487 / 513524)), (3, (9100 / 128381)), (4, (124181 / 513524)), (6, (115781 / 513524)), (13, (350 / 128381))]

def x7Reduce21D2K2G1 : ℕ → X7Evidence
  | 0 => x7Reduce21D2K2G1C0
  | 1 => x7Reduce21D2K2G1C0
  | 2 => x7Reduce21D2K2G1C0
  | 3 => x7Reduce21D2K2G1C0
  | 4 => x7Reduce21D2K2G1C0
  | 5 => x7Reduce21D2K2G1C1
  | 6 => x7Reduce21D2K2G1C1
  | 7 => x7Reduce21D2K2G1C2
  | 8 => x7Reduce21D2K2G1C2
  | 9 => x7Reduce21D2K2G1C3
  | 10 => x7Reduce21D2K2G1C3
  | 11 => x7Reduce21D2K2G1C4
  | _ => .floor []

def x7Reduce21D3K1G3C0 : X7Evidence := .floor [(0, (895724 / 33)), (1, (895720 / 33)), (6, (1 / 3)), (10, (1 / 6))]

def x7Reduce21D3K1G3C1 : X7Evidence := .floor [(0, (510724 / 33)), (1, (170240 / 11)), (4, (1 / 9)), (6, (1 / 3)), (11, (1 / 9))]

def x7Reduce21D3K1G3C2 : X7Evidence := .floor [(0, (318224 / 33)), (1, (318220 / 33)), (4, (1 / 6)), (6, (1 / 3)), (12, (1 / 12))]

def x7Reduce21D3K1G3C3 : X7Evidence := .floor [(0, (202724 / 33)), (1, (202720 / 33)), (4, (1 / 5)), (6, (1 / 3)), (13, (1 / 15))]

def x7Reduce21D3K1G3C4 : X7Evidence := .floor [(0, (41908 / 11)), (1, (125720 / 33)), (4, (2 / 9)), (6, (1 / 3)), (14, (1 / 18))]

def x7Reduce21D3K1G3C5 : X7Evidence := .floor [(0, (70724 / 33)), (1, (70720 / 33)), (4, (5 / 21)), (6, (1 / 3)), (15, (1 / 21))]

def x7Reduce21D3K1G3C6 : X7Evidence := .floor [(0, (29474 / 33)), (1, (29470 / 33)), (4, (1 / 4)), (6, (1 / 3)), (16, (1 / 24))]

def x7Reduce21D3K1G3C7 : X7Evidence := .floor [(1, (372525 / 285769)), (3, (6280250 / 6001149)), (4, (3974941 / 24004596)), (16, (1 / 24)), (17, (253276 / 6001149))]

def x7Reduce21D3K1G3C8 : X7Evidence := .floor [(1, (183 / 275)), (3, (2 / 3)), (4, (1836347 / 7218750)), (16, (316627 / 14437500)), (17, (63319 / 3609375))]

def x7Reduce21D3K1G3C9 : X7Evidence := .floor [(1, (183 / 275)), (3, (2 / 3)), (4, (1836347 / 7218750)), (16, (316627 / 14437500)), (17, (63319 / 3609375))]

def x7Reduce21D3K1G3 : ℕ → X7Evidence
  | 0 => x7Reduce21D3K1G3C0
  | 1 => x7Reduce21D3K1G3C0
  | 2 => x7Reduce21D3K1G3C0
  | 3 => x7Reduce21D3K1G3C1
  | 4 => x7Reduce21D3K1G3C2
  | 5 => x7Reduce21D3K1G3C3
  | 6 => x7Reduce21D3K1G3C4
  | 7 => x7Reduce21D3K1G3C5
  | 8 => x7Reduce21D3K1G3C6
  | 9 => x7Reduce21D3K1G3C7
  | 10 => x7Reduce21D3K1G3C8
  | 11 => x7Reduce21D3K1G3C9
  | _ => .floor []

def x7Reduce21D3K1G1C0 : X7Evidence := .floor [(0, (510724 / 33)), (1, (170240 / 11)), (4, (1 / 9)), (6, (1 / 3)), (10, (1 / 9))]

def x7Reduce21D3K1G1C1 : X7Evidence := .floor [(0, (41908 / 11)), (1, (125720 / 33)), (4, (2 / 9)), (6, (1 / 3)), (11, (1 / 18))]

def x7Reduce21D3K1G1C2 : X7Evidence := .floor [(0, (1996 / 171699)), (3, (11200 / 171699)), (4, (126077 / 515097)), (6, (1 / 3)), (12, (22811 / 515097))]

def x7Reduce21D3K1G1C3 : X7Evidence := .floor [(0, (11477 / 422697)), (3, (64400 / 422697)), (4, (377075 / 1268091)), (6, (72466 / 422697)), (12, (22811 / 1268091))]

def x7Reduce21D3K1G1 : ℕ → X7Evidence
  | 0 => x7Reduce21D3K1G1C0
  | 1 => x7Reduce21D3K1G1C0
  | 2 => x7Reduce21D3K1G1C0
  | 3 => x7Reduce21D3K1G1C0
  | 4 => x7Reduce21D3K1G1C1
  | 5 => x7Reduce21D3K1G1C1
  | 6 => x7Reduce21D3K1G1C1
  | 7 => x7Reduce21D3K1G1C2
  | 8 => x7Reduce21D3K1G1C2
  | 9 => x7Reduce21D3K1G1C2
  | 10 => x7Reduce21D3K1G1C3
  | 11 => x7Reduce21D3K1G1C3
  | _ => .floor []

def x7Reduce21D4K1G4C0 : X7Evidence := .floor [(0, (350499 / 1736548)), (3, (700 / 434137)), (4, (431337 / 1736548)), (6, (1 / 4)), (10, (350 / 434137))]

def x7Reduce21D4K1G4C1 : X7Evidence := .floor [(0, (601497 / 3009644)), (3, (2100 / 752411)), (4, (746811 / 3009644)), (6, (1 / 4)), (11, (700 / 752411))]

def x7Reduce21D4K1G4C2 : X7Evidence := .floor [(0, (11409 / 57868)), (3, (700 / 159137)), (4, (157737 / 636548)), (6, (1 / 4)), (12, (175 / 159137))]

def x7Reduce21D4K1G4C3 : X7Evidence := .floor [(0, (80499 / 416548)), (3, (700 / 104137)), (4, (103017 / 416548)), (6, (1 / 4)), (13, (140 / 104137))]

def x7Reduce21D4K1G4C4 : X7Evidence := .floor [(0, (151497 / 809644)), (3, (2100 / 202411)), (4, (199611 / 809644)), (6, (1 / 4)), (14, (350 / 202411))]

def x7Reduce21D4K1G4C5 : X7Evidence := .floor [(0, (203493 / 1155836)), (3, (4900 / 288959)), (4, (283359 / 1155836)), (6, (1 / 4)), (15, (700 / 288959))]

def x7Reduce21D4K1G4C6 : X7Evidence := .floor [(0, (1857 / 12364)), (3, (100 / 3091)), (4, (2991 / 12364)), (6, (1 / 4)), (16, (25 / 6182))]

def x7Reduce21D4K1G4C7 : X7Evidence := .floor [(1, (276275 / 285769)), (3, (1692375 / 2000383)), (4, (15954511 / 96018384)), (16, (1 / 32)), (17, (256117 / 24004596))]

def x7Reduce21D4K1G4C8 : X7Evidence := .floor [(1, (443 / 550)), (3, (3 / 4)), (4, (43568617 / 231000000)), (16, (4044149 / 154000000)), (17, (256117 / 57750000))]

def x7Reduce21D4K1G4C9 : X7Evidence := .floor [(1, (443 / 550)), (3, (3 / 4)), (4, (43568617 / 231000000)), (16, (4044149 / 154000000)), (17, (256117 / 57750000))]

def x7Reduce21D4K1G4 : ℕ → X7Evidence
  | 0 => x7Reduce21D4K1G4C0
  | 1 => x7Reduce21D4K1G4C0
  | 2 => x7Reduce21D4K1G4C0
  | 3 => x7Reduce21D4K1G4C1
  | 4 => x7Reduce21D4K1G4C2
  | 5 => x7Reduce21D4K1G4C3
  | 6 => x7Reduce21D4K1G4C4
  | 7 => x7Reduce21D4K1G4C5
  | 8 => x7Reduce21D4K1G4C6
  | 9 => x7Reduce21D4K1G4C7
  | 10 => x7Reduce21D4K1G4C8
  | 11 => x7Reduce21D4K1G4C9
  | _ => .floor []

def x7Reduce21D5K1G5C0 : X7Evidence := .floor [(0, (210161 / 2750)), (1, (42077 / 550)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce21D5K1G5C1 : X7Evidence := .floor [(0, (210161 / 2750)), (1, (42077 / 550)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce21D5K1G5C2 : X7Evidence := .floor [(0, (210161 / 2750)), (1, (42077 / 550)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce21D5K1G5C3 : X7Evidence := .floor [(0, (210161 / 2750)), (1, (42077 / 550)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce21D5K1G5C4 : X7Evidence := .floor [(0, (210161 / 2750)), (1, (42077 / 550)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce21D5K1G5C5 : X7Evidence := .floor [(0, (210161 / 2750)), (1, (42077 / 550)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce21D5K1G5C6 : X7Evidence := .floor [(0, (210161 / 2750)), (1, (42077 / 550)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce21D5K1G5C7 : X7Evidence := .floor [(0, (210161 / 2750)), (1, (42077 / 550)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce21D5K1G5C8 : X7Evidence := .floor [(0, (210161 / 2750)), (1, (42077 / 550)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce21D5K1G5C9 : X7Evidence := .floor [(0, (210161 / 2750)), (1, (42077 / 550)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce21D5K1G5 : ℕ → X7Evidence
  | 0 => x7Reduce21D5K1G5C0
  | 1 => x7Reduce21D5K1G5C0
  | 2 => x7Reduce21D5K1G5C0
  | 3 => x7Reduce21D5K1G5C1
  | 4 => x7Reduce21D5K1G5C2
  | 5 => x7Reduce21D5K1G5C3
  | 6 => x7Reduce21D5K1G5C4
  | 7 => x7Reduce21D5K1G5C5
  | 8 => x7Reduce21D5K1G5C6
  | 9 => x7Reduce21D5K1G5C7
  | 10 => x7Reduce21D5K1G5C8
  | 11 => x7Reduce21D5K1G5C9
  | _ => .floor []

def x7Reduce21D5K1G1C0 : X7Evidence := .floor [(0, (210161 / 2750)), (1, (42077 / 550)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce21D5K1G1C1 : X7Evidence := .floor [(0, (210161 / 2750)), (1, (42077 / 550)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce21D5K1G1C2 : X7Evidence := .floor [(0, (210161 / 2750)), (1, (42077 / 550)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce21D5K1G1 : ℕ → X7Evidence
  | 0 => x7Reduce21D5K1G1C0
  | 1 => x7Reduce21D5K1G1C0
  | 2 => x7Reduce21D5K1G1C0
  | 3 => x7Reduce21D5K1G1C0
  | 4 => x7Reduce21D5K1G1C0
  | 5 => x7Reduce21D5K1G1C0
  | 6 => x7Reduce21D5K1G1C1
  | 7 => x7Reduce21D5K1G1C1
  | 8 => x7Reduce21D5K1G1C1
  | 9 => x7Reduce21D5K1G1C1
  | 10 => x7Reduce21D5K1G1C1
  | 11 => x7Reduce21D5K1G1C2
  | _ => .floor []

def x7Reduce21Cases : X7Type → ℕ → X7Evidence
  | ⟨1, 2, 0⟩ => x7Reduce21D1K2G1
  | ⟨1, 5, 0⟩ => x7Reduce21D1K5G1
  | ⟨2, 1, 0⟩ => x7Reduce21D2K1G2
  | ⟨2, 1, 1⟩ => x7Reduce21D2K1G1
  | ⟨2, 2, 0⟩ => x7Reduce21D2K2G2
  | ⟨2, 2, 1⟩ => x7Reduce21D2K2G1
  | ⟨3, 1, 0⟩ => x7Reduce21D3K1G3
  | ⟨3, 1, 1⟩ => x7Reduce21D3K1G1
  | ⟨3, 1, 2⟩ => x7Reduce21D3K1G1
  | ⟨4, 1, 0⟩ => x7Reduce21D4K1G4
  | ⟨5, 1, 0⟩ => x7Reduce21D5K1G5
  | ⟨5, 1, 1⟩ => x7Reduce21D5K1G1
  | ⟨5, 1, 2⟩ => x7Reduce21D5K1G1
  | ⟨5, 1, 3⟩ => x7Reduce21D5K1G1
  | ⟨5, 1, 4⟩ => x7Reduce21D5K1G1
  | _ => fun _ => .floor []

theorem x7Reduce21Cases_ok : ∀ ty ∈ x7NonSurvivors, ∀ q ≤ 11,
    (x7Reduce21Cases ty q).ok x7Reduce21Cell ty q = true := by
  intro ty hty q hq
  simp only [x7NonSurvivors, List.mem_cons, List.not_mem_nil, or_false] at hty
  rcases hty with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> interval_cases q <;> decide +kernel

def x7Reduce21Strip : X7Strip x7NonSurvivors := ⟨x7Reduce21Cell, x7Reduce21Cases, x7Reduce21Cases_ok⟩

end Erdos361.Certificates.Row24Signed
