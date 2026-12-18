module

public import Erdos361.Certificates.Row24Signed.X7Checker
import Mathlib.Tactic.IntervalCases

/-! # Donor cuts for the lower packing reduction -/

@[expose] public section

namespace Erdos361.Certificates.Row24Signed

def x7Reduce9Cell : Cell := ⟨(737 / 1680), (61463 / 140000), (18 / 77), (-24 / 77), (-10951913 / 34750000), (1323 / 1390), 0⟩

def x7Reduce9D1K2G1C0 : X7Evidence := .floor [(1, (10000 / 26179)), (2, 1), (4, (77969 / 183253)), (6, (96179 / 183253)), (10, (9105 / 366506))]

def x7Reduce9D1K2G1C1 : X7Evidence := .floor [(0, (2050533 / 10703)), (1, (6166750 / 32109)), (2, (5 / 6)), (6, (2 / 3)), (11, (1 / 6))]

def x7Reduce9D1K2G1C2 : X7Evidence := .floor [(0, (1528089 / 10703)), (1, (4597750 / 32109)), (2, (2 / 3)), (6, (2 / 3)), (12, (1 / 6))]

def x7Reduce9D1K2G1C3 : X7Evidence := .floor [(0, (1005645 / 10703)), (1, (3028750 / 32109)), (2, (1 / 2)), (6, (2 / 3)), (13, (1 / 6))]

def x7Reduce9D1K2G1C4 : X7Evidence := .floor [(0, (483201 / 10703)), (1, (1459750 / 32109)), (2, (1 / 3)), (6, (2 / 3)), (14, (1 / 6))]

def x7Reduce9D1K2G1C5 : X7Evidence := .floor [(1, (115123060 / 74549453)), (3, (23652250 / 11262867)), (5, (4821394 / 11262867)), (14, (3082493 / 22525734)), (15, (2746595 / 11262867))]

def x7Reduce9D1K2G1C6 : X7Evidence := .floor [(0, (9014710 / 228742987)), (3, (45218750 / 103674879)), (4, (10660457 / 34558293)), (14, (2224153 / 207349758)), (15, (786659 / 14810697))]

def x7Reduce9D1K2G1C7 : X7Evidence := .floor [(0, (9014710 / 228742987)), (3, (45218750 / 103674879)), (4, (10660457 / 34558293)), (14, (2224153 / 207349758)), (15, (786659 / 14810697))]

def x7Reduce9D1K2G1 : ℕ → X7Evidence
  | 0 => x7Reduce9D1K2G1C0
  | 1 => x7Reduce9D1K2G1C0
  | 2 => x7Reduce9D1K2G1C0
  | 3 => x7Reduce9D1K2G1C0
  | 4 => x7Reduce9D1K2G1C0
  | 5 => x7Reduce9D1K2G1C1
  | 6 => x7Reduce9D1K2G1C2
  | 7 => x7Reduce9D1K2G1C3
  | 8 => x7Reduce9D1K2G1C4
  | 9 => x7Reduce9D1K2G1C5
  | 10 => x7Reduce9D1K2G1C6
  | 11 => x7Reduce9D1K2G1C7
  | _ => .floor []

def x7Reduce9D1K5G1C0 : X7Evidence := .floor [(0, (349293 / 382250)), (1, (162379 / 191125)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce9D1K5G1C1 : X7Evidence := .floor [(0, (349293 / 382250)), (1, (162379 / 191125)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce9D1K5G1 : ℕ → X7Evidence
  | 0 => x7Reduce9D1K5G1C0
  | 1 => x7Reduce9D1K5G1C0
  | 2 => x7Reduce9D1K5G1C0
  | 3 => x7Reduce9D1K5G1C0
  | 4 => x7Reduce9D1K5G1C0
  | 5 => x7Reduce9D1K5G1C0
  | 6 => x7Reduce9D1K5G1C0
  | 7 => x7Reduce9D1K5G1C0
  | 8 => x7Reduce9D1K5G1C0
  | 9 => x7Reduce9D1K5G1C0
  | 10 => x7Reduce9D1K5G1C0
  | 11 => x7Reduce9D1K5G1C1
  | _ => .floor []

def x7Reduce9D2K1G2C0 : X7Evidence := .floor [(0, (12133941 / 21406)), (1, (6069125 / 10703)), (2, (1 / 2)), (6, (1 / 2)), (10, (1 / 4))]

def x7Reduce9D2K1G2C1 : X7Evidence := .floor [(0, (10566609 / 21406)), (1, (5284625 / 10703)), (2, (1 / 4)), (6, (1 / 2)), (11, (1 / 4))]

def x7Reduce9D2K1G2C2 : X7Evidence := .floor [(0, (9249 / 22)), (1, (4625 / 11)), (6, (1 / 2)), (12, (1 / 4))]

def x7Reduce9D2K1G2C3 : X7Evidence := .floor [(0, (823611 / 3058)), (1, (411875 / 1529)), (4, (1 / 10)), (6, (1 / 2)), (13, (1 / 5))]

def x7Reduce9D2K1G2C4 : X7Evidence := .floor [(0, (515611 / 3058)), (1, (257875 / 1529)), (4, (1 / 6)), (6, (1 / 2)), (14, (1 / 6))]

def x7Reduce9D2K1G2C5 : X7Evidence := .floor [(0, (295611 / 3058)), (1, (147875 / 1529)), (4, (3 / 14)), (6, (1 / 2)), (15, (1 / 7))]

def x7Reduce9D2K1G2C6 : X7Evidence := .floor [(0, (130611 / 3058)), (1, (65375 / 1529)), (4, (1 / 4)), (6, (1 / 2)), (16, (1 / 8))]

def x7Reduce9D2K1G2C7 : X7Evidence := .floor [(1, (70611910 / 115786583)), (3, (6520750 / 5830979)), (4, (11083585 / 46647832)), (16, (1 / 16)), (17, (801169 / 11661958))]

def x7Reduce9D2K1G2C8 : X7Evidence := .floor [(1, (653 / 30580)), (3, (1 / 2)), (4, (29676169 / 77000000)), (16, (2414479 / 154000000)), (17, (801169 / 19250000))]

def x7Reduce9D2K1G2C9 : X7Evidence := .floor [(1, (653 / 30580)), (3, (1 / 2)), (4, (29676169 / 77000000)), (16, (2414479 / 154000000)), (17, (801169 / 19250000))]

def x7Reduce9D2K1G2 : ℕ → X7Evidence
  | 0 => x7Reduce9D2K1G2C0
  | 1 => x7Reduce9D2K1G2C0
  | 2 => x7Reduce9D2K1G2C0
  | 3 => x7Reduce9D2K1G2C1
  | 4 => x7Reduce9D2K1G2C2
  | 5 => x7Reduce9D2K1G2C3
  | 6 => x7Reduce9D2K1G2C4
  | 7 => x7Reduce9D2K1G2C5
  | 8 => x7Reduce9D2K1G2C6
  | 9 => x7Reduce9D2K1G2C7
  | 10 => x7Reduce9D2K1G2C8
  | 11 => x7Reduce9D2K1G2C9
  | _ => .floor []

def x7Reduce9D2K1G1C0 : X7Evidence := .floor [(0, (12133941 / 21406)), (1, (6069125 / 10703)), (2, (1 / 2)), (6, (1 / 2)), (10, (1 / 4))]

def x7Reduce9D2K1G1C1 : X7Evidence := .floor [(0, (9249 / 22)), (1, (4625 / 11)), (6, (1 / 2)), (11, (1 / 4))]

def x7Reduce9D2K1G1C2 : X7Evidence := .floor [(0, (515611 / 3058)), (1, (257875 / 1529)), (4, (1 / 6)), (6, (1 / 2)), (12, (1 / 6))]

def x7Reduce9D2K1G1C3 : X7Evidence := .floor [(0, (130611 / 3058)), (1, (65375 / 1529)), (4, (1 / 4)), (6, (1 / 2)), (13, (1 / 8))]

def x7Reduce9D2K1G1C4 : X7Evidence := .shell [(0, (781341 / 27800)), (1, (399923 / 13900)), (3, (7 / 4))] [[(1, (20113 / 61160)), (3, (1 / 4))], [(0, (149530899 / 98151931)), (3, (1903125 / 706129)), (4, (9610201 / 2824516)), (5, (1136653 / 2824516)), (7, (12985927 / 1412258))], [(1, (40129 / 12232)), (3, (5 / 4)), (5, 1), (6, 1)], [(1, (70000 / 126317)), (2, (47831 / 252634)), (4, (675122 / 126317)), (5, (548805 / 126317)), (7, (165560 / 126317))]]

def x7Reduce9D2K1G1C5 : X7Evidence := .floor [(1, (653 / 30580)), (3, (1 / 2)), (4, (29676169 / 77000000)), (13, (1123831 / 30800000)), (14, (801169 / 38500000))]

def x7Reduce9D2K1G1 : ℕ → X7Evidence
  | 0 => x7Reduce9D2K1G1C0
  | 1 => x7Reduce9D2K1G1C0
  | 2 => x7Reduce9D2K1G1C0
  | 3 => x7Reduce9D2K1G1C1
  | 4 => x7Reduce9D2K1G1C1
  | 5 => x7Reduce9D2K1G1C2
  | 6 => x7Reduce9D2K1G1C2
  | 7 => x7Reduce9D2K1G1C3
  | 8 => x7Reduce9D2K1G1C3
  | 9 => x7Reduce9D2K1G1C4
  | 10 => x7Reduce9D2K1G1C4
  | 11 => x7Reduce9D2K1G1C5
  | _ => .floor []

def x7Reduce9D2K2G2C0 : X7Evidence := .floor [(0, (2100 / 10373)), (4, (2528 / 10373)), (6, (2615 / 10373)), (10, (87 / 41492))]

def x7Reduce9D2K2G2C1 : X7Evidence := .floor [(0, (2940361557 / 14735703862)), (3, (271875 / 106012258)), (4, (51374879 / 212024516)), (6, (53549879 / 212024516)), (11, (271875 / 106012258))]

def x7Reduce9D2K2G2C2 : X7Evidence := .floor [(0, (1115986557 / 5724160112)), (3, (271875 / 41181008)), (4, (19774879 / 82362016)), (6, (20862379 / 82362016)), (12, (271875 / 82362016))]

def x7Reduce9D2K2G2C3 : X7Evidence := .floor [(0, (1523584671 / 8160936586)), (3, (815625 / 58711774)), (4, (27724637 / 117423548)), (6, (29899637 / 117423548)), (13, (271875 / 58711774))]

def x7Reduce9D2K2G2C4 : X7Evidence := .floor [(0, (18527187 / 110762567)), (3, (271875 / 8765383)), (4, (3974879 / 17530766)), (6, (4518629 / 17530766)), (14, (271875 / 35061532))]

def x7Reduce9D2K2G2C5 : X7Evidence := .floor [(1, (31004140 / 107539157)), (3, (384250 / 492331)), (4, (617255 / 5415641)), (14, (799731 / 21662564)), (15, (6517 / 773663))]

def x7Reduce9D2K2G2C6 : X7Evidence := .floor [(1, (103245580 / 457325429)), (3, (49384250 / 69092331)), (4, (3322696 / 23030777)), (14, (8827613 / 276369324)), (15, (32585 / 9870333))]

def x7Reduce9D2K2G2C7 : X7Evidence := .floor [(1, (103245580 / 457325429)), (3, (49384250 / 69092331)), (4, (3322696 / 23030777)), (14, (8827613 / 276369324)), (15, (32585 / 9870333))]

def x7Reduce9D2K2G2 : ℕ → X7Evidence
  | 0 => x7Reduce9D2K2G2C0
  | 1 => x7Reduce9D2K2G2C0
  | 2 => x7Reduce9D2K2G2C0
  | 3 => x7Reduce9D2K2G2C0
  | 4 => x7Reduce9D2K2G2C0
  | 5 => x7Reduce9D2K2G2C1
  | 6 => x7Reduce9D2K2G2C2
  | 7 => x7Reduce9D2K2G2C3
  | 8 => x7Reduce9D2K2G2C4
  | 9 => x7Reduce9D2K2G2C5
  | 10 => x7Reduce9D2K2G2C6
  | 11 => x7Reduce9D2K2G2C7
  | _ => .floor []

def x7Reduce9D2K2G1C0 : X7Evidence := .floor [(0, (2100 / 10373)), (4, (2528 / 10373)), (6, (2615 / 10373)), (10, (87 / 41492))]

def x7Reduce9D2K2G1C1 : X7Evidence := .floor [(0, (1115986557 / 5724160112)), (3, (271875 / 41181008)), (4, (19774879 / 82362016)), (6, (20862379 / 82362016)), (11, (271875 / 82362016))]

def x7Reduce9D2K2G1C2 : X7Evidence := .floor [(0, (18527187 / 110762567)), (3, (271875 / 8765383)), (4, (3974879 / 17530766)), (6, (4518629 / 17530766)), (12, (271875 / 35061532))]

def x7Reduce9D2K2G1C3 : X7Evidence := .shell [(0, (781341 / 27800)), (1, (399923 / 13900)), (3, (7 / 4))] [[(1, (20113 / 61160)), (3, (1 / 4))], [(0, (149530899 / 98151931)), (3, (1903125 / 706129)), (4, (12434717 / 2824516)), (5, (9610201 / 2824516)), (7, (12985927 / 1412258))], [(1, (245000 / 204803)), (2, (334817 / 819212)), (5, (169854 / 204803)), (6, (649358 / 204803)), (7, (1438512 / 204803))], [(1, (70000 / 126317)), (2, (47831 / 252634)), (4, (296171 / 126317)), (5, (675122 / 126317)), (7, (165560 / 126317))]]

def x7Reduce9D2K2G1C4 : X7Evidence := .floor [(1, (103245580 / 457325429)), (3, (49384250 / 69092331)), (4, (3322696 / 23030777)), (12, (3094601 / 92123108)), (13, (32585 / 19740666))]

def x7Reduce9D2K2G1 : ℕ → X7Evidence
  | 0 => x7Reduce9D2K2G1C0
  | 1 => x7Reduce9D2K2G1C0
  | 2 => x7Reduce9D2K2G1C0
  | 3 => x7Reduce9D2K2G1C0
  | 4 => x7Reduce9D2K2G1C0
  | 5 => x7Reduce9D2K2G1C1
  | 6 => x7Reduce9D2K2G1C1
  | 7 => x7Reduce9D2K2G1C2
  | 8 => x7Reduce9D2K2G1C2
  | 9 => x7Reduce9D2K2G1C3
  | 10 => x7Reduce9D2K2G1C3
  | 11 => x7Reduce9D2K2G1C4
  | _ => .floor []

def x7Reduce9D3K1G3C0 : X7Evidence := .floor [(0, (595852 / 1529)), (1, (1787000 / 4587)), (6, (1 / 3)), (10, (1 / 6))]

def x7Reduce9D3K1G3C1 : X7Evidence := .floor [(0, (1017556 / 4587)), (1, (339000 / 1529)), (4, (1 / 9)), (6, (1 / 3)), (11, (1 / 9))]

def x7Reduce9D3K1G3C2 : X7Evidence := .floor [(0, (210852 / 1529)), (1, (632000 / 4587)), (4, (1 / 6)), (6, (1 / 3)), (12, (1 / 12))]

def x7Reduce9D3K1G3C3 : X7Evidence := .floor [(0, (133852 / 1529)), (1, (401000 / 4587)), (4, (1 / 5)), (6, (1 / 3)), (13, (1 / 15))]

def x7Reduce9D3K1G3C4 : X7Evidence := .floor [(0, (247556 / 4587)), (1, (247000 / 4587)), (4, (2 / 9)), (6, (1 / 3)), (14, (1 / 18))]

def x7Reduce9D3K1G3C5 : X7Evidence := .floor [(0, (45852 / 1529)), (1, (137000 / 4587)), (4, (5 / 21)), (6, (1 / 3)), (15, (1 / 21))]

def x7Reduce9D3K1G3C6 : X7Evidence := .floor [(0, (18352 / 1529)), (1, (54500 / 4587)), (4, (1 / 4)), (6, (1 / 3)), (16, (1 / 24))]

def x7Reduce9D3K1G3C7 : X7Evidence := .floor [(1, (982760 / 2824063)), (3, (359750 / 426657)), (4, (359713 / 1706628)), (16, (1 / 24)), (17, (8368 / 426657))]

def x7Reduce9D3K1G3C8 : X7Evidence := .floor [(1, (1376 / 7645)), (3, (2 / 3)), (4, (3652261 / 14437500)), (16, (817151 / 28875000)), (17, (42886 / 3609375))]

def x7Reduce9D3K1G3C9 : X7Evidence := .floor [(1, (1376 / 7645)), (3, (2 / 3)), (4, (3652261 / 14437500)), (16, (817151 / 28875000)), (17, (42886 / 3609375))]

def x7Reduce9D3K1G3 : ℕ → X7Evidence
  | 0 => x7Reduce9D3K1G3C0
  | 1 => x7Reduce9D3K1G3C0
  | 2 => x7Reduce9D3K1G3C0
  | 3 => x7Reduce9D3K1G3C1
  | 4 => x7Reduce9D3K1G3C2
  | 5 => x7Reduce9D3K1G3C3
  | 6 => x7Reduce9D3K1G3C4
  | 7 => x7Reduce9D3K1G3C5
  | 8 => x7Reduce9D3K1G3C6
  | 9 => x7Reduce9D3K1G3C7
  | 10 => x7Reduce9D3K1G3C8
  | 11 => x7Reduce9D3K1G3C9
  | _ => .floor []

def x7Reduce9D3K1G1C0 : X7Evidence := .floor [(0, (1017556 / 4587)), (1, (339000 / 1529)), (4, (1 / 9)), (6, (1 / 3)), (10, (1 / 9))]

def x7Reduce9D3K1G1C1 : X7Evidence := .floor [(0, (247556 / 4587)), (1, (247000 / 4587)), (4, (2 / 9)), (6, (1 / 3)), (11, (1 / 18))]

def x7Reduce9D3K1G1C2 : X7Evidence := .floor [(0, (8137736 / 180181947)), (3, (725000 / 9073911)), (4, (6574153 / 27221733)), (6, (1 / 3)), (12, (1249879 / 27221733))]

def x7Reduce9D3K1G1C3 : X7Evidence := .floor [(0, (327543874 / 2952427137)), (3, (4168750 / 21240483)), (4, (18740725 / 63721449)), (6, (3330524 / 21240483)), (12, (1249879 / 63721449))]

def x7Reduce9D3K1G1 : ℕ → X7Evidence
  | 0 => x7Reduce9D3K1G1C0
  | 1 => x7Reduce9D3K1G1C0
  | 2 => x7Reduce9D3K1G1C0
  | 3 => x7Reduce9D3K1G1C0
  | 4 => x7Reduce9D3K1G1C1
  | 5 => x7Reduce9D3K1G1C1
  | 6 => x7Reduce9D3K1G1C1
  | 7 => x7Reduce9D3K1G1C2
  | 8 => x7Reduce9D3K1G1C2
  | 9 => x7Reduce9D3K1G1C2
  | 10 => x7Reduce9D3K1G1C3
  | 11 => x7Reduce9D3K1G1C3
  | _ => .floor []

def x7Reduce9D4K1G4C0 : X7Evidence := .floor [(0, (122642217 / 607957922)), (3, (90625 / 30616586)), (4, (15127043 / 61233172)), (6, (1 / 4)), (10, (90625 / 61233172))]

def x7Reduce9D4K1G4C1 : X7Evidence := .floor [(0, (211551651 / 1059373766)), (3, (271875 / 53349758)), (4, (26312379 / 106699516)), (6, (1 / 4)), (11, (90625 / 53349758))]

def x7Reduce9D4K1G4C2 : X7Evidence := .floor [(0, (4939413 / 25078658)), (3, (90625 / 11366586)), (4, (1398167 / 5683293)), (6, (1 / 4)), (12, (90625 / 45466344))]

def x7Reduce9D4K1G4C3 : X7Evidence := .floor [(0, (2619747 / 13568902)), (3, (90625 / 7516586)), (4, (3685793 / 15033172)), (6, (1 / 4)), (13, (18125 / 7516586))]

def x7Reduce9D4K1G4C4 : X7Evidence := .floor [(0, (55176651 / 294873766)), (3, (271875 / 14849758)), (4, (7243629 / 29699516)), (6, (1 / 4)), (14, (90625 / 29699516))]

def x7Reduce9D4K1G4C5 : X7Evidence := .floor [(0, (25540173 / 144401818)), (3, (90625 / 3116586)), (4, (10545551 / 43632204)), (6, (1 / 4)), (15, (90625 / 21816102))]

def x7Reduce9D4K1G4C6 : X7Evidence := .floor [(0, (5360967 / 34582922)), (3, (90625 / 1741586)), (4, (1650961 / 6966344)), (6, (1 / 4)), (16, (90625 / 13932688))]

def x7Reduce9D4K1G4C7 : X7Evidence := .floor [(1, (9044693 / 63473377)), (3, (512475 / 913286)), (4, (742461 / 3653144)), (6, (114993 / 1826572)), (16, (170825 / 7306288))]

def x7Reduce9D4K1G4C8 : X7Evidence := .floor [(1, (9044693 / 63473377)), (3, (512475 / 913286)), (4, (742461 / 3653144)), (6, (114993 / 1826572)), (16, (170825 / 7306288))]

def x7Reduce9D4K1G4C9 : X7Evidence := .floor [(1, (9044693 / 63473377)), (3, (512475 / 913286)), (4, (742461 / 3653144)), (6, (114993 / 1826572)), (16, (170825 / 7306288))]

def x7Reduce9D4K1G4 : ℕ → X7Evidence
  | 0 => x7Reduce9D4K1G4C0
  | 1 => x7Reduce9D4K1G4C0
  | 2 => x7Reduce9D4K1G4C0
  | 3 => x7Reduce9D4K1G4C1
  | 4 => x7Reduce9D4K1G4C2
  | 5 => x7Reduce9D4K1G4C3
  | 6 => x7Reduce9D4K1G4C4
  | 7 => x7Reduce9D4K1G4C5
  | 8 => x7Reduce9D4K1G4C6
  | 9 => x7Reduce9D4K1G4C7
  | 10 => x7Reduce9D4K1G4C8
  | 11 => x7Reduce9D4K1G4C9
  | _ => .floor []

def x7Reduce9D5K1G5C0 : X7Evidence := .floor [(0, (349293 / 382250)), (1, (162379 / 191125)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce9D5K1G5C1 : X7Evidence := .floor [(0, (349293 / 382250)), (1, (162379 / 191125)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce9D5K1G5C2 : X7Evidence := .floor [(0, (349293 / 382250)), (1, (162379 / 191125)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce9D5K1G5C3 : X7Evidence := .floor [(0, (349293 / 382250)), (1, (162379 / 191125)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce9D5K1G5C4 : X7Evidence := .floor [(0, (349293 / 382250)), (1, (162379 / 191125)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce9D5K1G5C5 : X7Evidence := .floor [(0, (349293 / 382250)), (1, (162379 / 191125)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce9D5K1G5C6 : X7Evidence := .floor [(0, (349293 / 382250)), (1, (162379 / 191125)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce9D5K1G5C7 : X7Evidence := .floor [(0, (349293 / 382250)), (1, (162379 / 191125)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce9D5K1G5C8 : X7Evidence := .floor [(0, (349293 / 382250)), (1, (162379 / 191125)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce9D5K1G5C9 : X7Evidence := .floor [(0, (349293 / 382250)), (1, (162379 / 191125)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce9D5K1G5 : ℕ → X7Evidence
  | 0 => x7Reduce9D5K1G5C0
  | 1 => x7Reduce9D5K1G5C0
  | 2 => x7Reduce9D5K1G5C0
  | 3 => x7Reduce9D5K1G5C1
  | 4 => x7Reduce9D5K1G5C2
  | 5 => x7Reduce9D5K1G5C3
  | 6 => x7Reduce9D5K1G5C4
  | 7 => x7Reduce9D5K1G5C5
  | 8 => x7Reduce9D5K1G5C6
  | 9 => x7Reduce9D5K1G5C7
  | 10 => x7Reduce9D5K1G5C8
  | 11 => x7Reduce9D5K1G5C9
  | _ => .floor []

def x7Reduce9D5K1G1C0 : X7Evidence := .floor [(0, (349293 / 382250)), (1, (162379 / 191125)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce9D5K1G1C1 : X7Evidence := .floor [(0, (349293 / 382250)), (1, (162379 / 191125)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce9D5K1G1C2 : X7Evidence := .floor [(0, (349293 / 382250)), (1, (162379 / 191125)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce9D5K1G1 : ℕ → X7Evidence
  | 0 => x7Reduce9D5K1G1C0
  | 1 => x7Reduce9D5K1G1C0
  | 2 => x7Reduce9D5K1G1C0
  | 3 => x7Reduce9D5K1G1C0
  | 4 => x7Reduce9D5K1G1C0
  | 5 => x7Reduce9D5K1G1C0
  | 6 => x7Reduce9D5K1G1C1
  | 7 => x7Reduce9D5K1G1C1
  | 8 => x7Reduce9D5K1G1C1
  | 9 => x7Reduce9D5K1G1C1
  | 10 => x7Reduce9D5K1G1C1
  | 11 => x7Reduce9D5K1G1C2
  | _ => .floor []

def x7Reduce9Cases : X7Type → ℕ → X7Evidence
  | ⟨1, 2, 0⟩ => x7Reduce9D1K2G1
  | ⟨1, 5, 0⟩ => x7Reduce9D1K5G1
  | ⟨2, 1, 0⟩ => x7Reduce9D2K1G2
  | ⟨2, 1, 1⟩ => x7Reduce9D2K1G1
  | ⟨2, 2, 0⟩ => x7Reduce9D2K2G2
  | ⟨2, 2, 1⟩ => x7Reduce9D2K2G1
  | ⟨3, 1, 0⟩ => x7Reduce9D3K1G3
  | ⟨3, 1, 1⟩ => x7Reduce9D3K1G1
  | ⟨3, 1, 2⟩ => x7Reduce9D3K1G1
  | ⟨4, 1, 0⟩ => x7Reduce9D4K1G4
  | ⟨5, 1, 0⟩ => x7Reduce9D5K1G5
  | ⟨5, 1, 1⟩ => x7Reduce9D5K1G1
  | ⟨5, 1, 2⟩ => x7Reduce9D5K1G1
  | ⟨5, 1, 3⟩ => x7Reduce9D5K1G1
  | ⟨5, 1, 4⟩ => x7Reduce9D5K1G1
  | _ => fun _ => .floor []

theorem x7Reduce9Cases_ok : ∀ ty ∈ x7NonSurvivors, ∀ q ≤ 11,
    (x7Reduce9Cases ty q).ok x7Reduce9Cell ty q = true := by
  intro ty hty q hq
  simp only [x7NonSurvivors, List.mem_cons, List.not_mem_nil, or_false] at hty
  rcases hty with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> interval_cases q <;> decide +kernel

def x7Reduce9Strip : X7Strip x7NonSurvivors := ⟨x7Reduce9Cell, x7Reduce9Cases, x7Reduce9Cases_ok⟩

end Erdos361.Certificates.Row24Signed
