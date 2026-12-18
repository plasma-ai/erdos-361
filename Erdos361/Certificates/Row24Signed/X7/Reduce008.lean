module

public import Erdos361.Certificates.Row24Signed.X7Checker
import Mathlib.Tactic.IntervalCases

/-! # Donor cuts for the lower packing reduction -/

@[expose] public section

namespace Erdos361.Certificates.Row24Signed

def x7Reduce8Cell : Cell := ⟨(829 / 1890), (737 / 1680), (18 / 77), (-24 / 77), (-4826 / 15625), (5859 / 6250), 0⟩

def x7Reduce8D1K2G1C0 : X7Evidence := .floor [(1, (360 / 943)), (2, 1), (4, (2813 / 6601)), (6, (3463 / 6601)), (10, (325 / 13202))]

def x7Reduce8D1K2G1C1 : X7Evidence := .floor [(0, (74001 / 77)), (1, (20192 / 21)), (2, (5 / 6)), (6, (2 / 3)), (11, (1 / 6))]

def x7Reduce8D1K2G1C2 : X7Evidence := .floor [(0, (55173 / 77)), (1, (15056 / 21)), (2, (2 / 3)), (6, (2 / 3)), (12, (1 / 6))]

def x7Reduce8D1K2G1C3 : X7Evidence := .floor [(0, (36345 / 77)), (1, (9920 / 21)), (2, (1 / 2)), (6, (2 / 3)), (13, (1 / 6))]

def x7Reduce8D1K2G1C4 : X7Evidence := .floor [(0, (17517 / 77)), (1, (4784 / 21)), (2, (1 / 3)), (6, (2 / 3)), (14, (1 / 6))]

def x7Reduce8D1K2G1C5 : X7Evidence := .floor [(1, (405800 / 301081)), (3, (12156250 / 6322701)), (5, (744794 / 2107567)), (14, (1612379 / 12645402)), (15, (1364785 / 6322701))]

def x7Reduce8D1K2G1C6 : X7Evidence := .floor [(0, (5637 / 123431)), (3, (925000 / 2120769)), (4, (218077 / 706923)), (14, (45383 / 4241538)), (15, (16099 / 302967))]

def x7Reduce8D1K2G1C7 : X7Evidence := .floor [(0, (5637 / 123431)), (3, (925000 / 2120769)), (4, (218077 / 706923)), (14, (45383 / 4241538)), (15, (16099 / 302967))]

def x7Reduce8D1K2G1 : ℕ → X7Evidence
  | 0 => x7Reduce8D1K2G1C0
  | 1 => x7Reduce8D1K2G1C0
  | 2 => x7Reduce8D1K2G1C0
  | 3 => x7Reduce8D1K2G1C0
  | 4 => x7Reduce8D1K2G1C0
  | 5 => x7Reduce8D1K2G1C1
  | 6 => x7Reduce8D1K2G1C2
  | 7 => x7Reduce8D1K2G1C3
  | 8 => x7Reduce8D1K2G1C4
  | 9 => x7Reduce8D1K2G1C5
  | 10 => x7Reduce8D1K2G1C6
  | 11 => x7Reduce8D1K2G1C7
  | _ => .floor []

def x7Reduce8D1K5G1C0 : X7Evidence := .floor [(0, (1461411 / 343750)), (1, (13076 / 3125)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce8D1K5G1C1 : X7Evidence := .floor [(0, (1461411 / 343750)), (1, (13076 / 3125)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce8D1K5G1 : ℕ → X7Evidence
  | 0 => x7Reduce8D1K5G1C0
  | 1 => x7Reduce8D1K5G1C0
  | 2 => x7Reduce8D1K5G1C0
  | 3 => x7Reduce8D1K5G1C0
  | 4 => x7Reduce8D1K5G1C0
  | 5 => x7Reduce8D1K5G1C0
  | 6 => x7Reduce8D1K5G1C0
  | 7 => x7Reduce8D1K5G1C0
  | 8 => x7Reduce8D1K5G1C0
  | 9 => x7Reduce8D1K5G1C0
  | 10 => x7Reduce8D1K5G1C0
  | 11 => x7Reduce8D1K5G1C1
  | _ => .floor []

def x7Reduce8D2K1G2C0 : X7Evidence := .floor [(0, (436977 / 154)), (1, (19864 / 7)), (2, (1 / 2)), (6, (1 / 2)), (10, (1 / 4))]

def x7Reduce8D2K1G2C1 : X7Evidence := .floor [(0, (380493 / 154)), (1, (17296 / 7)), (2, (1 / 4)), (6, (1 / 2)), (11, (1 / 4))]

def x7Reduce8D2K1G2C2 : X7Evidence := .floor [(0, (46287 / 22)), (1, 2104), (6, (1 / 2)), (12, (1 / 4))]

def x7Reduce8D2K1G2C3 : X7Evidence := .floor [(0, (29655 / 22)), (1, 1348), (4, (1 / 10)), (6, (1 / 2)), (13, (1 / 5))]

def x7Reduce8D2K1G2C4 : X7Evidence := .floor [(0, (18567 / 22)), (1, 844), (4, (1 / 6)), (6, (1 / 2)), (14, (1 / 6))]

def x7Reduce8D2K1G2C5 : X7Evidence := .floor [(0, (10647 / 22)), (1, 484), (4, (3 / 14)), (6, (1 / 2)), (15, (1 / 7))]

def x7Reduce8D2K1G2C6 : X7Evidence := .floor [(0, (4707 / 22)), (1, 214), (4, (1 / 4)), (6, (1 / 2)), (16, (1 / 8))]

def x7Reduce8D2K1G2C7 : X7Evidence := .floor [(1, (247205 / 432091)), (3, (3312500 / 3024637)), (4, (17620765 / 72591288)), (16, (1 / 16)), (17, (1200121 / 18147822))]

def x7Reduce8D2K1G2C8 : X7Evidence := .floor [(1, (1949 / 137500)), (3, (1 / 2)), (4, (44512621 / 115500000)), (16, (1212137 / 77000000)), (17, (1200121 / 28875000))]

def x7Reduce8D2K1G2C9 : X7Evidence := .floor [(1, (1949 / 137500)), (3, (1 / 2)), (4, (44512621 / 115500000)), (16, (1212137 / 77000000)), (17, (1200121 / 28875000))]

def x7Reduce8D2K1G2 : ℕ → X7Evidence
  | 0 => x7Reduce8D2K1G2C0
  | 1 => x7Reduce8D2K1G2C0
  | 2 => x7Reduce8D2K1G2C0
  | 3 => x7Reduce8D2K1G2C1
  | 4 => x7Reduce8D2K1G2C2
  | 5 => x7Reduce8D2K1G2C3
  | 6 => x7Reduce8D2K1G2C4
  | 7 => x7Reduce8D2K1G2C5
  | 8 => x7Reduce8D2K1G2C6
  | 9 => x7Reduce8D2K1G2C7
  | 10 => x7Reduce8D2K1G2C8
  | 11 => x7Reduce8D2K1G2C9
  | _ => .floor []

def x7Reduce8D2K1G1C0 : X7Evidence := .floor [(0, (436977 / 154)), (1, (19864 / 7)), (2, (1 / 2)), (6, (1 / 2)), (10, (1 / 4))]

def x7Reduce8D2K1G1C1 : X7Evidence := .floor [(0, (46287 / 22)), (1, 2104), (6, (1 / 2)), (11, (1 / 4))]

def x7Reduce8D2K1G1C2 : X7Evidence := .floor [(0, (18567 / 22)), (1, 844), (4, (1 / 6)), (6, (1 / 2)), (12, (1 / 6))]

def x7Reduce8D2K1G1C3 : X7Evidence := .floor [(0, (4707 / 22)), (1, 214), (4, (1 / 4)), (6, (1 / 2)), (13, (1 / 8))]

def x7Reduce8D2K1G1C4 : X7Evidence := .shell [(0, (3599307 / 25000)), (1, (90383 / 625)), (3, (7 / 4))] [[(1, (89449 / 275000)), (3, (1 / 4))], [(0, (1240974 / 798545)), (3, (39375 / 14519)), (4, (197111 / 58076)), (5, (22883 / 58076)), (7, (267497 / 29038))], [(1, (179449 / 55000)), (3, (5 / 4)), (5, 1), (6, 1)], [(1, (840 / 1483)), (2, (609 / 2966)), (4, (7938 / 1483)), (5, (6455 / 1483)), (7, (1920 / 1483))]]

def x7Reduce8D2K1G1C5 : X7Evidence := .floor [(1, (1949 / 137500)), (3, (1 / 2)), (4, (44512621 / 115500000)), (13, (1687379 / 46200000)), (14, (1200121 / 57750000))]

def x7Reduce8D2K1G1 : ℕ → X7Evidence
  | 0 => x7Reduce8D2K1G1C0
  | 1 => x7Reduce8D2K1G1C0
  | 2 => x7Reduce8D2K1G1C0
  | 3 => x7Reduce8D2K1G1C1
  | 4 => x7Reduce8D2K1G1C1
  | 5 => x7Reduce8D2K1G1C2
  | 6 => x7Reduce8D2K1G1C2
  | 7 => x7Reduce8D2K1G1C3
  | 8 => x7Reduce8D2K1G1C3
  | 9 => x7Reduce8D2K1G1C4
  | 10 => x7Reduce8D2K1G1C4
  | 11 => x7Reduce8D2K1G1C5
  | _ => .floor []

def x7Reduce8D2K2G2C0 : X7Evidence := .floor [(0, (4725 / 23342)), (4, (517 / 2122)), (6, (535 / 2122)), (10, (9 / 4244))]

def x7Reduce8D2K2G2C1 : X7Evidence := .floor [(0, (11901141 / 59648545)), (3, (5625 / 2169038)), (4, (1050769 / 4338076)), (6, (1095769 / 4338076)), (11, (5625 / 2169038))]

def x7Reduce8D2K2G2C2 : X7Evidence := .floor [(0, (9036657 / 46353340)), (3, (5625 / 842788)), (4, (404519 / 1685576)), (6, (427019 / 1685576)), (12, (5625 / 1685576))]

def x7Reduce8D2K2G2C3 : X7Evidence := .floor [(0, (6172173 / 33058135)), (3, (16875 / 1202114)), (4, (567307 / 2404228)), (6, (612307 / 2404228)), (13, (5625 / 1202114))]

def x7Reduce8D2K2G2C4 : X7Evidence := .floor [(0, (300699 / 1796630)), (3, (5625 / 179663)), (4, (40697 / 179663)), (6, (46322 / 179663)), (14, (5625 / 718652))]

def x7Reduce8D2K2G2C5 : X7Evidence := .floor [(1, (107060 / 405889)), (3, (593750 / 774879)), (4, (341465 / 2841223)), (14, (1249879 / 34094676)), (15, (8053 / 1217667))]

def x7Reduce8D2K2G2C6 : X7Evidence := .floor [(1, (354500 / 1645633)), (3, (74093750 / 103674879)), (4, (4977164 / 34558293)), (14, (13522217 / 414699516)), (15, (40265 / 14810697))]

def x7Reduce8D2K2G2C7 : X7Evidence := .floor [(1, (354500 / 1645633)), (3, (74093750 / 103674879)), (4, (4977164 / 34558293)), (14, (13522217 / 414699516)), (15, (40265 / 14810697))]

def x7Reduce8D2K2G2 : ℕ → X7Evidence
  | 0 => x7Reduce8D2K2G2C0
  | 1 => x7Reduce8D2K2G2C0
  | 2 => x7Reduce8D2K2G2C0
  | 3 => x7Reduce8D2K2G2C0
  | 4 => x7Reduce8D2K2G2C0
  | 5 => x7Reduce8D2K2G2C1
  | 6 => x7Reduce8D2K2G2C2
  | 7 => x7Reduce8D2K2G2C3
  | 8 => x7Reduce8D2K2G2C4
  | 9 => x7Reduce8D2K2G2C5
  | 10 => x7Reduce8D2K2G2C6
  | 11 => x7Reduce8D2K2G2C7
  | _ => .floor []

def x7Reduce8D2K2G1C0 : X7Evidence := .floor [(0, (4725 / 23342)), (4, (517 / 2122)), (6, (535 / 2122)), (10, (9 / 4244))]

def x7Reduce8D2K2G1C1 : X7Evidence := .floor [(0, (9036657 / 46353340)), (3, (5625 / 842788)), (4, (404519 / 1685576)), (6, (427019 / 1685576)), (11, (5625 / 1685576))]

def x7Reduce8D2K2G1C2 : X7Evidence := .floor [(0, (300699 / 1796630)), (3, (5625 / 179663)), (4, (40697 / 179663)), (6, (46322 / 179663)), (12, (5625 / 718652))]

def x7Reduce8D2K2G1C3 : X7Evidence := .shell [(0, (3599307 / 25000)), (1, (90383 / 625)), (3, (7 / 4))] [[(1, (89449 / 275000)), (3, (1 / 4))], [(0, (1240974 / 798545)), (3, (39375 / 14519)), (4, (255187 / 58076)), (5, (197111 / 58076)), (7, (267497 / 29038))], [(1, (2940 / 2357)), (2, (4263 / 9428)), (5, (2006 / 2357)), (6, (7422 / 2357)), (7, (16248 / 2357))], [(1, (840 / 1483)), (2, (609 / 2966)), (4, (3489 / 1483)), (5, (7938 / 1483)), (7, (1920 / 1483))]]

def x7Reduce8D2K2G1C4 : X7Evidence := .floor [(1, (354500 / 1645633)), (3, (74093750 / 103674879)), (4, (4977164 / 34558293)), (12, (1565103 / 46077724)), (13, (40265 / 29621394))]

def x7Reduce8D2K2G1 : ℕ → X7Evidence
  | 0 => x7Reduce8D2K2G1C0
  | 1 => x7Reduce8D2K2G1C0
  | 2 => x7Reduce8D2K2G1C0
  | 3 => x7Reduce8D2K2G1C0
  | 4 => x7Reduce8D2K2G1C0
  | 5 => x7Reduce8D2K2G1C1
  | 6 => x7Reduce8D2K2G1C1
  | 7 => x7Reduce8D2K2G1C2
  | 8 => x7Reduce8D2K2G1C2
  | 9 => x7Reduce8D2K2G1C3
  | 10 => x7Reduce8D2K2G1C3
  | 11 => x7Reduce8D2K2G1C4
  | _ => .floor []

def x7Reduce8D3K1G3C0 : X7Evidence := .floor [(0, (21444 / 11)), (1, (5848 / 3)), (6, (1 / 3)), (10, (1 / 6))]

def x7Reduce8D3K1G3C1 : X7Evidence := .floor [(0, (12204 / 11)), (1, (3328 / 3)), (4, (1 / 9)), (6, (1 / 3)), (11, (1 / 9))]

def x7Reduce8D3K1G3C2 : X7Evidence := .floor [(0, (7584 / 11)), (1, (2068 / 3)), (4, (1 / 6)), (6, (1 / 3)), (12, (1 / 12))]

def x7Reduce8D3K1G3C3 : X7Evidence := .floor [(0, (4812 / 11)), (1, (1312 / 3)), (4, (1 / 5)), (6, (1 / 3)), (13, (1 / 15))]

def x7Reduce8D3K1G3C4 : X7Evidence := .floor [(0, (2964 / 11)), (1, (808 / 3)), (4, (2 / 9)), (6, (1 / 3)), (14, (1 / 18))]

def x7Reduce8D3K1G3C5 : X7Evidence := .floor [(0, (1644 / 11)), (1, (448 / 3)), (4, (5 / 21)), (6, (1 / 3)), (15, (1 / 21))]

def x7Reduce8D3K1G3C6 : X7Evidence := .floor [(0, (654 / 11)), (1, (178 / 3)), (4, (1 / 4)), (6, (1 / 3)), (16, (1 / 24))]

def x7Reduce8D3K1G3C7 : X7Evidence := .floor [(1, (139790 / 432091)), (3, (7531250 / 9073911)), (4, (2585533 / 12098548)), (16, (1 / 24)), (17, (54888 / 3024637))]

def x7Reduce8D3K1G3C8 : X7Evidence := .floor [(1, (5858 / 34375)), (3, (2 / 3)), (4, (1216847 / 4812500)), (16, (832631 / 28875000)), (17, (13722 / 1203125))]

def x7Reduce8D3K1G3C9 : X7Evidence := .floor [(1, (5858 / 34375)), (3, (2 / 3)), (4, (1216847 / 4812500)), (16, (832631 / 28875000)), (17, (13722 / 1203125))]

def x7Reduce8D3K1G3 : ℕ → X7Evidence
  | 0 => x7Reduce8D3K1G3C0
  | 1 => x7Reduce8D3K1G3C0
  | 2 => x7Reduce8D3K1G3C0
  | 3 => x7Reduce8D3K1G3C1
  | 4 => x7Reduce8D3K1G3C2
  | 5 => x7Reduce8D3K1G3C3
  | 6 => x7Reduce8D3K1G3C4
  | 7 => x7Reduce8D3K1G3C5
  | 8 => x7Reduce8D3K1G3C6
  | 9 => x7Reduce8D3K1G3C7
  | 10 => x7Reduce8D3K1G3C8
  | 11 => x7Reduce8D3K1G3C9
  | _ => .floor []

def x7Reduce8D3K1G1C0 : X7Evidence := .floor [(0, (12204 / 11)), (1, (3328 / 3)), (4, (1 / 9)), (6, (1 / 3)), (10, (1 / 9))]

def x7Reduce8D3K1G1C1 : X7Evidence := .floor [(0, (2964 / 11)), (1, (808 / 3)), (4, (2 / 9)), (6, (1 / 3)), (11, (1 / 18))]

def x7Reduce8D3K1G1C2 : X7Evidence := .floor [(0, (7504 / 163185)), (3, (5000 / 62307)), (4, (135383 / 560763)), (6, (1 / 3)), (12, (25769 / 560763))]

def x7Reduce8D3K1G1C3 : X7Evidence := .floor [(0, (302036 / 2670635)), (3, (28750 / 145671)), (4, (385475 / 1311039)), (6, (7596 / 48557)), (12, (25769 / 1311039))]

def x7Reduce8D3K1G1 : ℕ → X7Evidence
  | 0 => x7Reduce8D3K1G1C0
  | 1 => x7Reduce8D3K1G1C0
  | 2 => x7Reduce8D3K1G1C0
  | 3 => x7Reduce8D3K1G1C0
  | 4 => x7Reduce8D3K1G1C1
  | 5 => x7Reduce8D3K1G1C1
  | 6 => x7Reduce8D3K1G1C1
  | 7 => x7Reduce8D3K1G1C2
  | 8 => x7Reduce8D3K1G1C2
  | 9 => x7Reduce8D3K1G1C2
  | 10 => x7Reduce8D3K1G1C3
  | 11 => x7Reduce8D3K1G1C3
  | _ => .floor []

def x7Reduce8D4K1G4C0 : X7Evidence := .floor [(0, (36771 / 182270)), (3, (625 / 208782)), (4, (103141 / 417564)), (6, (1 / 4)), (10, (625 / 417564))]

def x7Reduce8D4K1G4C1 : X7Evidence := .floor [(0, (95157 / 476465)), (3, (625 / 121282)), (4, (179423 / 727692)), (6, (1 / 4)), (11, (625 / 363846))]

def x7Reduce8D4K1G4C2 : X7Evidence := .floor [(0, (80001 / 406120)), (3, (625 / 77532)), (4, (38141 / 155064)), (6, (1 / 4)), (12, (625 / 310128))]

def x7Reduce8D4K1G4C3 : X7Evidence := .floor [(0, (393 / 2035)), (3, (625 / 51282)), (4, (25141 / 102564)), (6, (1 / 4)), (13, (125 / 51282))]

def x7Reduce8D4K1G4C4 : X7Evidence := .floor [(0, (49689 / 265430)), (3, (625 / 33782)), (4, (49423 / 202692)), (6, (1 / 4)), (14, (625 / 202692))]

def x7Reduce8D4K1G4C5 : X7Evidence := .floor [(0, (34533 / 195085)), (3, (625 / 21282)), (4, (71987 / 297948)), (6, (1 / 4)), (15, (625 / 148974))]

def x7Reduce8D4K1G4C6 : X7Evidence := .floor [(0, (2153 / 13860)), (3, (625 / 11907)), (4, (5641 / 23814)), (6, (1 / 4)), (16, (625 / 95256))]

def x7Reduce8D4K1G4C7 : X7Evidence := .floor [(1, (91749 / 755887)), (3, (815625 / 1511774)), (4, (1239899 / 6047096)), (6, (212137 / 3023548)), (16, (271875 / 12094192))]

def x7Reduce8D4K1G4C8 : X7Evidence := .floor [(1, (91749 / 755887)), (3, (815625 / 1511774)), (4, (1239899 / 6047096)), (6, (212137 / 3023548)), (16, (271875 / 12094192))]

def x7Reduce8D4K1G4C9 : X7Evidence := .floor [(1, (91749 / 755887)), (3, (815625 / 1511774)), (4, (1239899 / 6047096)), (6, (212137 / 3023548)), (16, (271875 / 12094192))]

def x7Reduce8D4K1G4 : ℕ → X7Evidence
  | 0 => x7Reduce8D4K1G4C0
  | 1 => x7Reduce8D4K1G4C0
  | 2 => x7Reduce8D4K1G4C0
  | 3 => x7Reduce8D4K1G4C1
  | 4 => x7Reduce8D4K1G4C2
  | 5 => x7Reduce8D4K1G4C3
  | 6 => x7Reduce8D4K1G4C4
  | 7 => x7Reduce8D4K1G4C5
  | 8 => x7Reduce8D4K1G4C6
  | 9 => x7Reduce8D4K1G4C7
  | 10 => x7Reduce8D4K1G4C8
  | 11 => x7Reduce8D4K1G4C9
  | _ => .floor []

def x7Reduce8D5K1G5C0 : X7Evidence := .floor [(0, (1461411 / 343750)), (1, (13076 / 3125)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce8D5K1G5C1 : X7Evidence := .floor [(0, (1461411 / 343750)), (1, (13076 / 3125)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce8D5K1G5C2 : X7Evidence := .floor [(0, (1461411 / 343750)), (1, (13076 / 3125)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce8D5K1G5C3 : X7Evidence := .floor [(0, (1461411 / 343750)), (1, (13076 / 3125)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce8D5K1G5C4 : X7Evidence := .floor [(0, (1461411 / 343750)), (1, (13076 / 3125)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce8D5K1G5C5 : X7Evidence := .floor [(0, (1461411 / 343750)), (1, (13076 / 3125)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce8D5K1G5C6 : X7Evidence := .floor [(0, (1461411 / 343750)), (1, (13076 / 3125)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce8D5K1G5C7 : X7Evidence := .floor [(0, (1461411 / 343750)), (1, (13076 / 3125)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce8D5K1G5C8 : X7Evidence := .floor [(0, (1461411 / 343750)), (1, (13076 / 3125)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce8D5K1G5C9 : X7Evidence := .floor [(0, (1461411 / 343750)), (1, (13076 / 3125)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce8D5K1G5 : ℕ → X7Evidence
  | 0 => x7Reduce8D5K1G5C0
  | 1 => x7Reduce8D5K1G5C0
  | 2 => x7Reduce8D5K1G5C0
  | 3 => x7Reduce8D5K1G5C1
  | 4 => x7Reduce8D5K1G5C2
  | 5 => x7Reduce8D5K1G5C3
  | 6 => x7Reduce8D5K1G5C4
  | 7 => x7Reduce8D5K1G5C5
  | 8 => x7Reduce8D5K1G5C6
  | 9 => x7Reduce8D5K1G5C7
  | 10 => x7Reduce8D5K1G5C8
  | 11 => x7Reduce8D5K1G5C9
  | _ => .floor []

def x7Reduce8D5K1G1C0 : X7Evidence := .floor [(0, (1461411 / 343750)), (1, (13076 / 3125)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce8D5K1G1C1 : X7Evidence := .floor [(0, (1461411 / 343750)), (1, (13076 / 3125)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce8D5K1G1C2 : X7Evidence := .floor [(0, (1461411 / 343750)), (1, (13076 / 3125)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce8D5K1G1 : ℕ → X7Evidence
  | 0 => x7Reduce8D5K1G1C0
  | 1 => x7Reduce8D5K1G1C0
  | 2 => x7Reduce8D5K1G1C0
  | 3 => x7Reduce8D5K1G1C0
  | 4 => x7Reduce8D5K1G1C0
  | 5 => x7Reduce8D5K1G1C0
  | 6 => x7Reduce8D5K1G1C1
  | 7 => x7Reduce8D5K1G1C1
  | 8 => x7Reduce8D5K1G1C1
  | 9 => x7Reduce8D5K1G1C1
  | 10 => x7Reduce8D5K1G1C1
  | 11 => x7Reduce8D5K1G1C2
  | _ => .floor []

def x7Reduce8Cases : X7Type → ℕ → X7Evidence
  | ⟨1, 2, 0⟩ => x7Reduce8D1K2G1
  | ⟨1, 5, 0⟩ => x7Reduce8D1K5G1
  | ⟨2, 1, 0⟩ => x7Reduce8D2K1G2
  | ⟨2, 1, 1⟩ => x7Reduce8D2K1G1
  | ⟨2, 2, 0⟩ => x7Reduce8D2K2G2
  | ⟨2, 2, 1⟩ => x7Reduce8D2K2G1
  | ⟨3, 1, 0⟩ => x7Reduce8D3K1G3
  | ⟨3, 1, 1⟩ => x7Reduce8D3K1G1
  | ⟨3, 1, 2⟩ => x7Reduce8D3K1G1
  | ⟨4, 1, 0⟩ => x7Reduce8D4K1G4
  | ⟨5, 1, 0⟩ => x7Reduce8D5K1G5
  | ⟨5, 1, 1⟩ => x7Reduce8D5K1G1
  | ⟨5, 1, 2⟩ => x7Reduce8D5K1G1
  | ⟨5, 1, 3⟩ => x7Reduce8D5K1G1
  | ⟨5, 1, 4⟩ => x7Reduce8D5K1G1
  | _ => fun _ => .floor []

theorem x7Reduce8Cases_ok : ∀ ty ∈ x7NonSurvivors, ∀ q ≤ 11,
    (x7Reduce8Cases ty q).ok x7Reduce8Cell ty q = true := by
  intro ty hty q hq
  simp only [x7NonSurvivors, List.mem_cons, List.not_mem_nil, or_false] at hty
  rcases hty with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> interval_cases q <;> decide +kernel

def x7Reduce8Strip : X7Strip x7NonSurvivors := ⟨x7Reduce8Cell, x7Reduce8Cases, x7Reduce8Cases_ok⟩

end Erdos361.Certificates.Row24Signed
