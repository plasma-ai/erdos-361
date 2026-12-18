module

public import Erdos361.Certificates.Row24Signed.X7Checker
import Mathlib.Tactic.IntervalCases

/-! # Donor cuts for the lower packing reduction -/

@[expose] public section

namespace Erdos361.Certificates.Row24Signed

def x7Reduce7Cell : Cell := ⟨(13253 / 30240), (829 / 1890), (18 / 77), (-24 / 77), (-216489 / 687500), (32697 / 34375), 0⟩

def x7Reduce7D1K2G1C0 : X7Evidence := .floor [(1, (405 / 1061)), (2, 1), (4, (3166 / 7427)), (6, (3896 / 7427)), (10, (365 / 14854))]

def x7Reduce7D1K2G1C1 : X7Evidence := .floor [(0, (40384 / 231)), (1, (40493 / 231)), (2, (5 / 6)), (6, (2 / 3)), (11, (1 / 6))]

def x7Reduce7D1K2G1C2 : X7Evidence := .floor [(0, (30112 / 231)), (1, (30209 / 231)), (2, (2 / 3)), (6, (2 / 3)), (12, (1 / 6))]

def x7Reduce7D1K2G1C3 : X7Evidence := .floor [(0, (19840 / 231)), (1, (19925 / 231)), (2, (1 / 2)), (6, (2 / 3)), (13, (1 / 6))]

def x7Reduce7D1K2G1C4 : X7Evidence := .floor [(0, (9568 / 231)), (1, (9641 / 231)), (2, (1 / 3)), (6, (2 / 3)), (14, (1 / 6))]

def x7Reduce7D1K2G1C5 : X7Evidence := .floor [(1, (10345 / 7689)), (3, (250000 / 132111)), (5, (45002 / 132111)), (14, (33269 / 264222)), (15, (9295 / 44037))]

def x7Reduce7D1K2G1C6 : X7Evidence := .floor [(0, (195880 / 4939143)), (3, (37015625 / 84863457)), (4, (8727806 / 28287819)), (14, (1794199 / 169726914)), (15, (645572 / 12123351))]

def x7Reduce7D1K2G1C7 : X7Evidence := .floor [(0, (195880 / 4939143)), (3, (37015625 / 84863457)), (4, (8727806 / 28287819)), (14, (1794199 / 169726914)), (15, (645572 / 12123351))]

def x7Reduce7D1K2G1 : ℕ → X7Evidence
  | 0 => x7Reduce7D1K2G1C0
  | 1 => x7Reduce7D1K2G1C0
  | 2 => x7Reduce7D1K2G1C0
  | 3 => x7Reduce7D1K2G1C0
  | 4 => x7Reduce7D1K2G1C0
  | 5 => x7Reduce7D1K2G1C1
  | 6 => x7Reduce7D1K2G1C2
  | 7 => x7Reduce7D1K2G1C3
  | 8 => x7Reduce7D1K2G1C4
  | 9 => x7Reduce7D1K2G1C5
  | 10 => x7Reduce7D1K2G1C6
  | 11 => x7Reduce7D1K2G1C7
  | _ => .floor []

def x7Reduce7D1K5G1C0 : X7Evidence := .floor [(0, (26152 / 34375)), (1, (119707 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce7D1K5G1C1 : X7Evidence := .floor [(0, (26152 / 34375)), (1, (119707 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce7D1K5G1 : ℕ → X7Evidence
  | 0 => x7Reduce7D1K5G1C0
  | 1 => x7Reduce7D1K5G1C0
  | 2 => x7Reduce7D1K5G1C0
  | 3 => x7Reduce7D1K5G1C0
  | 4 => x7Reduce7D1K5G1C0
  | 5 => x7Reduce7D1K5G1C0
  | 6 => x7Reduce7D1K5G1C0
  | 7 => x7Reduce7D1K5G1C0
  | 8 => x7Reduce7D1K5G1C0
  | 9 => x7Reduce7D1K5G1C0
  | 10 => x7Reduce7D1K5G1C0
  | 11 => x7Reduce7D1K5G1C1
  | _ => .floor []

def x7Reduce7D2K1G2C0 : X7Evidence := .floor [(0, (39728 / 77)), (1, (79487 / 154)), (2, (1 / 2)), (6, (1 / 2)), (10, (1 / 4))]

def x7Reduce7D2K1G2C1 : X7Evidence := .floor [(0, (34592 / 77)), (1, (69203 / 154)), (2, (1 / 4)), (6, (1 / 2)), (11, (1 / 4))]

def x7Reduce7D2K1G2C2 : X7Evidence := .floor [(0, (4208 / 11)), (1, (8417 / 22)), (6, (1 / 2)), (12, (1 / 4))]

def x7Reduce7D2K1G2C3 : X7Evidence := .floor [(0, (2696 / 11)), (1, (5393 / 22)), (4, (1 / 10)), (6, (1 / 2)), (13, (1 / 5))]

def x7Reduce7D2K1G2C4 : X7Evidence := .floor [(0, (1688 / 11)), (1, (307 / 2)), (4, (1 / 6)), (6, (1 / 2)), (14, (1 / 6))]

def x7Reduce7D2K1G2C5 : X7Evidence := .floor [(0, 88), (1, (1937 / 22)), (4, (3 / 14)), (6, (1 / 2)), (15, (1 / 7))]

def x7Reduce7D2K1G2C6 : X7Evidence := .floor [(0, (428 / 11)), (1, (857 / 22)), (4, (1 / 4)), (6, (1 / 2)), (16, (1 / 8))]

def x7Reduce7D2K1G2C7 : X7Evidence := .floor [(1, (25373 / 43516)), (3, (90625 / 83076)), (4, (364415 / 1495368)), (16, (1 / 16)), (17, (49087 / 747684))]

def x7Reduce7D2K1G2C8 : X7Evidence := .floor [(1, (1447 / 68750)), (3, (1 / 2)), (4, (910481 / 2362500)), (16, (8269 / 525000)), (17, (49087 / 1181250))]

def x7Reduce7D2K1G2C9 : X7Evidence := .floor [(1, (1447 / 68750)), (3, (1 / 2)), (4, (910481 / 2362500)), (16, (8269 / 525000)), (17, (49087 / 1181250))]

def x7Reduce7D2K1G2 : ℕ → X7Evidence
  | 0 => x7Reduce7D2K1G2C0
  | 1 => x7Reduce7D2K1G2C0
  | 2 => x7Reduce7D2K1G2C0
  | 3 => x7Reduce7D2K1G2C1
  | 4 => x7Reduce7D2K1G2C2
  | 5 => x7Reduce7D2K1G2C3
  | 6 => x7Reduce7D2K1G2C4
  | 7 => x7Reduce7D2K1G2C5
  | 8 => x7Reduce7D2K1G2C6
  | 9 => x7Reduce7D2K1G2C7
  | 10 => x7Reduce7D2K1G2C8
  | 11 => x7Reduce7D2K1G2C9
  | _ => .floor []

def x7Reduce7D2K1G1C0 : X7Evidence := .floor [(0, (39728 / 77)), (1, (79487 / 154)), (2, (1 / 2)), (6, (1 / 2)), (10, (1 / 4))]

def x7Reduce7D2K1G1C1 : X7Evidence := .floor [(0, (4208 / 11)), (1, (8417 / 22)), (6, (1 / 2)), (11, (1 / 4))]

def x7Reduce7D2K1G1C2 : X7Evidence := .floor [(0, (1688 / 11)), (1, (307 / 2)), (4, (1 / 6)), (6, (1 / 2)), (12, (1 / 6))]

def x7Reduce7D2K1G1C3 : X7Evidence := .floor [(0, (428 / 11)), (1, (857 / 22)), (4, (1 / 4)), (6, (1 / 2)), (13, (1 / 8))]

def x7Reduce7D2K1G1C4 : X7Evidence := .shell [(0, (180766 / 6875)), (1, (3706699 / 137500)), (3, (7 / 4))] [[(1, (45197 / 137500)), (3, (1 / 4))], [(0, (2422413 / 1644038)), (3, (3346875 / 1195664)), (4, (8011933 / 2391328)), (5, (837949 / 2391328)), (7, (11118691 / 1195664))], [(1, (90197 / 27500)), (3, (5 / 4)), (5, 1), (6, 1)], [(1, (945 / 1661)), (2, (63 / 302)), (4, (1617 / 302)), (5, (1315 / 302)), (7, (195 / 151))]]

def x7Reduce7D2K1G1C5 : X7Evidence := .floor [(1, (1447 / 68750)), (3, (1 / 2)), (4, (910481 / 2362500)), (13, (34519 / 945000)), (14, (49087 / 2362500))]

def x7Reduce7D2K1G1 : ℕ → X7Evidence
  | 0 => x7Reduce7D2K1G1C0
  | 1 => x7Reduce7D2K1G1C0
  | 2 => x7Reduce7D2K1G1C0
  | 3 => x7Reduce7D2K1G1C1
  | 4 => x7Reduce7D2K1G1C1
  | 5 => x7Reduce7D2K1G1C2
  | 6 => x7Reduce7D2K1G1C2
  | 7 => x7Reduce7D2K1G1C3
  | 8 => x7Reduce7D2K1G1C3
  | 9 => x7Reduce7D2K1G1C4
  | 10 => x7Reduce7D2K1G1C4
  | 11 => x7Reduce7D2K1G1C5
  | _ => .floor []

def x7Reduce7D2K2G2C0 : X7Evidence := .floor [(0, (37800 / 186857)), (4, (4132 / 16987)), (6, (4285 / 16987)), (10, (153 / 67948))]

def x7Reduce7D2K2G2C1 : X7Evidence := .floor [(0, (47596059 / 238963076)), (3, (478125 / 173791328)), (4, (42013457 / 173791328)), (6, (43925957 / 173791328)), (11, (478125 / 173791328))]

def x7Reduce7D2K2G2C2 : X7Evidence := .floor [(0, (72259236 / 371924179)), (3, (478125 / 67622578)), (4, (16188457 / 67622578)), (6, (17144707 / 67622578)), (12, (478125 / 135245156))]

def x7Reduce7D2K2G2C3 : X7Evidence := .floor [(0, (2242107 / 12087373)), (3, (1434375 / 96698984)), (4, (22740371 / 96698984)), (6, (24652871 / 96698984)), (13, (478125 / 96698984))]

def x7Reduce7D2K2G2C4 : X7Evidence := .floor [(0, (26393472 / 159920233)), (3, (478125 / 14538203)), (4, (3275957 / 14538203)), (6, (3754082 / 14538203)), (14, (478125 / 58152812))]

def x7Reduce7D2K2G2C5 : X7Evidence := .floor [(1, (2784 / 10241)), (3, (134375 / 175959)), (4, (7115 / 58653)), (14, (25769 / 703836)), (15, (158 / 25137))]

def x7Reduce7D2K2G2C6 : X7Evidence := .floor [(1, (27800 / 123431)), (3, (1515625 / 2120769)), (4, (101779 / 706923)), (14, (277687 / 8483076)), (15, (790 / 302967))]

def x7Reduce7D2K2G2C7 : X7Evidence := .floor [(1, (27800 / 123431)), (3, (1515625 / 2120769)), (4, (101779 / 706923)), (14, (277687 / 8483076)), (15, (790 / 302967))]

def x7Reduce7D2K2G2 : ℕ → X7Evidence
  | 0 => x7Reduce7D2K2G2C0
  | 1 => x7Reduce7D2K2G2C0
  | 2 => x7Reduce7D2K2G2C0
  | 3 => x7Reduce7D2K2G2C0
  | 4 => x7Reduce7D2K2G2C0
  | 5 => x7Reduce7D2K2G2C1
  | 6 => x7Reduce7D2K2G2C2
  | 7 => x7Reduce7D2K2G2C3
  | 8 => x7Reduce7D2K2G2C4
  | 9 => x7Reduce7D2K2G2C5
  | 10 => x7Reduce7D2K2G2C6
  | 11 => x7Reduce7D2K2G2C7
  | _ => .floor []

def x7Reduce7D2K2G1C0 : X7Evidence := .floor [(0, (37800 / 186857)), (4, (4132 / 16987)), (6, (4285 / 16987)), (10, (153 / 67948))]

def x7Reduce7D2K2G1C1 : X7Evidence := .floor [(0, (72259236 / 371924179)), (3, (478125 / 67622578)), (4, (16188457 / 67622578)), (6, (17144707 / 67622578)), (11, (478125 / 135245156))]

def x7Reduce7D2K2G1C2 : X7Evidence := .floor [(0, (26393472 / 159920233)), (3, (478125 / 14538203)), (4, (3275957 / 14538203)), (6, (3754082 / 14538203)), (12, (478125 / 58152812))]

def x7Reduce7D2K2G1C3 : X7Evidence := .shell [(0, (180766 / 6875)), (1, (3706699 / 137500)), (3, (7 / 4))] [[(1, (45197 / 137500)), (3, (1 / 4))], [(0, (2422413 / 1644038)), (3, (3346875 / 1195664)), (4, (10403261 / 2391328)), (5, (8011933 / 2391328)), (7, (11118691 / 1195664))], [(1, (6615 / 5258)), (2, (441 / 956)), (5, (409 / 478)), (6, (1503 / 478)), (7, (1641 / 239))], [(1, (945 / 1661)), (2, (63 / 302)), (4, (711 / 302)), (5, (1617 / 302)), (7, (195 / 151))]]

def x7Reduce7D2K2G1C4 : X7Evidence := .floor [(1, (27800 / 123431)), (3, (1515625 / 2120769)), (4, (101779 / 706923)), (12, (32083 / 942564)), (13, (395 / 302967))]

def x7Reduce7D2K2G1 : ℕ → X7Evidence
  | 0 => x7Reduce7D2K2G1C0
  | 1 => x7Reduce7D2K2G1C0
  | 2 => x7Reduce7D2K2G1C0
  | 3 => x7Reduce7D2K2G1C0
  | 4 => x7Reduce7D2K2G1C0
  | 5 => x7Reduce7D2K2G1C1
  | 6 => x7Reduce7D2K2G1C1
  | 7 => x7Reduce7D2K2G1C2
  | 8 => x7Reduce7D2K2G1C2
  | 9 => x7Reduce7D2K2G1C3
  | 10 => x7Reduce7D2K2G1C3
  | 11 => x7Reduce7D2K2G1C4
  | _ => .floor []

def x7Reduce7D3K1G3C0 : X7Evidence := .floor [(0, (11696 / 33)), (1, (11692 / 33)), (6, (1 / 3)), (10, (1 / 6))]

def x7Reduce7D3K1G3C1 : X7Evidence := .floor [(0, (6656 / 33)), (1, (6652 / 33)), (4, (1 / 9)), (6, (1 / 3)), (11, (1 / 9))]

def x7Reduce7D3K1G3C2 : X7Evidence := .floor [(0, (376 / 3)), (1, (4132 / 33)), (4, (1 / 6)), (6, (1 / 3)), (12, (1 / 12))]

def x7Reduce7D3K1G3C3 : X7Evidence := .floor [(0, (2624 / 33)), (1, (2620 / 33)), (4, (1 / 5)), (6, (1 / 3)), (13, (1 / 15))]

def x7Reduce7D3K1G3C4 : X7Evidence := .floor [(0, (1616 / 33)), (1, (1612 / 33)), (4, (2 / 9)), (6, (1 / 3)), (14, (1 / 18))]

def x7Reduce7D3K1G3C5 : X7Evidence := .floor [(0, (896 / 33)), (1, (892 / 33)), (4, (5 / 21)), (6, (1 / 3)), (15, (1 / 21))]

def x7Reduce7D3K1G3C6 : X7Evidence := .floor [(0, (356 / 33)), (1, (32 / 3)), (4, (1 / 4)), (6, (1 / 3)), (16, (1 / 24))]

def x7Reduce7D3K1G3C7 : X7Evidence := .floor [(1, (7237 / 21758)), (3, (34375 / 41538)), (4, (160189 / 747684)), (16, (1 / 24)), (17, (6683 / 373842))]

def x7Reduce7D3K1G3C8 : X7Evidence := .floor [(1, (6173 / 34375)), (3, (2 / 3)), (4, (149327 / 590625)), (16, (633 / 21875)), (17, (6683 / 590625))]

def x7Reduce7D3K1G3C9 : X7Evidence := .floor [(1, (6173 / 34375)), (3, (2 / 3)), (4, (149327 / 590625)), (16, (633 / 21875)), (17, (6683 / 590625))]

def x7Reduce7D3K1G3 : ℕ → X7Evidence
  | 0 => x7Reduce7D3K1G3C0
  | 1 => x7Reduce7D3K1G3C0
  | 2 => x7Reduce7D3K1G3C0
  | 3 => x7Reduce7D3K1G3C1
  | 4 => x7Reduce7D3K1G3C2
  | 5 => x7Reduce7D3K1G3C3
  | 6 => x7Reduce7D3K1G3C4
  | 7 => x7Reduce7D3K1G3C5
  | 8 => x7Reduce7D3K1G3C6
  | 9 => x7Reduce7D3K1G3C7
  | 10 => x7Reduce7D3K1G3C8
  | 11 => x7Reduce7D3K1G3C9
  | _ => .floor []

def x7Reduce7D3K1G1C0 : X7Evidence := .floor [(0, (6656 / 33)), (1, (6652 / 33)), (4, (1 / 9)), (6, (1 / 3)), (10, (1 / 9))]

def x7Reduce7D3K1G1C1 : X7Evidence := .floor [(0, (1616 / 33)), (1, (1612 / 33)), (4, (2 / 9)), (6, (1 / 3)), (11, (1 / 18))]

def x7Reduce7D3K1G1C2 : X7Evidence := .floor [(0, (58592 / 1356861)), (3, (212500 / 2590371)), (4, (5619199 / 23313339)), (6, (1 / 3)), (12, (1075957 / 23313339))]

def x7Reduce7D3K1G1C3 : X7Evidence := .floor [(0, (589582 / 5516489)), (3, (1221875 / 6017988)), (4, (7951025 / 27080946)), (6, (310013 / 2005996)), (12, (1075957 / 54161892))]

def x7Reduce7D3K1G1 : ℕ → X7Evidence
  | 0 => x7Reduce7D3K1G1C0
  | 1 => x7Reduce7D3K1G1C0
  | 2 => x7Reduce7D3K1G1C0
  | 3 => x7Reduce7D3K1G1C0
  | 4 => x7Reduce7D3K1G1C1
  | 5 => x7Reduce7D3K1G1C1
  | 6 => x7Reduce7D3K1G1C1
  | 7 => x7Reduce7D3K1G1C2
  | 8 => x7Reduce7D3K1G1C2
  | 9 => x7Reduce7D3K1G1C2
  | 10 => x7Reduce7D3K1G1C3
  | 11 => x7Reduce7D3K1G1C3
  | _ => .floor []

def x7Reduce7D4K1G4C0 : X7Evidence := .floor [(0, (441162 / 2189143)), (3, (53125 / 16717092)), (4, (1031537 / 4179273)), (6, (1 / 4)), (10, (53125 / 33434184))]

def x7Reduce7D4K1G4C1 : X7Evidence := .floor [(0, (760986 / 3817429)), (3, (53125 / 9717092)), (4, (7181569 / 29151276)), (6, (1 / 4)), (11, (53125 / 29151276))]

def x7Reduce7D4K1G4C2 : X7Evidence := .floor [(0, (53304 / 271381)), (3, (53125 / 6217092)), (4, (3055421 / 12434184)), (6, (1 / 4)), (12, (53125 / 24868368))]

def x7Reduce7D4K1G4C3 : X7Evidence := .floor [(0, (103662 / 539143)), (3, (53125 / 4117092)), (4, (1008023 / 4117092)), (6, (1 / 4)), (13, (10625 / 4117092))]

def x7Reduce7D4K1G4C4 : X7Evidence := .floor [(0, (198486 / 1067429)), (3, (53125 / 2717092)), (4, (992347 / 4075638)), (6, (1 / 4)), (14, (53125 / 16302552))]

def x7Reduce7D4K1G4C5 : X7Evidence := .floor [(0, (30626 / 174889)), (3, (53125 / 1717092)), (4, (2898661 / 12019644)), (6, (1 / 4)), (15, (53125 / 12019644))]

def x7Reduce7D4K1G4C6 : X7Evidence := .floor [(0, (19287 / 126643)), (3, (53125 / 967092)), (4, (913967 / 3868368)), (6, (1 / 4)), (16, (53125 / 7736736))]

def x7Reduce7D4K1G4C7 : X7Evidence := .floor [(1, (876771 / 6927580)), (3, (16875 / 31489)), (4, (6466 / 31489)), (6, (8989 / 125956)), (16, (5625 / 251912))]

def x7Reduce7D4K1G4C8 : X7Evidence := .floor [(1, (876771 / 6927580)), (3, (16875 / 31489)), (4, (6466 / 31489)), (6, (8989 / 125956)), (16, (5625 / 251912))]

def x7Reduce7D4K1G4C9 : X7Evidence := .floor [(1, (876771 / 6927580)), (3, (16875 / 31489)), (4, (6466 / 31489)), (6, (8989 / 125956)), (16, (5625 / 251912))]

def x7Reduce7D4K1G4 : ℕ → X7Evidence
  | 0 => x7Reduce7D4K1G4C0
  | 1 => x7Reduce7D4K1G4C0
  | 2 => x7Reduce7D4K1G4C0
  | 3 => x7Reduce7D4K1G4C1
  | 4 => x7Reduce7D4K1G4C2
  | 5 => x7Reduce7D4K1G4C3
  | 6 => x7Reduce7D4K1G4C4
  | 7 => x7Reduce7D4K1G4C5
  | 8 => x7Reduce7D4K1G4C6
  | 9 => x7Reduce7D4K1G4C7
  | 10 => x7Reduce7D4K1G4C8
  | 11 => x7Reduce7D4K1G4C9
  | _ => .floor []

def x7Reduce7D5K1G5C0 : X7Evidence := .floor [(0, (26152 / 34375)), (1, (119707 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce7D5K1G5C1 : X7Evidence := .floor [(0, (26152 / 34375)), (1, (119707 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce7D5K1G5C2 : X7Evidence := .floor [(0, (26152 / 34375)), (1, (119707 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce7D5K1G5C3 : X7Evidence := .floor [(0, (26152 / 34375)), (1, (119707 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce7D5K1G5C4 : X7Evidence := .floor [(0, (26152 / 34375)), (1, (119707 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce7D5K1G5C5 : X7Evidence := .floor [(0, (26152 / 34375)), (1, (119707 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce7D5K1G5C6 : X7Evidence := .floor [(0, (26152 / 34375)), (1, (119707 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce7D5K1G5C7 : X7Evidence := .floor [(0, (26152 / 34375)), (1, (119707 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce7D5K1G5C8 : X7Evidence := .floor [(0, (26152 / 34375)), (1, (119707 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce7D5K1G5C9 : X7Evidence := .floor [(0, (26152 / 34375)), (1, (119707 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce7D5K1G5 : ℕ → X7Evidence
  | 0 => x7Reduce7D5K1G5C0
  | 1 => x7Reduce7D5K1G5C0
  | 2 => x7Reduce7D5K1G5C0
  | 3 => x7Reduce7D5K1G5C1
  | 4 => x7Reduce7D5K1G5C2
  | 5 => x7Reduce7D5K1G5C3
  | 6 => x7Reduce7D5K1G5C4
  | 7 => x7Reduce7D5K1G5C5
  | 8 => x7Reduce7D5K1G5C6
  | 9 => x7Reduce7D5K1G5C7
  | 10 => x7Reduce7D5K1G5C8
  | 11 => x7Reduce7D5K1G5C9
  | _ => .floor []

def x7Reduce7D5K1G1C0 : X7Evidence := .floor [(0, (26152 / 34375)), (1, (119707 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce7D5K1G1C1 : X7Evidence := .floor [(0, (26152 / 34375)), (1, (119707 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce7D5K1G1C2 : X7Evidence := .floor [(0, (26152 / 34375)), (1, (119707 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce7D5K1G1 : ℕ → X7Evidence
  | 0 => x7Reduce7D5K1G1C0
  | 1 => x7Reduce7D5K1G1C0
  | 2 => x7Reduce7D5K1G1C0
  | 3 => x7Reduce7D5K1G1C0
  | 4 => x7Reduce7D5K1G1C0
  | 5 => x7Reduce7D5K1G1C0
  | 6 => x7Reduce7D5K1G1C1
  | 7 => x7Reduce7D5K1G1C1
  | 8 => x7Reduce7D5K1G1C1
  | 9 => x7Reduce7D5K1G1C1
  | 10 => x7Reduce7D5K1G1C1
  | 11 => x7Reduce7D5K1G1C2
  | _ => .floor []

def x7Reduce7Cases : X7Type → ℕ → X7Evidence
  | ⟨1, 2, 0⟩ => x7Reduce7D1K2G1
  | ⟨1, 5, 0⟩ => x7Reduce7D1K5G1
  | ⟨2, 1, 0⟩ => x7Reduce7D2K1G2
  | ⟨2, 1, 1⟩ => x7Reduce7D2K1G1
  | ⟨2, 2, 0⟩ => x7Reduce7D2K2G2
  | ⟨2, 2, 1⟩ => x7Reduce7D2K2G1
  | ⟨3, 1, 0⟩ => x7Reduce7D3K1G3
  | ⟨3, 1, 1⟩ => x7Reduce7D3K1G1
  | ⟨3, 1, 2⟩ => x7Reduce7D3K1G1
  | ⟨4, 1, 0⟩ => x7Reduce7D4K1G4
  | ⟨5, 1, 0⟩ => x7Reduce7D5K1G5
  | ⟨5, 1, 1⟩ => x7Reduce7D5K1G1
  | ⟨5, 1, 2⟩ => x7Reduce7D5K1G1
  | ⟨5, 1, 3⟩ => x7Reduce7D5K1G1
  | ⟨5, 1, 4⟩ => x7Reduce7D5K1G1
  | _ => fun _ => .floor []

theorem x7Reduce7Cases_ok : ∀ ty ∈ x7NonSurvivors, ∀ q ≤ 11,
    (x7Reduce7Cases ty q).ok x7Reduce7Cell ty q = true := by
  intro ty hty q hq
  simp only [x7NonSurvivors, List.mem_cons, List.not_mem_nil, or_false] at hty
  rcases hty with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> interval_cases q <;> decide +kernel

def x7Reduce7Strip : X7Strip x7NonSurvivors := ⟨x7Reduce7Cell, x7Reduce7Cases, x7Reduce7Cases_ok⟩

end Erdos361.Certificates.Row24Signed
