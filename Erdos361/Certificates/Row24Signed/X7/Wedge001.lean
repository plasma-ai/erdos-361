module

public import Erdos361.Certificates.Row24Signed.X7Checker
import Mathlib.Tactic.IntervalCases

/-! # Donor cuts for the lower packing wedge -/

@[expose] public section

namespace Erdos361.Certificates.Row24Signed

def x7Wedge1Cell : Cell := ⟨(22211 / 50625), (14813 / 33750), (18 / 77), (-24 / 77), (-3277847 / 17000000), (8991 / 13600), 0⟩

def x7Wedge1D1K1G1C0 : X7Evidence := .floor [(0, (257715 / 119)), (1, (2836395 / 1309)), (2, 2), (6, 1), (10, (1 / 2))]

def x7Wedge1D1K1G1C1 : X7Evidence := .floor [(0, (223353 / 119)), (1, (2458209 / 1309)), (2, (3 / 2)), (6, 1), (11, (1 / 2))]

def x7Wedge1D1K1G1C2 : X7Evidence := .floor [(0, (188991 / 119)), (1, (189093 / 119)), (2, 1), (6, 1), (12, (1 / 2))]

def x7Wedge1D1K1G1C3 : X7Evidence := .floor [(0, (154629 / 119)), (1, (1701837 / 1309)), (2, (1 / 2)), (6, 1), (13, (1 / 2))]

def x7Wedge1D1K1G1C4 : X7Evidence := .floor [(0, (17181 / 17)), (1, (189093 / 187)), (6, 1), (14, (1 / 2))]

def x7Wedge1D1K1G1C5 : X7Evidence := .floor [(0, (69642 / 119)), (1, (766776 / 1309)), (4, (1 / 7)), (6, 1), (15, (3 / 7))]

def x7Wedge1D1K1G1C6 : X7Evidence := .floor [(1, (399935 / 1096942)), (3, (3238000 / 2613303)), (4, (1057145 / 2613303)), (15, (1 / 7)), (16, (404750 / 2613303))]

def x7Wedge1D1K1G1C7 : X7Evidence := .floor [(1, (30900665 / 92666728)), (3, (221500 / 185829)), (4, (3245383 / 6689844)), (16, (1 / 8)), (17, (221500 / 1672461))]

def x7Wedge1D1K1G1C8 : X7Evidence := .floor [(1, (5045 / 29194)), (3, (34000 / 35829)), (4, (21067 / 35829)), (17, (1 / 9)), (18, (3400 / 35829))]

def x7Wedge1D1K1G1C9 : X7Evidence := .floor [(0, (5 / 11)), (4, (87203 / 111375)), (17, (1897 / 22275)), (18, (289 / 12375))]

def x7Wedge1D1K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge1D1K1G1C0
  | 1 => x7Wedge1D1K1G1C0
  | 2 => x7Wedge1D1K1G1C0
  | 3 => x7Wedge1D1K1G1C1
  | 4 => x7Wedge1D1K1G1C2
  | 5 => x7Wedge1D1K1G1C3
  | 6 => x7Wedge1D1K1G1C4
  | 7 => x7Wedge1D1K1G1C5
  | 8 => x7Wedge1D1K1G1C6
  | 9 => x7Wedge1D1K1G1C7
  | 10 => x7Wedge1D1K1G1C8
  | 11 => x7Wedge1D1K1G1C9
  | _ => .floor []

def x7Wedge1D1K2G1C0 : X7Evidence := .floor [(1, (50625 / 132559)), (2, 1), (4, (56432 / 132559)), (6, (69562 / 132559)), (10, (6565 / 265118))]

def x7Wedge1D1K2G1C1 : X7Evidence := .floor [(0, (44978 / 119)), (1, (1486127 / 3927)), (2, (5 / 6)), (6, (2 / 3)), (11, (1 / 6))]

def x7Wedge1D1K2G1C2 : X7Evidence := .floor [(0, (1972 / 7)), (1, (65173 / 231)), (2, (2 / 3)), (6, (2 / 3)), (12, (1 / 6))]

def x7Wedge1D1K2G1C3 : X7Evidence := .floor [(0, (22070 / 119)), (1, (729755 / 3927)), (2, (1 / 2)), (6, (2 / 3)), (13, (1 / 6))]

def x7Wedge1D1K2G1C4 : X7Evidence := .floor [(0, (10616 / 119)), (1, (351569 / 3927)), (2, (1 / 3)), (6, (2 / 3)), (14, (1 / 6))]

def x7Wedge1D1K2G1C5 : X7Evidence := .floor [(1, (1029395 / 12079639)), (3, (1424000 / 1744119)), (4, (338518 / 2906865)), (14, (1368803 / 17441190)), (15, (430513 / 8720595))]

def x7Wedge1D1K2G1C6 : X7Evidence := .floor [(0, (5667472 / 33763411)), (3, (69762400 / 160872723)), (4, (16138159 / 53624241)), (14, (9910661 / 321745446)), (15, (5718631 / 160872723))]

def x7Wedge1D1K2G1C7 : X7Evidence := .floor [(0, (5667472 / 33763411)), (3, (69762400 / 160872723)), (4, (16138159 / 53624241)), (14, (9910661 / 321745446)), (15, (5718631 / 160872723))]

def x7Wedge1D1K2G1 : ℕ → X7Evidence
  | 0 => x7Wedge1D1K2G1C0
  | 1 => x7Wedge1D1K2G1C0
  | 2 => x7Wedge1D1K2G1C0
  | 3 => x7Wedge1D1K2G1C0
  | 4 => x7Wedge1D1K2G1C0
  | 5 => x7Wedge1D1K2G1C1
  | 6 => x7Wedge1D1K2G1C2
  | 7 => x7Wedge1D1K2G1C3
  | 8 => x7Wedge1D1K2G1C4
  | 9 => x7Wedge1D1K2G1C5
  | 10 => x7Wedge1D1K2G1C6
  | 11 => x7Wedge1D1K2G1C7
  | _ => .floor []

def x7Wedge1D1K3G1C0 : X7Evidence := .floor [(1, (5625 / 205381)), (2, (6860 / 18671)), (4, (4951 / 18671)), (6, (6860 / 18671)), (10, (1909 / 112026))]

def x7Wedge1D1K3G1C1 : X7Evidence := .floor [(1, (5625 / 142384)), (2, (27797 / 77664)), (4, (1521 / 6472)), (6, (4951 / 12944)), (11, (1909 / 77664))]

def x7Wedge1D1K3G1C2 : X7Evidence := .floor [(1, (5625 / 79387)), (2, (1 / 3)), (4, (1133 / 7217)), (6, (3042 / 7217)), (12, (1909 / 43302))]

def x7Wedge1D1K3G1C3 : X7Evidence := .floor [(0, (156 / 1901603)), (3, (18685600 / 27181737)), (4, (1553 / 27181737)), (12, (3397523 / 54363474)), (13, (188665 / 9060579))]

def x7Wedge1D1K3G1C4 : X7Evidence := .floor [(0, (429449 / 5021137)), (3, (40062400 / 71772723)), (4, (8352077 / 71772723)), (12, (3327046 / 71772723)), (13, (188665 / 23924241))]

def x7Wedge1D1K3G1C5 : X7Evidence := .floor [(0, (429449 / 5021137)), (3, (40062400 / 71772723)), (4, (8352077 / 71772723)), (12, (3327046 / 71772723)), (13, (188665 / 23924241))]

def x7Wedge1D1K3G1 : ℕ → X7Evidence
  | 0 => x7Wedge1D1K3G1C0
  | 1 => x7Wedge1D1K3G1C0
  | 2 => x7Wedge1D1K3G1C0
  | 3 => x7Wedge1D1K3G1C0
  | 4 => x7Wedge1D1K3G1C0
  | 5 => x7Wedge1D1K3G1C0
  | 6 => x7Wedge1D1K3G1C0
  | 7 => x7Wedge1D1K3G1C1
  | 8 => x7Wedge1D1K3G1C2
  | 9 => x7Wedge1D1K3G1C3
  | 10 => x7Wedge1D1K3G1C4
  | 11 => x7Wedge1D1K3G1C5
  | _ => .floor []

def x7Wedge1D1K4G1C0 : X7Evidence := .floor [(0, (50625 / 373504)), (2, (6069 / 93376)), (4, (63031 / 373504)), (6, (111583 / 373504)), (10, (6069 / 373504))]

def x7Wedge1D1K4G1C1 : X7Evidence := .floor [(0, (1843317 / 23931380)), (3, (624240 / 1196569)), (4, (156169 / 4786276)), (6, (156169 / 4786276)), (10, (52020 / 1196569))]

def x7Wedge1D1K4G1C2 : X7Evidence := .floor [(0, (1843317 / 23931380)), (3, (624240 / 1196569)), (4, (156169 / 4786276)), (6, (156169 / 4786276)), (10, (52020 / 1196569))]

def x7Wedge1D1K4G1C3 : X7Evidence := .floor [(0, (1843317 / 23931380)), (3, (624240 / 1196569)), (4, (156169 / 4786276)), (6, (156169 / 4786276)), (10, (52020 / 1196569))]

def x7Wedge1D1K4G1 : ℕ → X7Evidence
  | 0 => x7Wedge1D1K4G1C0
  | 1 => x7Wedge1D1K4G1C0
  | 2 => x7Wedge1D1K4G1C0
  | 3 => x7Wedge1D1K4G1C0
  | 4 => x7Wedge1D1K4G1C0
  | 5 => x7Wedge1D1K4G1C0
  | 6 => x7Wedge1D1K4G1C0
  | 7 => x7Wedge1D1K4G1C0
  | 8 => x7Wedge1D1K4G1C0
  | 9 => x7Wedge1D1K4G1C1
  | 10 => x7Wedge1D1K4G1C2
  | 11 => x7Wedge1D1K4G1C3
  | _ => .floor []

def x7Wedge1D1K5G1C0 : X7Evidence := .floor [(0, (271887 / 34000)), (1, (1178003 / 149600)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge1D1K5G1C1 : X7Evidence := .floor [(0, (271887 / 34000)), (1, (1178003 / 149600)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge1D1K5G1 : ℕ → X7Evidence
  | 0 => x7Wedge1D1K5G1C0
  | 1 => x7Wedge1D1K5G1C0
  | 2 => x7Wedge1D1K5G1C0
  | 3 => x7Wedge1D1K5G1C0
  | 4 => x7Wedge1D1K5G1C0
  | 5 => x7Wedge1D1K5G1C0
  | 6 => x7Wedge1D1K5G1C0
  | 7 => x7Wedge1D1K5G1C0
  | 8 => x7Wedge1D1K5G1C0
  | 9 => x7Wedge1D1K5G1C0
  | 10 => x7Wedge1D1K5G1C0
  | 11 => x7Wedge1D1K5G1C1
  | _ => .floor []

def x7Wedge1D2K1G2C0 : X7Evidence := .floor [(0, (132978 / 119)), (1, (2926043 / 2618)), (2, (1 / 2)), (6, (1 / 2)), (10, (1 / 4))]

def x7Wedge1D2K1G2C1 : X7Evidence := .floor [(0, (115797 / 119)), (1, (2547857 / 2618)), (2, (1 / 4)), (6, (1 / 2)), (11, (1 / 4))]

def x7Wedge1D2K1G2C2 : X7Evidence := .floor [(0, (14088 / 17)), (1, (309953 / 374)), (6, (1 / 2)), (12, (1 / 4))]

def x7Wedge1D2K1G2C3 : X7Evidence := .floor [(0, (18051 / 34)), (1, (99289 / 187)), (4, (1 / 10)), (6, (1 / 2)), (13, (1 / 5))]

def x7Wedge1D2K1G2C4 : X7Evidence := .floor [(0, (11301 / 34)), (1, (62164 / 187)), (4, (1 / 6)), (6, (1 / 2)), (14, (1 / 6))]

def x7Wedge1D2K1G2C5 : X7Evidence := .floor [(0, (45357 / 238)), (1, (249523 / 1309)), (4, (3 / 14)), (6, (1 / 2)), (15, (1 / 7))]

def x7Wedge1D2K1G2C6 : X7Evidence := .floor [(1, (1326355 / 8775536)), (3, (2394250 / 2613303)), (4, (5291383 / 20906424)), (15, (1 / 14)), (16, (2175197 / 41812848))]

def x7Wedge1D2K1G2C7 : X7Evidence := .floor [(0, (2359 / 37365592)), (3, (1699900 / 2472723)), (4, (59346905 / 178036056)), (16, (1 / 16)), (17, (927077 / 44509014))]

def x7Wedge1D2K1G2C8 : X7Evidence := .floor [(0, (37099 / 299200)), (3, (1 / 2)), (4, (67752077 / 178200000)), (16, (1547923 / 39600000)), (17, (927077 / 44550000))]

def x7Wedge1D2K1G2C9 : X7Evidence := .floor [(0, (37099 / 299200)), (3, (1 / 2)), (4, (67752077 / 178200000)), (16, (1547923 / 39600000)), (17, (927077 / 44550000))]

def x7Wedge1D2K1G2 : ℕ → X7Evidence
  | 0 => x7Wedge1D2K1G2C0
  | 1 => x7Wedge1D2K1G2C0
  | 2 => x7Wedge1D2K1G2C0
  | 3 => x7Wedge1D2K1G2C1
  | 4 => x7Wedge1D2K1G2C2
  | 5 => x7Wedge1D2K1G2C3
  | 6 => x7Wedge1D2K1G2C4
  | 7 => x7Wedge1D2K1G2C5
  | 8 => x7Wedge1D2K1G2C6
  | 9 => x7Wedge1D2K1G2C7
  | 10 => x7Wedge1D2K1G2C8
  | 11 => x7Wedge1D2K1G2C9
  | _ => .floor []

def x7Wedge1D2K1G1C0 : X7Evidence := .floor [(0, (132978 / 119)), (1, (2926043 / 2618)), (2, (1 / 2)), (6, (1 / 2)), (10, (1 / 4))]

def x7Wedge1D2K1G1C1 : X7Evidence := .floor [(0, (14088 / 17)), (1, (309953 / 374)), (6, (1 / 2)), (11, (1 / 4))]

def x7Wedge1D2K1G1C2 : X7Evidence := .floor [(0, (11301 / 34)), (1, (62164 / 187)), (4, (1 / 6)), (6, (1 / 2)), (12, (1 / 6))]

def x7Wedge1D2K1G1C3 : X7Evidence := .floor [(0, (5727 / 68)), (1, (63031 / 748)), (4, (1 / 4)), (6, (1 / 2)), (13, (1 / 8))]

def x7Wedge1D2K1G1C4 : X7Evidence := .floor [(1, (2059745 / 3970384)), (3, (52750 / 35829)), (4, (258751 / 1433160)), (13, (1 / 16)), (14, (69671 / 716580))]

def x7Wedge1D2K1G1C5 : X7Evidence := .floor [(0, (37099 / 299200)), (3, (1 / 2)), (4, (67752077 / 178200000)), (13, (3527923 / 71280000)), (14, (927077 / 89100000))]

def x7Wedge1D2K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge1D2K1G1C0
  | 1 => x7Wedge1D2K1G1C0
  | 2 => x7Wedge1D2K1G1C0
  | 3 => x7Wedge1D2K1G1C1
  | 4 => x7Wedge1D2K1G1C1
  | 5 => x7Wedge1D2K1G1C2
  | 6 => x7Wedge1D2K1G1C2
  | 7 => x7Wedge1D2K1G1C3
  | 8 => x7Wedge1D2K1G1C3
  | 9 => x7Wedge1D2K1G1C4
  | 10 => x7Wedge1D2K1G1C4
  | 11 => x7Wedge1D2K1G1C5
  | _ => .floor []

def x7Wedge1D2K2G2C0 : X7Evidence := .floor [(0, (253125 / 1250216)), (4, (304751 / 1250216)), (6, (315155 / 1250216)), (10, (2601 / 1250216))]

def x7Wedge1D2K2G2C1 : X7Evidence := .floor [(0, (331364439 / 1653800060)), (3, (208080 / 82690003)), (4, (80193043 / 330760012)), (6, (83522323 / 330760012)), (11, (208080 / 82690003))]

def x7Wedge1D2K2G2C2 : X7Evidence := .floor [(0, (11714949 / 59420660)), (3, (208080 / 32681363)), (4, (31432883 / 130725452)), (6, (33097523 / 130725452)), (12, (104040 / 32681363))]

def x7Wedge1D2K2G2C3 : X7Evidence := .floor [(0, (184093317 / 960708980)), (3, (624240 / 48035449)), (4, (45538489 / 192141796)), (6, (48867769 / 192141796)), (13, (208080 / 48035449))]

def x7Wedge1D2K2G2C4 : X7Evidence := .floor [(0, (27614439 / 153540860)), (3, (208080 / 7677043)), (4, (7052803 / 30708172)), (6, (7885123 / 30708172)), (14, (52020 / 7677043))]

def x7Wedge1D2K2G2C5 : X7Evidence := .floor [(0, (194967 / 1325500)), (3, (2448 / 13255)), (4, (58931 / 265100)), (6, (49139 / 265100)), (14, (612 / 66275))]

def x7Wedge1D2K2G2C6 : X7Evidence := .floor [(0, (194967 / 1325500)), (3, (2448 / 13255)), (4, (58931 / 265100)), (6, (49139 / 265100)), (14, (612 / 66275))]

def x7Wedge1D2K2G2C7 : X7Evidence := .floor [(0, (194967 / 1325500)), (3, (2448 / 13255)), (4, (58931 / 265100)), (6, (49139 / 265100)), (14, (612 / 66275))]

def x7Wedge1D2K2G2 : ℕ → X7Evidence
  | 0 => x7Wedge1D2K2G2C0
  | 1 => x7Wedge1D2K2G2C0
  | 2 => x7Wedge1D2K2G2C0
  | 3 => x7Wedge1D2K2G2C0
  | 4 => x7Wedge1D2K2G2C0
  | 5 => x7Wedge1D2K2G2C1
  | 6 => x7Wedge1D2K2G2C2
  | 7 => x7Wedge1D2K2G2C3
  | 8 => x7Wedge1D2K2G2C4
  | 9 => x7Wedge1D2K2G2C5
  | 10 => x7Wedge1D2K2G2C6
  | 11 => x7Wedge1D2K2G2C7
  | _ => .floor []

def x7Wedge1D2K2G1C0 : X7Evidence := .floor [(0, (253125 / 1250216)), (4, (304751 / 1250216)), (6, (315155 / 1250216)), (10, (2601 / 1250216))]

def x7Wedge1D2K2G1C1 : X7Evidence := .floor [(0, (11714949 / 59420660)), (3, (208080 / 32681363)), (4, (31432883 / 130725452)), (6, (33097523 / 130725452)), (11, (104040 / 32681363))]

def x7Wedge1D2K2G1C2 : X7Evidence := .floor [(0, (27614439 / 153540860)), (3, (208080 / 7677043)), (4, (7052803 / 30708172)), (6, (7885123 / 30708172)), (12, (52020 / 7677043))]

def x7Wedge1D2K2G1C3 : X7Evidence := .floor [(0, (194967 / 1325500)), (3, (2448 / 13255)), (4, (58931 / 265100)), (6, (49139 / 265100)), (12, (612 / 66275))]

def x7Wedge1D2K2G1C4 : X7Evidence := .floor [(0, (194967 / 1325500)), (3, (2448 / 13255)), (4, (58931 / 265100)), (6, (49139 / 265100)), (12, (612 / 66275))]

def x7Wedge1D2K2G1 : ℕ → X7Evidence
  | 0 => x7Wedge1D2K2G1C0
  | 1 => x7Wedge1D2K2G1C0
  | 2 => x7Wedge1D2K2G1C0
  | 3 => x7Wedge1D2K2G1C0
  | 4 => x7Wedge1D2K2G1C0
  | 5 => x7Wedge1D2K2G1C1
  | 6 => x7Wedge1D2K2G1C1
  | 7 => x7Wedge1D2K2G1C2
  | 8 => x7Wedge1D2K2G1C2
  | 9 => x7Wedge1D2K2G1C3
  | 10 => x7Wedge1D2K2G1C3
  | 11 => x7Wedge1D2K2G1C4
  | _ => .floor []

def x7Wedge1D3K1G3C0 : X7Evidence := .floor [(0, (13057 / 17)), (1, (430813 / 561)), (6, (1 / 3)), (10, (1 / 6))]

def x7Wedge1D3K1G3C1 : X7Evidence := .floor [(0, (7432 / 17)), (1, (245188 / 561)), (4, (1 / 9)), (6, (1 / 3)), (11, (1 / 9))]

def x7Wedge1D3K1G3C2 : X7Evidence := .floor [(0, (9239 / 34)), (1, (304751 / 1122)), (4, (1 / 6)), (6, (1 / 3)), (12, (1 / 12))]

def x7Wedge1D3K1G3C3 : X7Evidence := .floor [(0, (2932 / 17)), (1, (96688 / 561)), (4, (1 / 5)), (6, (1 / 3)), (13, (1 / 15))]

def x7Wedge1D3K1G3C4 : X7Evidence := .floor [(0, (1807 / 17)), (1, (59563 / 561)), (4, (2 / 9)), (6, (1 / 3)), (14, (1 / 18))]

def x7Wedge1D3K1G3C5 : X7Evidence := .floor [(0, (7024 / 119)), (1, (231316 / 3927)), (4, (5 / 21)), (6, (1 / 3)), (15, (1 / 21))]

def x7Wedge1D3K1G3C6 : X7Evidence := .floor [(1, (175495 / 2193884)), (3, (2113000 / 2613303)), (4, (1059031 / 5226606)), (15, (1 / 21)), (16, (185399 / 10453212))]

def x7Wedge1D3K1G3C7 : X7Evidence := .floor [(0, (1033 / 74800)), (3, (2 / 3)), (4, (10956959 / 44550000)), (15, (180541 / 11137500)), (16, (2448713 / 89100000))]

def x7Wedge1D3K1G3C8 : X7Evidence := .floor [(0, (1033 / 74800)), (3, (2 / 3)), (4, (10956959 / 44550000)), (15, (180541 / 11137500)), (16, (2448713 / 89100000))]

def x7Wedge1D3K1G3C9 : X7Evidence := .floor [(0, (1033 / 74800)), (3, (2 / 3)), (4, (10956959 / 44550000)), (15, (180541 / 11137500)), (16, (2448713 / 89100000))]

def x7Wedge1D3K1G3 : ℕ → X7Evidence
  | 0 => x7Wedge1D3K1G3C0
  | 1 => x7Wedge1D3K1G3C0
  | 2 => x7Wedge1D3K1G3C0
  | 3 => x7Wedge1D3K1G3C1
  | 4 => x7Wedge1D3K1G3C2
  | 5 => x7Wedge1D3K1G3C3
  | 6 => x7Wedge1D3K1G3C4
  | 7 => x7Wedge1D3K1G3C5
  | 8 => x7Wedge1D3K1G3C6
  | 9 => x7Wedge1D3K1G3C7
  | 10 => x7Wedge1D3K1G3C8
  | 11 => x7Wedge1D3K1G3C9
  | _ => .floor []

def x7Wedge1D3K1G1C0 : X7Evidence := .floor [(0, (7432 / 17)), (1, (245188 / 561)), (4, (1 / 9)), (6, (1 / 3)), (10, (1 / 9))]

def x7Wedge1D3K1G1C1 : X7Evidence := .floor [(0, (1807 / 17)), (1, (59563 / 561)), (4, (2 / 9)), (6, (1 / 3)), (11, (1 / 18))]

def x7Wedge1D3K1G1C2 : X7Evidence := .floor [(0, (363676 / 4121205)), (3, (369920 / 7418169)), (4, (16569221 / 66763521)), (6, (1 / 3)), (12, (2842643 / 66763521))]

def x7Wedge1D3K1G1C3 : X7Evidence := .floor [(0, (6273411 / 32004445)), (3, (2127040 / 19202667)), (4, (51922715 / 172824003)), (6, (1186082 / 6400889)), (12, (2842643 / 172824003))]

def x7Wedge1D3K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge1D3K1G1C0
  | 1 => x7Wedge1D3K1G1C0
  | 2 => x7Wedge1D3K1G1C0
  | 3 => x7Wedge1D3K1G1C0
  | 4 => x7Wedge1D3K1G1C1
  | 5 => x7Wedge1D3K1G1C1
  | 6 => x7Wedge1D3K1G1C1
  | 7 => x7Wedge1D3K1G1C2
  | 8 => x7Wedge1D3K1G1C2
  | 9 => x7Wedge1D3K1G1C2
  | 10 => x7Wedge1D3K1G1C3
  | 11 => x7Wedge1D3K1G1C3
  | _ => .floor []

def x7Wedge1D4K1G4C0 : X7Evidence := .floor [(0, (1196973 / 5907220)), (3, (23120 / 7974747)), (4, (7882267 / 31898988)), (6, (1 / 4)), (10, (11560 / 7974747))]

def x7Wedge1D4K1G4C1 : X7Evidence := .floor [(0, (6272757 / 31164980)), (3, (23120 / 4674747)), (4, (13839281 / 56096964)), (6, (1 / 4)), (11, (23120 / 14024241))]

def x7Wedge1D4K1G4C2 : X7Evidence := .floor [(0, (1340919 / 6721660)), (3, (23120 / 3024747)), (4, (2978507 / 12098988)), (6, (1 / 4)), (12, (5780 / 3024747))]

def x7Wedge1D4K1G4C3 : X7Evidence := .floor [(0, (17469 / 88660)), (3, (1360 / 119691)), (4, (117515 / 478764)), (6, (1 / 4)), (13, (272 / 119691))]

def x7Wedge1D4K1G4C4 : X7Evidence := .floor [(0, (1772757 / 9164980)), (3, (23120 / 1374747)), (4, (4031761 / 16496964)), (6, (1 / 4)), (14, (11560 / 4124241))]

def x7Wedge1D4K1G4C5 : X7Evidence := .floor [(0, (2636433 / 14051620)), (3, (161840 / 6323229)), (4, (6138269 / 25292916)), (6, (1 / 4)), (15, (23120 / 6323229))]

def x7Wedge1D4K1G4C6 : X7Evidence := .floor [(1, (779585 / 17551072)), (3, (1972375 / 2613303)), (4, (7416989 / 41812848)), (15, (1 / 28)), (16, (49591 / 83625696))]

def x7Wedge1D4K1G4C7 : X7Evidence := .floor [(1, (24703 / 598400)), (3, (3 / 4)), (4, (4828513 / 27000000)), (15, (233987 / 6750000)), (16, (49591 / 54000000))]

def x7Wedge1D4K1G4C8 : X7Evidence := .floor [(1, (24703 / 598400)), (3, (3 / 4)), (4, (4828513 / 27000000)), (15, (233987 / 6750000)), (16, (49591 / 54000000))]

def x7Wedge1D4K1G4C9 : X7Evidence := .floor [(1, (24703 / 598400)), (3, (3 / 4)), (4, (4828513 / 27000000)), (15, (233987 / 6750000)), (16, (49591 / 54000000))]

def x7Wedge1D4K1G4 : ℕ → X7Evidence
  | 0 => x7Wedge1D4K1G4C0
  | 1 => x7Wedge1D4K1G4C0
  | 2 => x7Wedge1D4K1G4C0
  | 3 => x7Wedge1D4K1G4C1
  | 4 => x7Wedge1D4K1G4C2
  | 5 => x7Wedge1D4K1G4C3
  | 6 => x7Wedge1D4K1G4C4
  | 7 => x7Wedge1D4K1G4C5
  | 8 => x7Wedge1D4K1G4C6
  | 9 => x7Wedge1D4K1G4C7
  | 10 => x7Wedge1D4K1G4C8
  | 11 => x7Wedge1D4K1G4C9
  | _ => .floor []

def x7Wedge1D4K1G1C0 : X7Evidence := .floor [(0, (1340919 / 6721660)), (3, (23120 / 3024747)), (4, (2978507 / 12098988)), (6, (1 / 4)), (10, (5780 / 3024747))]

def x7Wedge1D4K1G1C1 : X7Evidence := .floor [(0, (2181 / 12340)), (3, (23120 / 549747)), (4, (526627 / 2198988)), (6, (1 / 4)), (11, (2890 / 549747))]

def x7Wedge1D4K1G1C2 : X7Evidence := .floor [(0, (11968317 / 78517780)), (3, (624240 / 3925889)), (4, (3717809 / 15703556)), (6, (3093569 / 15703556)), (11, (26010 / 3925889))]

def x7Wedge1D4K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge1D4K1G1C0
  | 1 => x7Wedge1D4K1G1C0
  | 2 => x7Wedge1D4K1G1C0
  | 3 => x7Wedge1D4K1G1C0
  | 4 => x7Wedge1D4K1G1C0
  | 5 => x7Wedge1D4K1G1C1
  | 6 => x7Wedge1D4K1G1C1
  | 7 => x7Wedge1D4K1G1C1
  | 8 => x7Wedge1D4K1G1C1
  | 9 => x7Wedge1D4K1G1C2
  | 10 => x7Wedge1D4K1G1C2
  | 11 => x7Wedge1D4K1G1C2
  | _ => .floor []

def x7Wedge1D4K1G2C0 : X7Evidence := .floor [(0, (1196973 / 5907220)), (3, (23120 / 7974747)), (4, (7882267 / 31898988)), (6, (1 / 4)), (10, (11560 / 7974747))]

def x7Wedge1D4K1G2C1 : X7Evidence := .floor [(0, (1340919 / 6721660)), (3, (23120 / 3024747)), (4, (2978507 / 12098988)), (6, (1 / 4)), (11, (5780 / 3024747))]

def x7Wedge1D4K1G2C2 : X7Evidence := .floor [(0, (1772757 / 9164980)), (3, (23120 / 1374747)), (4, (4031761 / 16496964)), (6, (1 / 4)), (12, (11560 / 4124241))]

def x7Wedge1D4K1G2C3 : X7Evidence := .floor [(0, (2181 / 12340)), (3, (23120 / 549747)), (4, (526627 / 2198988)), (6, (1 / 4)), (13, (2890 / 549747))]

def x7Wedge1D4K1G2C4 : X7Evidence := .floor [(0, (11968317 / 78517780)), (3, (624240 / 3925889)), (4, (3717809 / 15703556)), (6, (3093569 / 15703556)), (13, (26010 / 3925889))]

def x7Wedge1D4K1G2C5 : X7Evidence := .floor [(0, (11968317 / 78517780)), (3, (624240 / 3925889)), (4, (3717809 / 15703556)), (6, (3093569 / 15703556)), (13, (26010 / 3925889))]

def x7Wedge1D4K1G2 : ℕ → X7Evidence
  | 0 => x7Wedge1D4K1G2C0
  | 1 => x7Wedge1D4K1G2C0
  | 2 => x7Wedge1D4K1G2C0
  | 3 => x7Wedge1D4K1G2C1
  | 4 => x7Wedge1D4K1G2C1
  | 5 => x7Wedge1D4K1G2C2
  | 6 => x7Wedge1D4K1G2C2
  | 7 => x7Wedge1D4K1G2C3
  | 8 => x7Wedge1D4K1G2C3
  | 9 => x7Wedge1D4K1G2C4
  | 10 => x7Wedge1D4K1G2C4
  | 11 => x7Wedge1D4K1G2C5
  | _ => .floor []

def x7Wedge1D5K1G5C0 : X7Evidence := .floor [(0, (271887 / 34000)), (1, (1178003 / 149600)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge1D5K1G5C1 : X7Evidence := .floor [(0, (271887 / 34000)), (1, (1178003 / 149600)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge1D5K1G5C2 : X7Evidence := .floor [(0, (271887 / 34000)), (1, (1178003 / 149600)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge1D5K1G5C3 : X7Evidence := .floor [(0, (271887 / 34000)), (1, (1178003 / 149600)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge1D5K1G5C4 : X7Evidence := .floor [(0, (271887 / 34000)), (1, (1178003 / 149600)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge1D5K1G5C5 : X7Evidence := .floor [(0, (271887 / 34000)), (1, (1178003 / 149600)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge1D5K1G5C6 : X7Evidence := .floor [(0, (271887 / 34000)), (1, (1178003 / 149600)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge1D5K1G5C7 : X7Evidence := .floor [(0, (271887 / 34000)), (1, (1178003 / 149600)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge1D5K1G5C8 : X7Evidence := .floor [(0, (271887 / 34000)), (1, (1178003 / 149600)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge1D5K1G5C9 : X7Evidence := .floor [(0, (271887 / 34000)), (1, (1178003 / 149600)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge1D5K1G5 : ℕ → X7Evidence
  | 0 => x7Wedge1D5K1G5C0
  | 1 => x7Wedge1D5K1G5C0
  | 2 => x7Wedge1D5K1G5C0
  | 3 => x7Wedge1D5K1G5C1
  | 4 => x7Wedge1D5K1G5C2
  | 5 => x7Wedge1D5K1G5C3
  | 6 => x7Wedge1D5K1G5C4
  | 7 => x7Wedge1D5K1G5C5
  | 8 => x7Wedge1D5K1G5C6
  | 9 => x7Wedge1D5K1G5C7
  | 10 => x7Wedge1D5K1G5C8
  | 11 => x7Wedge1D5K1G5C9
  | _ => .floor []

def x7Wedge1D5K1G1C0 : X7Evidence := .floor [(0, (271887 / 34000)), (1, (1178003 / 149600)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge1D5K1G1C1 : X7Evidence := .floor [(0, (271887 / 34000)), (1, (1178003 / 149600)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge1D5K1G1C2 : X7Evidence := .floor [(0, (271887 / 34000)), (1, (1178003 / 149600)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge1D5K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge1D5K1G1C0
  | 1 => x7Wedge1D5K1G1C0
  | 2 => x7Wedge1D5K1G1C0
  | 3 => x7Wedge1D5K1G1C0
  | 4 => x7Wedge1D5K1G1C0
  | 5 => x7Wedge1D5K1G1C0
  | 6 => x7Wedge1D5K1G1C1
  | 7 => x7Wedge1D5K1G1C1
  | 8 => x7Wedge1D5K1G1C1
  | 9 => x7Wedge1D5K1G1C1
  | 10 => x7Wedge1D5K1G1C1
  | 11 => x7Wedge1D5K1G1C2
  | _ => .floor []

def x7Wedge1Cases : X7Type → ℕ → X7Evidence
  | ⟨1, 1, 0⟩ => x7Wedge1D1K1G1
  | ⟨1, 2, 0⟩ => x7Wedge1D1K2G1
  | ⟨1, 3, 0⟩ => x7Wedge1D1K3G1
  | ⟨1, 4, 0⟩ => x7Wedge1D1K4G1
  | ⟨1, 5, 0⟩ => x7Wedge1D1K5G1
  | ⟨2, 1, 0⟩ => x7Wedge1D2K1G2
  | ⟨2, 1, 1⟩ => x7Wedge1D2K1G1
  | ⟨2, 2, 0⟩ => x7Wedge1D2K2G2
  | ⟨2, 2, 1⟩ => x7Wedge1D2K2G1
  | ⟨3, 1, 0⟩ => x7Wedge1D3K1G3
  | ⟨3, 1, 1⟩ => x7Wedge1D3K1G1
  | ⟨3, 1, 2⟩ => x7Wedge1D3K1G1
  | ⟨4, 1, 0⟩ => x7Wedge1D4K1G4
  | ⟨4, 1, 1⟩ => x7Wedge1D4K1G1
  | ⟨4, 1, 2⟩ => x7Wedge1D4K1G2
  | ⟨4, 1, 3⟩ => x7Wedge1D4K1G1
  | ⟨5, 1, 0⟩ => x7Wedge1D5K1G5
  | ⟨5, 1, 1⟩ => x7Wedge1D5K1G1
  | ⟨5, 1, 2⟩ => x7Wedge1D5K1G1
  | ⟨5, 1, 3⟩ => x7Wedge1D5K1G1
  | ⟨5, 1, 4⟩ => x7Wedge1D5K1G1
  | _ => fun _ => .floor []

theorem x7Wedge1Cases_ok : ∀ ty ∈ x7Types, ∀ q ≤ 11,
    (x7Wedge1Cases ty q).ok x7Wedge1Cell ty q = true := by
  intro ty hty q hq
  simp only [x7Types, List.mem_cons, List.not_mem_nil, or_false] at hty
  rcases hty with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> interval_cases q <;> decide +kernel

def x7Wedge1Strip : X7Strip x7Types := ⟨x7Wedge1Cell, x7Wedge1Cases, x7Wedge1Cases_ok⟩

end Erdos361.Certificates.Row24Signed
