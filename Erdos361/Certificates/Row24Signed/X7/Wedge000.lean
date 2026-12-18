module

public import Erdos361.Certificates.Row24Signed.X7Checker
import Mathlib.Tactic.IntervalCases

/-! # Donor cuts for the lower packing wedge -/

@[expose] public section

namespace Erdos361.Certificates.Row24Signed

def x7Wedge0Cell : Cell := ⟨(8881 / 20250), (22211 / 50625), (18 / 77), (-24 / 77), (-3277847 / 17000000), (8991 / 13600), 0⟩

def x7Wedge0D1K1G1C0 : X7Evidence := .floor [(0, (2836395 / 1309)), (1, (2837925 / 1309)), (2, 2), (6, 1), (10, (1 / 2))]

def x7Wedge0D1K1G1C1 : X7Evidence := .floor [(0, (2458209 / 1309)), (1, (2459535 / 1309)), (2, (3 / 2)), (6, 1), (11, (1 / 2))]

def x7Wedge0D1K1G1C2 : X7Evidence := .floor [(0, (189093 / 119)), (1, (189195 / 119)), (2, 1), (6, 1), (12, (1 / 2))]

def x7Wedge0D1K1G1C3 : X7Evidence := .floor [(0, (1701837 / 1309)), (1, (1702755 / 1309)), (2, (1 / 2)), (6, 1), (13, (1 / 2))]

def x7Wedge0D1K1G1C4 : X7Evidence := .floor [(0, (189093 / 187)), (1, (189195 / 187)), (6, 1), (14, (1 / 2))]

def x7Wedge0D1K1G1C5 : X7Evidence := .floor [(0, (766776 / 1309)), (1, (767490 / 1309)), (4, (1 / 7)), (6, 1), (15, (3 / 7))]

def x7Wedge0D1K1G1C6 : X7Evidence := .floor [(1, (79987 / 220269)), (3, (42836800 / 34634061)), (4, (14029415 / 34634061)), (15, (1 / 7)), (16, (5354600 / 34634061))]

def x7Wedge0D1K1G1C7 : X7Evidence := .floor [(1, (6180133 / 18682796)), (3, (2937400 / 2472723)), (4, (43264321 / 89018028)), (16, (1 / 8)), (17, (2937400 / 22254507))]

def x7Wedge0D1K1G1C8 : X7Evidence := .floor [(1, (1009 / 6083)), (3, (462400 / 492723)), (4, (290749 / 492723)), (17, (1 / 9)), (18, (46240 / 492723))]

def x7Wedge0D1K1G1C9 : X7Evidence := .floor [(0, (5 / 11)), (4, (17444 / 22275)), (17, (376 / 4455)), (18, (119 / 4950))]

def x7Wedge0D1K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge0D1K1G1C0
  | 1 => x7Wedge0D1K1G1C0
  | 2 => x7Wedge0D1K1G1C0
  | 3 => x7Wedge0D1K1G1C1
  | 4 => x7Wedge0D1K1G1C2
  | 5 => x7Wedge0D1K1G1C3
  | 6 => x7Wedge0D1K1G1C4
  | 7 => x7Wedge0D1K1G1C5
  | 8 => x7Wedge0D1K1G1C6
  | 9 => x7Wedge0D1K1G1C7
  | 10 => x7Wedge0D1K1G1C8
  | 11 => x7Wedge0D1K1G1C9
  | _ => .floor []

def x7Wedge0D1K2G1C0 : X7Evidence := .floor [(1, (151875 / 397796)), (2, 1), (4, (169483 / 397796)), (6, (208703 / 397796)), (10, (9805 / 397796))]

def x7Wedge0D1K2G1C1 : X7Evidence := .floor [(0, (1486127 / 3927)), (1, (1487980 / 3927)), (2, (5 / 6)), (6, (2 / 3)), (11, (1 / 6))]

def x7Wedge0D1K2G1C2 : X7Evidence := .floor [(0, (65173 / 231)), (1, (65270 / 231)), (2, (2 / 3)), (6, (2 / 3)), (12, (1 / 6))]

def x7Wedge0D1K2G1C3 : X7Evidence := .floor [(0, (729755 / 3927)), (1, (731200 / 3927)), (2, (1 / 2)), (6, (2 / 3)), (13, (1 / 6))]

def x7Wedge0D1K2G1C4 : X7Evidence := .floor [(0, (351569 / 3927)), (1, (352810 / 3927)), (2, (1 / 3)), (6, (2 / 3)), (14, (1 / 6))]

def x7Wedge0D1K2G1C5 : X7Evidence := .floor [(1, (411758 / 4877521)), (3, (1722400 / 2112723)), (4, (4531066 / 38733255)), (14, (18233861 / 232399530)), (15, (5718631 / 116199765))]

def x7Wedge0D1K2G1C6 : X7Evidence := .floor [(0, (7084340 / 42209453)), (3, (87220000 / 201115629)), (4, (20181457 / 67038543)), (14, (12289403 / 402231258)), (15, (7193113 / 201115629))]

def x7Wedge0D1K2G1C7 : X7Evidence := .floor [(0, (7084340 / 42209453)), (3, (87220000 / 201115629)), (4, (20181457 / 67038543)), (14, (12289403 / 402231258)), (15, (7193113 / 201115629))]

def x7Wedge0D1K2G1 : ℕ → X7Evidence
  | 0 => x7Wedge0D1K2G1C0
  | 1 => x7Wedge0D1K2G1C0
  | 2 => x7Wedge0D1K2G1C0
  | 3 => x7Wedge0D1K2G1C0
  | 4 => x7Wedge0D1K2G1C0
  | 5 => x7Wedge0D1K2G1C1
  | 6 => x7Wedge0D1K2G1C2
  | 7 => x7Wedge0D1K2G1C3
  | 8 => x7Wedge0D1K2G1C4
  | 9 => x7Wedge0D1K2G1C5
  | 10 => x7Wedge0D1K2G1C6
  | 11 => x7Wedge0D1K2G1C7
  | _ => .floor []

def x7Wedge0D1K3G1C0 : X7Evidence := .floor [(1, (33750 / 1234003)), (2, (453355 / 1234003)), (4, (327293 / 1234003)), (6, (453355 / 1234003)), (10, (63031 / 3702009))]

def x7Wedge0D1K3G1C1 : X7Evidence := .floor [(1, (33750 / 855817)), (2, (918848 / 2567451)), (4, (201231 / 855817)), (6, (327293 / 855817)), (11, (63031 / 2567451))]

def x7Wedge0D1K3G1C2 : X7Evidence := .floor [(1, (33750 / 477631)), (2, (1 / 3)), (4, (75169 / 477631)), (6, (201231 / 477631)), (12, (63031 / 1432893))]

def x7Wedge0D1K3G1C3 : X7Evidence := .floor [(0, (195 / 2409869)), (3, (23680000 / 34446951)), (4, (1919 / 34446951)), (12, (4305629 / 68893902)), (13, (239095 / 11482317))]

def x7Wedge0D1K3G1C4 : X7Evidence := .floor [(0, (2147245 / 25112604)), (3, (50095000 / 89740629)), (4, (10449371 / 89740629)), (12, (4148758 / 89740629)), (13, (239095 / 29913543))]

def x7Wedge0D1K3G1C5 : X7Evidence := .floor [(0, (2147245 / 25112604)), (3, (50095000 / 89740629)), (4, (10449371 / 89740629)), (12, (4148758 / 89740629)), (13, (239095 / 29913543))]

def x7Wedge0D1K3G1 : ℕ → X7Evidence
  | 0 => x7Wedge0D1K3G1C0
  | 1 => x7Wedge0D1K3G1C0
  | 2 => x7Wedge0D1K3G1C0
  | 3 => x7Wedge0D1K3G1C0
  | 4 => x7Wedge0D1K3G1C0
  | 5 => x7Wedge0D1K3G1C0
  | 6 => x7Wedge0D1K3G1C0
  | 7 => x7Wedge0D1K3G1C1
  | 8 => x7Wedge0D1K3G1C2
  | 9 => x7Wedge0D1K3G1C3
  | 10 => x7Wedge0D1K3G1C4
  | 11 => x7Wedge0D1K3G1C5
  | _ => .floor []

def x7Wedge0D1K4G1C0 : X7Evidence := .floor [(0, (10125 / 75442)), (2, (2499 / 37721)), (4, (12613 / 75442)), (6, (22609 / 75442)), (10, (2499 / 150884))]

def x7Wedge0D1K4G1C1 : X7Evidence := .floor [(0, (263331 / 3481456)), (3, (114750 / 217591)), (4, (26341 / 870364)), (6, (26341 / 870364)), (10, (19125 / 435182))]

def x7Wedge0D1K4G1C2 : X7Evidence := .floor [(0, (263331 / 3481456)), (3, (114750 / 217591)), (4, (26341 / 870364)), (6, (26341 / 870364)), (10, (19125 / 435182))]

def x7Wedge0D1K4G1C3 : X7Evidence := .floor [(0, (263331 / 3481456)), (3, (114750 / 217591)), (4, (26341 / 870364)), (6, (26341 / 870364)), (10, (19125 / 435182))]

def x7Wedge0D1K4G1 : ℕ → X7Evidence
  | 0 => x7Wedge0D1K4G1C0
  | 1 => x7Wedge0D1K4G1C0
  | 2 => x7Wedge0D1K4G1C0
  | 3 => x7Wedge0D1K4G1C0
  | 4 => x7Wedge0D1K4G1C0
  | 5 => x7Wedge0D1K4G1C0
  | 6 => x7Wedge0D1K4G1C0
  | 7 => x7Wedge0D1K4G1C0
  | 8 => x7Wedge0D1K4G1C0
  | 9 => x7Wedge0D1K4G1C1
  | 10 => x7Wedge0D1K4G1C2
  | 11 => x7Wedge0D1K4G1C3
  | _ => .floor []

def x7Wedge0D1K5G1C0 : X7Evidence := .floor [(0, (1178003 / 149600)), (1, (1449629 / 187000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge0D1K5G1C1 : X7Evidence := .floor [(0, (1178003 / 149600)), (1, (1449629 / 187000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge0D1K5G1 : ℕ → X7Evidence
  | 0 => x7Wedge0D1K5G1C0
  | 1 => x7Wedge0D1K5G1C0
  | 2 => x7Wedge0D1K5G1C0
  | 3 => x7Wedge0D1K5G1C0
  | 4 => x7Wedge0D1K5G1C0
  | 5 => x7Wedge0D1K5G1C0
  | 6 => x7Wedge0D1K5G1C0
  | 7 => x7Wedge0D1K5G1C0
  | 8 => x7Wedge0D1K5G1C0
  | 9 => x7Wedge0D1K5G1C0
  | 10 => x7Wedge0D1K5G1C0
  | 11 => x7Wedge0D1K5G1C1
  | _ => .floor []

def x7Wedge0D2K1G2C0 : X7Evidence := .floor [(0, (2926043 / 2618)), (1, (1463285 / 1309)), (2, (1 / 2)), (6, (1 / 2)), (10, (1 / 4))]

def x7Wedge0D2K1G2C1 : X7Evidence := .floor [(0, (2547857 / 2618)), (1, (1274090 / 1309)), (2, (1 / 4)), (6, (1 / 2)), (11, (1 / 4))]

def x7Wedge0D2K1G2C2 : X7Evidence := .floor [(0, (309953 / 374)), (1, (154985 / 187)), (6, (1 / 2)), (12, (1 / 4))]

def x7Wedge0D2K1G2C3 : X7Evidence := .floor [(0, (99289 / 187)), (1, (198595 / 374)), (4, (1 / 10)), (6, (1 / 2)), (13, (1 / 5))]

def x7Wedge0D2K1G2C4 : X7Evidence := .floor [(0, (62164 / 187)), (1, (124345 / 374)), (4, (1 / 6)), (6, (1 / 2)), (14, (1 / 6))]

def x7Wedge0D2K1G2C5 : X7Evidence := .floor [(0, (249523 / 1309)), (1, (499165 / 2618)), (4, (3 / 14)), (6, (1 / 2)), (15, (1 / 7))]

def x7Wedge0D2K1G2C6 : X7Evidence := .floor [(1, (265271 / 1762152)), (3, (31699300 / 34634061)), (4, (70189921 / 277072488)), (15, (1 / 14)), (16, (28764539 / 554144976))]

def x7Wedge0D2K1G2C7 : X7Evidence := .floor [(0, (11795 / 188322464)), (3, (2141875 / 3115629)), (4, (74777015 / 224325288)), (16, (1 / 16)), (17, (1168121 / 56081322))]

def x7Wedge0D2K1G2C8 : X7Evidence := .floor [(0, (37099 / 299200)), (3, (1 / 2)), (4, (84699371 / 222750000)), (16, (1925629 / 49500000)), (17, (1168121 / 55687500))]

def x7Wedge0D2K1G2C9 : X7Evidence := .floor [(0, (37099 / 299200)), (3, (1 / 2)), (4, (84699371 / 222750000)), (16, (1925629 / 49500000)), (17, (1168121 / 55687500))]

def x7Wedge0D2K1G2 : ℕ → X7Evidence
  | 0 => x7Wedge0D2K1G2C0
  | 1 => x7Wedge0D2K1G2C0
  | 2 => x7Wedge0D2K1G2C0
  | 3 => x7Wedge0D2K1G2C1
  | 4 => x7Wedge0D2K1G2C2
  | 5 => x7Wedge0D2K1G2C3
  | 6 => x7Wedge0D2K1G2C4
  | 7 => x7Wedge0D2K1G2C5
  | 8 => x7Wedge0D2K1G2C6
  | 9 => x7Wedge0D2K1G2C7
  | 10 => x7Wedge0D2K1G2C8
  | 11 => x7Wedge0D2K1G2C9
  | _ => .floor []

def x7Wedge0D2K1G1C0 : X7Evidence := .floor [(0, (2926043 / 2618)), (1, (1463285 / 1309)), (2, (1 / 2)), (6, (1 / 2)), (10, (1 / 4))]

def x7Wedge0D2K1G1C1 : X7Evidence := .floor [(0, (309953 / 374)), (1, (154985 / 187)), (6, (1 / 2)), (11, (1 / 4))]

def x7Wedge0D2K1G1C2 : X7Evidence := .floor [(0, (62164 / 187)), (1, (124345 / 374)), (4, (1 / 6)), (6, (1 / 2)), (12, (1 / 6))]

def x7Wedge0D2K1G1C3 : X7Evidence := .floor [(0, (63031 / 748)), (1, (63065 / 748)), (4, (1 / 4)), (6, (1 / 2)), (13, (1 / 8))]

def x7Wedge0D2K1G1C4 : X7Evidence := .floor [(1, (411949 / 827288)), (3, (709900 / 492723)), (4, (3682537 / 19708920)), (13, (1 / 16)), (14, (927077 / 9854460))]

def x7Wedge0D2K1G1C5 : X7Evidence := .floor [(0, (37099 / 299200)), (3, (1 / 2)), (4, (84699371 / 222750000)), (13, (4400629 / 89100000)), (14, (1168121 / 111375000))]

def x7Wedge0D2K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge0D2K1G1C0
  | 1 => x7Wedge0D2K1G1C0
  | 2 => x7Wedge0D2K1G1C0
  | 3 => x7Wedge0D2K1G1C1
  | 4 => x7Wedge0D2K1G1C1
  | 5 => x7Wedge0D2K1G1C2
  | 6 => x7Wedge0D2K1G1C2
  | 7 => x7Wedge0D2K1G1C3
  | 8 => x7Wedge0D2K1G1C3
  | 9 => x7Wedge0D2K1G1C4
  | 10 => x7Wedge0D2K1G1C4
  | 11 => x7Wedge0D2K1G1C5
  | _ => .floor []

def x7Wedge0D2K2G2C0 : X7Evidence := .floor [(0, (50625 / 250118)), (4, (60923 / 250118)), (6, (63065 / 250118)), (10, (1071 / 500236))]

def x7Wedge0D2K2G2C1 : X7Evidence := .floor [(0, (47337777 / 236399152)), (3, (38250 / 14774947)), (4, (14315947 / 59099788)), (6, (14927947 / 59099788)), (11, (38250 / 14774947))]

def x7Wedge0D2K2G2C2 : X7Evidence := .floor [(0, (11714949 / 59483824)), (3, (267750 / 40895129)), (4, (39288629 / 163580516)), (6, (41430629 / 163580516)), (12, (133875 / 40895129))]

def x7Wedge0D2K2G2C3 : X7Evidence := .floor [(0, (184093317 / 962494192)), (3, (803250 / 60155887)), (4, (56942887 / 240623548)), (6, (61226887 / 240623548)), (13, (267750 / 60155887))]

def x7Wedge0D2K2G2C4 : X7Evidence := .floor [(0, (27614439 / 154086064)), (3, (267750 / 9630379)), (4, (8827129 / 38521516)), (6, (9898129 / 38521516)), (14, (133875 / 19260758))]

def x7Wedge0D2K2G2C5 : X7Evidence := .floor [(0, (3314439 / 22719664)), (3, (267750 / 1419979)), (4, (1259329 / 5679916)), (6, (1045129 / 5679916)), (14, (26775 / 2839958))]

def x7Wedge0D2K2G2C6 : X7Evidence := .floor [(0, (3314439 / 22719664)), (3, (267750 / 1419979)), (4, (1259329 / 5679916)), (6, (1045129 / 5679916)), (14, (26775 / 2839958))]

def x7Wedge0D2K2G2C7 : X7Evidence := .floor [(0, (3314439 / 22719664)), (3, (267750 / 1419979)), (4, (1259329 / 5679916)), (6, (1045129 / 5679916)), (14, (26775 / 2839958))]

def x7Wedge0D2K2G2 : ℕ → X7Evidence
  | 0 => x7Wedge0D2K2G2C0
  | 1 => x7Wedge0D2K2G2C0
  | 2 => x7Wedge0D2K2G2C0
  | 3 => x7Wedge0D2K2G2C0
  | 4 => x7Wedge0D2K2G2C0
  | 5 => x7Wedge0D2K2G2C1
  | 6 => x7Wedge0D2K2G2C2
  | 7 => x7Wedge0D2K2G2C3
  | 8 => x7Wedge0D2K2G2C4
  | 9 => x7Wedge0D2K2G2C5
  | 10 => x7Wedge0D2K2G2C6
  | 11 => x7Wedge0D2K2G2C7
  | _ => .floor []

def x7Wedge0D2K2G1C0 : X7Evidence := .floor [(0, (50625 / 250118)), (4, (60923 / 250118)), (6, (63065 / 250118)), (10, (1071 / 500236))]

def x7Wedge0D2K2G1C1 : X7Evidence := .floor [(0, (11714949 / 59483824)), (3, (267750 / 40895129)), (4, (39288629 / 163580516)), (6, (41430629 / 163580516)), (11, (133875 / 40895129))]

def x7Wedge0D2K2G1C2 : X7Evidence := .floor [(0, (27614439 / 154086064)), (3, (267750 / 9630379)), (4, (8827129 / 38521516)), (6, (9898129 / 38521516)), (12, (133875 / 19260758))]

def x7Wedge0D2K2G1C3 : X7Evidence := .floor [(0, (3314439 / 22719664)), (3, (267750 / 1419979)), (4, (1259329 / 5679916)), (6, (1045129 / 5679916)), (12, (26775 / 2839958))]

def x7Wedge0D2K2G1C4 : X7Evidence := .floor [(0, (3314439 / 22719664)), (3, (267750 / 1419979)), (4, (1259329 / 5679916)), (6, (1045129 / 5679916)), (12, (26775 / 2839958))]

def x7Wedge0D2K2G1 : ℕ → X7Evidence
  | 0 => x7Wedge0D2K2G1C0
  | 1 => x7Wedge0D2K2G1C0
  | 2 => x7Wedge0D2K2G1C0
  | 3 => x7Wedge0D2K2G1C0
  | 4 => x7Wedge0D2K2G1C0
  | 5 => x7Wedge0D2K2G1C1
  | 6 => x7Wedge0D2K2G1C1
  | 7 => x7Wedge0D2K2G1C2
  | 8 => x7Wedge0D2K2G1C2
  | 9 => x7Wedge0D2K2G1C3
  | 10 => x7Wedge0D2K2G1C3
  | 11 => x7Wedge0D2K2G1C4
  | _ => .floor []

def x7Wedge0D3K1G3C0 : X7Evidence := .floor [(0, (430813 / 561)), (1, (430745 / 561)), (6, (1 / 3)), (10, (1 / 6))]

def x7Wedge0D3K1G3C1 : X7Evidence := .floor [(0, (245188 / 561)), (1, (245120 / 561)), (4, (1 / 9)), (6, (1 / 3)), (11, (1 / 9))]

def x7Wedge0D3K1G3C2 : X7Evidence := .floor [(0, (304751 / 1122)), (1, (304615 / 1122)), (4, (1 / 6)), (6, (1 / 3)), (12, (1 / 12))]

def x7Wedge0D3K1G3C3 : X7Evidence := .floor [(0, (96688 / 561)), (1, (96620 / 561)), (4, (1 / 5)), (6, (1 / 3)), (13, (1 / 15))]

def x7Wedge0D3K1G3C4 : X7Evidence := .floor [(0, (59563 / 561)), (1, (59495 / 561)), (4, (2 / 9)), (6, (1 / 3)), (14, (1 / 18))]

def x7Wedge0D3K1G3C5 : X7Evidence := .floor [(0, (231316 / 3927)), (1, (230840 / 3927)), (4, (5 / 21)), (6, (1 / 3)), (15, (1 / 21))]

def x7Wedge0D3K1G3C6 : X7Evidence := .floor [(1, (35099 / 440538)), (3, (27986800 / 34634061)), (4, (14043697 / 69268122)), (15, (1 / 21)), (16, (2448713 / 138536244))]

def x7Wedge0D3K1G3C7 : X7Evidence := .floor [(0, (1033 / 74800)), (3, (2 / 3)), (4, (13696457 / 55687500)), (15, (225418 / 13921875)), (16, (3062699 / 111375000))]

def x7Wedge0D3K1G3C8 : X7Evidence := .floor [(0, (1033 / 74800)), (3, (2 / 3)), (4, (13696457 / 55687500)), (15, (225418 / 13921875)), (16, (3062699 / 111375000))]

def x7Wedge0D3K1G3C9 : X7Evidence := .floor [(0, (1033 / 74800)), (3, (2 / 3)), (4, (13696457 / 55687500)), (15, (225418 / 13921875)), (16, (3062699 / 111375000))]

def x7Wedge0D3K1G3 : ℕ → X7Evidence
  | 0 => x7Wedge0D3K1G3C0
  | 1 => x7Wedge0D3K1G3C0
  | 2 => x7Wedge0D3K1G3C0
  | 3 => x7Wedge0D3K1G3C1
  | 4 => x7Wedge0D3K1G3C2
  | 5 => x7Wedge0D3K1G3C3
  | 6 => x7Wedge0D3K1G3C4
  | 7 => x7Wedge0D3K1G3C5
  | 8 => x7Wedge0D3K1G3C6
  | 9 => x7Wedge0D3K1G3C7
  | 10 => x7Wedge0D3K1G3C8
  | 11 => x7Wedge0D3K1G3C9
  | _ => .floor []

def x7Wedge0D3K1G1C0 : X7Evidence := .floor [(0, (245188 / 561)), (1, (245120 / 561)), (4, (1 / 9)), (6, (1 / 3)), (10, (1 / 9))]

def x7Wedge0D3K1G1C1 : X7Evidence := .floor [(0, (59563 / 561)), (1, (59495 / 561)), (4, (2 / 9)), (6, (1 / 3)), (11, (1 / 18))]

def x7Wedge0D3K1G1C2 : X7Evidence := .floor [(0, (90919 / 1038543)), (3, (476000 / 9346887)), (4, (20857403 / 84121983)), (6, (1 / 3)), (12, (3591629 / 84121983))]

def x7Wedge0D3K1G1C3 : X7Evidence := .floor [(0, (6273411 / 32151548)), (3, (2737000 / 24113661)), (4, (65157725 / 217022949)), (6, (1482086 / 8037887)), (12, (3591629 / 217022949))]

def x7Wedge0D3K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge0D3K1G1C0
  | 1 => x7Wedge0D3K1G1C0
  | 2 => x7Wedge0D3K1G1C0
  | 3 => x7Wedge0D3K1G1C0
  | 4 => x7Wedge0D3K1G1C1
  | 5 => x7Wedge0D3K1G1C1
  | 6 => x7Wedge0D3K1G1C1
  | 7 => x7Wedge0D3K1G1C2
  | 8 => x7Wedge0D3K1G1C2
  | 9 => x7Wedge0D3K1G1C2
  | 10 => x7Wedge0D3K1G1C3
  | 11 => x7Wedge0D3K1G1C3
  | _ => .floor []

def x7Wedge0D4K1G4C0 : X7Evidence := .floor [(0, (398991 / 1969616)), (3, (29750 / 9971181)), (4, (9852181 / 39884724)), (6, (1 / 4)), (10, (14875 / 9971181))]

def x7Wedge0D4K1G4C1 : X7Evidence := .floor [(0, (6272757 / 31179632)), (3, (1750 / 343893)), (4, (1017679 / 4126716)), (6, (1 / 4)), (11, (1750 / 1031679))]

def x7Wedge0D4K1G4C2 : X7Evidence := .floor [(0, (1340919 / 6726544)), (3, (29750 / 3783681)), (4, (3724181 / 15134724)), (6, (1 / 4)), (12, (14875 / 7567362))]

def x7Wedge0D4K1G4C3 : X7Evidence := .floor [(0, (296973 / 1508848)), (3, (29750 / 2546181)), (4, (2498581 / 10184724)), (6, (1 / 4)), (13, (5950 / 2546181))]

def x7Wedge0D4K1G4C4 : X7Evidence := .floor [(0, (253251 / 1311376)), (3, (4250 / 245883)), (4, (720649 / 2950596)), (6, (1 / 4)), (14, (2125 / 737649))]

def x7Wedge0D4K1G4C5 : X7Evidence := .floor [(0, (2636433 / 14085808)), (3, (208250 / 7923267)), (4, (7685267 / 31693068)), (6, (1 / 4)), (15, (29750 / 7923267))]

def x7Wedge0D4K1G4C6 : X7Evidence := .floor [(1, (155917 / 3524304)), (3, (26130550 / 34634061)), (4, (98334443 / 554144976)), (15, (1 / 28)), (16, (620017 / 1108289952))]

def x7Wedge0D4K1G4C7 : X7Evidence := .floor [(1, (24703 / 598400)), (3, (3 / 4)), (4, (63731431 / 356400000)), (15, (3093569 / 89100000)), (16, (620017 / 712800000))]

def x7Wedge0D4K1G4C8 : X7Evidence := .floor [(1, (24703 / 598400)), (3, (3 / 4)), (4, (63731431 / 356400000)), (15, (3093569 / 89100000)), (16, (620017 / 712800000))]

def x7Wedge0D4K1G4C9 : X7Evidence := .floor [(1, (24703 / 598400)), (3, (3 / 4)), (4, (63731431 / 356400000)), (15, (3093569 / 89100000)), (16, (620017 / 712800000))]

def x7Wedge0D4K1G4 : ℕ → X7Evidence
  | 0 => x7Wedge0D4K1G4C0
  | 1 => x7Wedge0D4K1G4C0
  | 2 => x7Wedge0D4K1G4C0
  | 3 => x7Wedge0D4K1G4C1
  | 4 => x7Wedge0D4K1G4C2
  | 5 => x7Wedge0D4K1G4C3
  | 6 => x7Wedge0D4K1G4C4
  | 7 => x7Wedge0D4K1G4C5
  | 8 => x7Wedge0D4K1G4C6
  | 9 => x7Wedge0D4K1G4C7
  | 10 => x7Wedge0D4K1G4C8
  | 11 => x7Wedge0D4K1G4C9
  | _ => .floor []

def x7Wedge0D4K1G1C0 : X7Evidence := .floor [(0, (1340919 / 6726544)), (3, (29750 / 3783681)), (4, (3724181 / 15134724)), (6, (1 / 4)), (10, (14875 / 7567362))]

def x7Wedge0D4K1G1C1 : X7Evidence := .floor [(0, (6543 / 37168)), (3, (29750 / 689931)), (4, (660181 / 2759724)), (6, (1 / 4)), (11, (14875 / 2759724))]

def x7Wedge0D4K1G1C2 : X7Evidence := .floor [(0, (11968317 / 79106192)), (3, (803250 / 4944137)), (4, (4676387 / 19776548)), (6, (3873137 / 19776548)), (11, (133875 / 19776548))]

def x7Wedge0D4K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge0D4K1G1C0
  | 1 => x7Wedge0D4K1G1C0
  | 2 => x7Wedge0D4K1G1C0
  | 3 => x7Wedge0D4K1G1C0
  | 4 => x7Wedge0D4K1G1C0
  | 5 => x7Wedge0D4K1G1C1
  | 6 => x7Wedge0D4K1G1C1
  | 7 => x7Wedge0D4K1G1C1
  | 8 => x7Wedge0D4K1G1C1
  | 9 => x7Wedge0D4K1G1C2
  | 10 => x7Wedge0D4K1G1C2
  | 11 => x7Wedge0D4K1G1C2
  | _ => .floor []

def x7Wedge0D4K1G2C0 : X7Evidence := .floor [(0, (398991 / 1969616)), (3, (29750 / 9971181)), (4, (9852181 / 39884724)), (6, (1 / 4)), (10, (14875 / 9971181))]

def x7Wedge0D4K1G2C1 : X7Evidence := .floor [(0, (1340919 / 6726544)), (3, (29750 / 3783681)), (4, (3724181 / 15134724)), (6, (1 / 4)), (11, (14875 / 7567362))]

def x7Wedge0D4K1G2C2 : X7Evidence := .floor [(0, (253251 / 1311376)), (3, (4250 / 245883)), (4, (720649 / 2950596)), (6, (1 / 4)), (12, (2125 / 737649))]

def x7Wedge0D4K1G2C3 : X7Evidence := .floor [(0, (6543 / 37168)), (3, (29750 / 689931)), (4, (660181 / 2759724)), (6, (1 / 4)), (13, (14875 / 2759724))]

def x7Wedge0D4K1G2C4 : X7Evidence := .floor [(0, (11968317 / 79106192)), (3, (803250 / 4944137)), (4, (4676387 / 19776548)), (6, (3873137 / 19776548)), (13, (133875 / 19776548))]

def x7Wedge0D4K1G2C5 : X7Evidence := .floor [(0, (11968317 / 79106192)), (3, (803250 / 4944137)), (4, (4676387 / 19776548)), (6, (3873137 / 19776548)), (13, (133875 / 19776548))]

def x7Wedge0D4K1G2 : ℕ → X7Evidence
  | 0 => x7Wedge0D4K1G2C0
  | 1 => x7Wedge0D4K1G2C0
  | 2 => x7Wedge0D4K1G2C0
  | 3 => x7Wedge0D4K1G2C1
  | 4 => x7Wedge0D4K1G2C1
  | 5 => x7Wedge0D4K1G2C2
  | 6 => x7Wedge0D4K1G2C2
  | 7 => x7Wedge0D4K1G2C3
  | 8 => x7Wedge0D4K1G2C3
  | 9 => x7Wedge0D4K1G2C4
  | 10 => x7Wedge0D4K1G2C4
  | 11 => x7Wedge0D4K1G2C5
  | _ => .floor []

def x7Wedge0D5K1G5C0 : X7Evidence := .floor [(0, (1178003 / 149600)), (1, (1449629 / 187000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge0D5K1G5C1 : X7Evidence := .floor [(0, (1178003 / 149600)), (1, (1449629 / 187000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge0D5K1G5C2 : X7Evidence := .floor [(0, (1178003 / 149600)), (1, (1449629 / 187000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge0D5K1G5C3 : X7Evidence := .floor [(0, (1178003 / 149600)), (1, (1449629 / 187000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge0D5K1G5C4 : X7Evidence := .floor [(0, (1178003 / 149600)), (1, (1449629 / 187000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge0D5K1G5C5 : X7Evidence := .floor [(0, (1178003 / 149600)), (1, (1449629 / 187000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge0D5K1G5C6 : X7Evidence := .floor [(0, (1178003 / 149600)), (1, (1449629 / 187000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge0D5K1G5C7 : X7Evidence := .floor [(0, (1178003 / 149600)), (1, (1449629 / 187000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge0D5K1G5C8 : X7Evidence := .floor [(0, (1178003 / 149600)), (1, (1449629 / 187000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge0D5K1G5C9 : X7Evidence := .floor [(0, (1178003 / 149600)), (1, (1449629 / 187000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge0D5K1G5 : ℕ → X7Evidence
  | 0 => x7Wedge0D5K1G5C0
  | 1 => x7Wedge0D5K1G5C0
  | 2 => x7Wedge0D5K1G5C0
  | 3 => x7Wedge0D5K1G5C1
  | 4 => x7Wedge0D5K1G5C2
  | 5 => x7Wedge0D5K1G5C3
  | 6 => x7Wedge0D5K1G5C4
  | 7 => x7Wedge0D5K1G5C5
  | 8 => x7Wedge0D5K1G5C6
  | 9 => x7Wedge0D5K1G5C7
  | 10 => x7Wedge0D5K1G5C8
  | 11 => x7Wedge0D5K1G5C9
  | _ => .floor []

def x7Wedge0D5K1G1C0 : X7Evidence := .floor [(0, (1178003 / 149600)), (1, (1449629 / 187000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge0D5K1G1C1 : X7Evidence := .floor [(0, (1178003 / 149600)), (1, (1449629 / 187000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge0D5K1G1C2 : X7Evidence := .floor [(0, (1178003 / 149600)), (1, (1449629 / 187000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge0D5K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge0D5K1G1C0
  | 1 => x7Wedge0D5K1G1C0
  | 2 => x7Wedge0D5K1G1C0
  | 3 => x7Wedge0D5K1G1C0
  | 4 => x7Wedge0D5K1G1C0
  | 5 => x7Wedge0D5K1G1C0
  | 6 => x7Wedge0D5K1G1C1
  | 7 => x7Wedge0D5K1G1C1
  | 8 => x7Wedge0D5K1G1C1
  | 9 => x7Wedge0D5K1G1C1
  | 10 => x7Wedge0D5K1G1C1
  | 11 => x7Wedge0D5K1G1C2
  | _ => .floor []

def x7Wedge0Cases : X7Type → ℕ → X7Evidence
  | ⟨1, 1, 0⟩ => x7Wedge0D1K1G1
  | ⟨1, 2, 0⟩ => x7Wedge0D1K2G1
  | ⟨1, 3, 0⟩ => x7Wedge0D1K3G1
  | ⟨1, 4, 0⟩ => x7Wedge0D1K4G1
  | ⟨1, 5, 0⟩ => x7Wedge0D1K5G1
  | ⟨2, 1, 0⟩ => x7Wedge0D2K1G2
  | ⟨2, 1, 1⟩ => x7Wedge0D2K1G1
  | ⟨2, 2, 0⟩ => x7Wedge0D2K2G2
  | ⟨2, 2, 1⟩ => x7Wedge0D2K2G1
  | ⟨3, 1, 0⟩ => x7Wedge0D3K1G3
  | ⟨3, 1, 1⟩ => x7Wedge0D3K1G1
  | ⟨3, 1, 2⟩ => x7Wedge0D3K1G1
  | ⟨4, 1, 0⟩ => x7Wedge0D4K1G4
  | ⟨4, 1, 1⟩ => x7Wedge0D4K1G1
  | ⟨4, 1, 2⟩ => x7Wedge0D4K1G2
  | ⟨4, 1, 3⟩ => x7Wedge0D4K1G1
  | ⟨5, 1, 0⟩ => x7Wedge0D5K1G5
  | ⟨5, 1, 1⟩ => x7Wedge0D5K1G1
  | ⟨5, 1, 2⟩ => x7Wedge0D5K1G1
  | ⟨5, 1, 3⟩ => x7Wedge0D5K1G1
  | ⟨5, 1, 4⟩ => x7Wedge0D5K1G1
  | _ => fun _ => .floor []

theorem x7Wedge0Cases_ok : ∀ ty ∈ x7Types, ∀ q ≤ 11,
    (x7Wedge0Cases ty q).ok x7Wedge0Cell ty q = true := by
  intro ty hty q hq
  simp only [x7Types, List.mem_cons, List.not_mem_nil, or_false] at hty
  rcases hty with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> interval_cases q <;> decide +kernel

def x7Wedge0Strip : X7Strip x7Types := ⟨x7Wedge0Cell, x7Wedge0Cases, x7Wedge0Cases_ok⟩

end Erdos361.Certificates.Row24Signed
