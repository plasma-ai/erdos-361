module

public import Erdos361.Certificates.Row24Signed.X7Checker
import Mathlib.Tactic.IntervalCases

/-! # Donor cuts for the lower packing wedge -/

@[expose] public section

namespace Erdos361.Certificates.Row24Signed

def x7Wedge4Cell : Cell := ⟨(44473 / 101250), (1483 / 3375), (18 / 77), (-24 / 77), (-3277847 / 17000000), (8991 / 13600), 0⟩

def x7Wedge4D1K1G1C0 : X7Evidence := .floor [(0, (404325 / 187)), (1, (2831805 / 1309)), (2, 2), (6, 1), (10, (1 / 2))]

def x7Wedge4D1K1G1C1 : X7Evidence := .floor [(0, (350415 / 187)), (1, (2454231 / 1309)), (2, (3 / 2)), (6, 1), (11, (1 / 2))]

def x7Wedge4D1K1G1C2 : X7Evidence := .floor [(0, (26955 / 17)), (1, (188787 / 119)), (2, 1), (6, 1), (12, (1 / 2))]

def x7Wedge4D1K1G1C3 : X7Evidence := .floor [(0, (242595 / 187)), (1, (1699083 / 1309)), (2, (1 / 2)), (6, 1), (13, (1 / 2))]

def x7Wedge4D1K1G1C4 : X7Evidence := .floor [(0, (188685 / 187)), (1, (188787 / 187)), (6, 1), (14, (1 / 2))]

def x7Wedge4D1K1G1C5 : X7Evidence := .floor [(0, (763920 / 1309)), (1, (764634 / 1309)), (4, (1 / 7)), (6, 1), (15, (3 / 7))]

def x7Wedge4D1K1G1C6 : X7Evidence := .floor [(1, (399935 / 1083733)), (3, (70760000 / 56800359)), (4, (22881685 / 56800359)), (15, (1 / 7)), (16, (8845000 / 56800359))]

def x7Wedge4D1K1G1C7 : X7Evidence := .floor [(1, (30900665 / 90424972)), (3, (4805000 / 3989337)), (4, (69272099 / 143616132)), (16, (1 / 8)), (17, (4805000 / 35904033))]

def x7Wedge4D1K1G1C8 : X7Evidence := .floor [(1, (5045 / 25531)), (3, (680000 / 689337)), (4, (400151 / 689337)), (17, (1 / 9)), (18, (68000 / 689337))]

def x7Wedge4D1K1G1C9 : X7Evidence := .floor [(0, (5 / 11)), (4, (87152 / 111375)), (17, (1948 / 22275)), (18, (527 / 24750))]

def x7Wedge4D1K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge4D1K1G1C0
  | 1 => x7Wedge4D1K1G1C0
  | 2 => x7Wedge4D1K1G1C0
  | 3 => x7Wedge4D1K1G1C1
  | 4 => x7Wedge4D1K1G1C2
  | 5 => x7Wedge4D1K1G1C3
  | 6 => x7Wedge4D1K1G1C4
  | 7 => x7Wedge4D1K1G1C5
  | 8 => x7Wedge4D1K1G1C6
  | 9 => x7Wedge4D1K1G1C7
  | 10 => x7Wedge4D1K1G1C8
  | 11 => x7Wedge4D1K1G1C9
  | _ => .floor []

def x7Wedge4D1K2G1C0 : X7Evidence := .floor [(1, (10125 / 26488)), (2, 1), (4, (1607 / 3784)), (6, (1987 / 3784)), (10, (95 / 3784))]

def x7Wedge4D1K2G1C1 : X7Evidence := .floor [(0, (70415 / 187)), (1, (1480568 / 3927)), (2, (5 / 6)), (6, (2 / 3)), (11, (1 / 6))]

def x7Wedge4D1K2G1C2 : X7Evidence := .floor [(0, (3085 / 11)), (1, (64882 / 231)), (2, (2 / 3)), (6, (2 / 3)), (12, (1 / 6))]

def x7Wedge4D1K2G1C3 : X7Evidence := .floor [(0, (34475 / 187)), (1, (725420 / 3927)), (2, (1 / 2)), (6, (2 / 3)), (13, (1 / 6))]

def x7Wedge4D1K2G1C4 : X7Evidence := .floor [(0, (16505 / 187)), (1, (347846 / 3927)), (2, (1 / 3)), (6, (2 / 3)), (14, (1 / 6))]

def x7Wedge4D1K2G1C5 : X7Evidence := .floor [(1, (2058790 / 23474297)), (3, (2780000 / 3389337)), (4, (7134254 / 62137845)), (14, (29285359 / 372827070)), (15, (1327427 / 26630505))]

def x7Wedge4D1K2G1C6 : X7Evidence := .floor [(0, (1771085 / 10547174)), (3, (10894000 / 25127091)), (4, (2518303 / 8375697)), (14, (1585637 / 50254182)), (15, (876727 / 25127091))]

def x7Wedge4D1K2G1C7 : X7Evidence := .floor [(0, (1771085 / 10547174)), (3, (10894000 / 25127091)), (4, (2518303 / 8375697)), (14, (1585637 / 50254182)), (15, (876727 / 25127091))]

def x7Wedge4D1K2G1 : ℕ → X7Evidence
  | 0 => x7Wedge4D1K2G1C0
  | 1 => x7Wedge4D1K2G1C0
  | 2 => x7Wedge4D1K2G1C0
  | 3 => x7Wedge4D1K2G1C0
  | 4 => x7Wedge4D1K2G1C0
  | 5 => x7Wedge4D1K2G1C1
  | 6 => x7Wedge4D1K2G1C2
  | 7 => x7Wedge4D1K2G1C3
  | 8 => x7Wedge4D1K2G1C4
  | 9 => x7Wedge4D1K2G1C5
  | 10 => x7Wedge4D1K2G1C6
  | 11 => x7Wedge4D1K2G1C7
  | _ => .floor []

def x7Wedge4D1K3G1C0 : X7Evidence := .floor [(1, (2250 / 81809)), (2, (4295 / 11687)), (4, (3097 / 11687)), (6, (4295 / 11687)), (10, (599 / 35061))]

def x7Wedge4D1K3G1C1 : X7Evidence := .floor [(1, (2250 / 56651)), (2, (8692 / 24279)), (4, (1899 / 8093)), (6, (3097 / 8093)), (11, (599 / 24279))]

def x7Wedge4D1K3G1C2 : X7Evidence := .floor [(1, (2250 / 31493)), (2, (1 / 3)), (4, (701 / 4499)), (6, (1899 / 4499)), (12, (599 / 13497))]

def x7Wedge4D1K3G1C3 : X7Evidence := .floor [(0, (195 / 2278408)), (3, (2798500 / 4070979)), (4, (251 / 4070979)), (12, (508841 / 8141958)), (13, (28255 / 1356993))]

def x7Wedge4D1K3G1C4 : X7Evidence := .floor [(0, (2147245 / 25084928)), (3, (6253375 / 11205216)), (4, (650767 / 5602608)), (12, (1047239 / 22410432)), (13, (28255 / 3735072))]

def x7Wedge4D1K3G1C5 : X7Evidence := .floor [(0, (2147245 / 25084928)), (3, (6253375 / 11205216)), (4, (650767 / 5602608)), (12, (1047239 / 22410432)), (13, (28255 / 3735072))]

def x7Wedge4D1K3G1 : ℕ → X7Evidence
  | 0 => x7Wedge4D1K3G1C0
  | 1 => x7Wedge4D1K3G1C0
  | 2 => x7Wedge4D1K3G1C0
  | 3 => x7Wedge4D1K3G1C0
  | 4 => x7Wedge4D1K3G1C0
  | 5 => x7Wedge4D1K3G1C0
  | 6 => x7Wedge4D1K3G1C0
  | 7 => x7Wedge4D1K3G1C1
  | 8 => x7Wedge4D1K3G1C2
  | 9 => x7Wedge4D1K3G1C3
  | 10 => x7Wedge4D1K3G1C4
  | 11 => x7Wedge4D1K3G1C5
  | _ => .floor []

def x7Wedge4D1K4G1C0 : X7Evidence := .floor [(0, (50625 / 362386)), (2, (11067 / 181193)), (4, (62929 / 362386)), (6, (107197 / 362386)), (10, (11067 / 724772))]

def x7Wedge4D1K4G1C1 : X7Evidence := .floor [(0, (1843317 / 22614944)), (3, (355725 / 706717)), (4, (56921 / 1413434)), (6, (56921 / 1413434)), (10, (118575 / 2826868))]

def x7Wedge4D1K4G1C2 : X7Evidence := .floor [(0, (1843317 / 22614944)), (3, (355725 / 706717)), (4, (56921 / 1413434)), (6, (56921 / 1413434)), (10, (118575 / 2826868))]

def x7Wedge4D1K4G1C3 : X7Evidence := .floor [(0, (1843317 / 22614944)), (3, (355725 / 706717)), (4, (56921 / 1413434)), (6, (56921 / 1413434)), (10, (118575 / 2826868))]

def x7Wedge4D1K4G1 : ℕ → X7Evidence
  | 0 => x7Wedge4D1K4G1C0
  | 1 => x7Wedge4D1K4G1C0
  | 2 => x7Wedge4D1K4G1C0
  | 3 => x7Wedge4D1K4G1C0
  | 4 => x7Wedge4D1K4G1C0
  | 5 => x7Wedge4D1K4G1C0
  | 6 => x7Wedge4D1K4G1C0
  | 7 => x7Wedge4D1K4G1C0
  | 8 => x7Wedge4D1K4G1C0
  | 9 => x7Wedge4D1K4G1C1
  | 10 => x7Wedge4D1K4G1C2
  | 11 => x7Wedge4D1K4G1C3
  | _ => .floor []

def x7Wedge4D1K5G1C0 : X7Evidence := .floor [(0, (6256011 / 748000)), (1, (192641 / 23375)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge4D1K5G1C1 : X7Evidence := .floor [(0, (6256011 / 748000)), (1, (192641 / 23375)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge4D1K5G1 : ℕ → X7Evidence
  | 0 => x7Wedge4D1K5G1C0
  | 1 => x7Wedge4D1K5G1C0
  | 2 => x7Wedge4D1K5G1C0
  | 3 => x7Wedge4D1K5G1C0
  | 4 => x7Wedge4D1K5G1C0
  | 5 => x7Wedge4D1K5G1C0
  | 6 => x7Wedge4D1K5G1C0
  | 7 => x7Wedge4D1K5G1C0
  | 8 => x7Wedge4D1K5G1C0
  | 9 => x7Wedge4D1K5G1C0
  | 10 => x7Wedge4D1K5G1C0
  | 11 => x7Wedge4D1K5G1C1
  | _ => .floor []

def x7Wedge4D2K1G2C0 : X7Evidence := .floor [(0, (417705 / 374)), (1, (1462231 / 1309)), (2, (1 / 2)), (6, (1 / 2)), (10, (1 / 4))]

def x7Wedge4D2K1G2C1 : X7Evidence := .floor [(0, (363795 / 374)), (1, (1273444 / 1309)), (2, (1 / 4)), (6, (1 / 2)), (11, (1 / 4))]

def x7Wedge4D2K1G2C2 : X7Evidence := .floor [(0, (309885 / 374)), (1, (154951 / 187)), (6, (1 / 2)), (12, (1 / 4))]

def x7Wedge4D2K1G2C3 : X7Evidence := .floor [(0, (99255 / 187)), (1, (198527 / 374)), (4, (1 / 10)), (6, (1 / 2)), (13, (1 / 5))]

def x7Wedge4D2K1G2C4 : X7Evidence := .floor [(0, (62130 / 187)), (1, (124277 / 374)), (4, (1 / 6)), (6, (1 / 2)), (14, (1 / 6))]

def x7Wedge4D2K1G2C5 : X7Evidence := .floor [(0, (249285 / 1309)), (1, (498689 / 2618)), (4, (3 / 14)), (6, (1 / 2)), (15, (1 / 7))]

def x7Wedge4D2K1G2C6 : X7Evidence := .floor [(1, (1326355 / 8669864)), (3, (52197500 / 56800359)), (4, (114692099 / 454402872)), (15, (1 / 14)), (16, (47594641 / 908805744))]

def x7Wedge4D2K1G2C7 : X7Evidence := .floor [(0, (11795 / 182344448)), (3, (2073875 / 3016728)), (4, (9050435 / 27150552)), (16, (1 / 16)), (17, (565511 / 27150552))]

def x7Wedge4D2K1G2C8 : X7Evidence := .floor [(0, (37099 / 299200)), (3, (1 / 2)), (4, (5291392 / 13921875)), (16, (245341 / 6187500)), (17, (565511 / 27843750))]

def x7Wedge4D2K1G2C9 : X7Evidence := .floor [(0, (37099 / 299200)), (3, (1 / 2)), (4, (5291392 / 13921875)), (16, (245341 / 6187500)), (17, (565511 / 27843750))]

def x7Wedge4D2K1G2 : ℕ → X7Evidence
  | 0 => x7Wedge4D2K1G2C0
  | 1 => x7Wedge4D2K1G2C0
  | 2 => x7Wedge4D2K1G2C0
  | 3 => x7Wedge4D2K1G2C1
  | 4 => x7Wedge4D2K1G2C2
  | 5 => x7Wedge4D2K1G2C3
  | 6 => x7Wedge4D2K1G2C4
  | 7 => x7Wedge4D2K1G2C5
  | 8 => x7Wedge4D2K1G2C6
  | 9 => x7Wedge4D2K1G2C7
  | 10 => x7Wedge4D2K1G2C8
  | 11 => x7Wedge4D2K1G2C9
  | _ => .floor []

def x7Wedge4D2K1G1C0 : X7Evidence := .floor [(0, (417705 / 374)), (1, (1462231 / 1309)), (2, (1 / 2)), (6, (1 / 2)), (10, (1 / 4))]

def x7Wedge4D2K1G1C1 : X7Evidence := .floor [(0, (309885 / 374)), (1, (154951 / 187)), (6, (1 / 2)), (11, (1 / 4))]

def x7Wedge4D2K1G1C2 : X7Evidence := .floor [(0, (62130 / 187)), (1, (124277 / 374)), (4, (1 / 6)), (6, (1 / 2)), (12, (1 / 6))]

def x7Wedge4D2K1G1C3 : X7Evidence := .floor [(0, (62895 / 748)), (1, (62929 / 748)), (4, (1 / 4)), (6, (1 / 2)), (13, (1 / 8))]

def x7Wedge4D2K1G1C4 : X7Evidence := .floor [(1, (2059745 / 3472216)), (3, (1092500 / 689337)), (4, (4357403 / 27573480)), (13, (1 / 16)), (14, (1495663 / 13786740))]

def x7Wedge4D2K1G1C5 : X7Evidence := .floor [(0, (37099 / 299200)), (3, (1 / 2)), (4, (5291392 / 13921875)), (13, (138679 / 2784375)), (14, (565511 / 55687500))]

def x7Wedge4D2K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge4D2K1G1C0
  | 1 => x7Wedge4D2K1G1C0
  | 2 => x7Wedge4D2K1G1C0
  | 3 => x7Wedge4D2K1G1C1
  | 4 => x7Wedge4D2K1G1C1
  | 5 => x7Wedge4D2K1G1C2
  | 6 => x7Wedge4D2K1G1C2
  | 7 => x7Wedge4D2K1G1C3
  | 8 => x7Wedge4D2K1G1C3
  | 9 => x7Wedge4D2K1G1C4
  | 10 => x7Wedge4D2K1G1C4
  | 11 => x7Wedge4D2K1G1C5
  | _ => .floor []

def x7Wedge4D2K2G2C0 : X7Evidence := .floor [(0, (253125 / 1249094)), (4, (305159 / 1249094)), (6, (314645 / 1249094)), (10, (4743 / 2498188))]

def x7Wedge4D2K2G2C1 : X7Evidence := .floor [(0, (331364439 / 1650818048)), (3, (6975 / 3034592)), (4, (737723 / 3034592)), (6, (765623 / 3034592)), (11, (6975 / 3034592))]

def x7Wedge4D2K2G2C2 : X7Evidence := .floor [(0, (11714949 / 59231168)), (3, (118575 / 20360714)), (4, (2456158 / 10180357)), (6, (2574733 / 10180357)), (12, (118575 / 40721428))]

def x7Wedge4D2K2G2C3 : X7Evidence := .floor [(0, (184093317 / 955353344)), (3, (355725 / 29854792)), (4, (7107973 / 29854792)), (6, (7582273 / 29854792)), (13, (118575 / 29854792))]

def x7Wedge4D2K2G2C4 : X7Evidence := .floor [(0, (27614439 / 151905248)), (3, (118575 / 4747039)), (4, (2195657 / 9494078)), (6, (2432807 / 9494078)), (14, (118575 / 18988156))]

def x7Wedge4D2K2G2C5 : X7Evidence := .floor [(0, (3314439 / 21975008)), (3, (118575 / 686719)), (4, (307787 / 1373438)), (6, (260357 / 1373438)), (14, (23715 / 2746876))]

def x7Wedge4D2K2G2C6 : X7Evidence := .floor [(0, (3314439 / 21975008)), (3, (118575 / 686719)), (4, (307787 / 1373438)), (6, (260357 / 1373438)), (14, (23715 / 2746876))]

def x7Wedge4D2K2G2C7 : X7Evidence := .floor [(0, (3314439 / 21975008)), (3, (118575 / 686719)), (4, (307787 / 1373438)), (6, (260357 / 1373438)), (14, (23715 / 2746876))]

def x7Wedge4D2K2G2 : ℕ → X7Evidence
  | 0 => x7Wedge4D2K2G2C0
  | 1 => x7Wedge4D2K2G2C0
  | 2 => x7Wedge4D2K2G2C0
  | 3 => x7Wedge4D2K2G2C0
  | 4 => x7Wedge4D2K2G2C0
  | 5 => x7Wedge4D2K2G2C1
  | 6 => x7Wedge4D2K2G2C2
  | 7 => x7Wedge4D2K2G2C3
  | 8 => x7Wedge4D2K2G2C4
  | 9 => x7Wedge4D2K2G2C5
  | 10 => x7Wedge4D2K2G2C6
  | 11 => x7Wedge4D2K2G2C7
  | _ => .floor []

def x7Wedge4D2K2G1C0 : X7Evidence := .floor [(0, (253125 / 1249094)), (4, (305159 / 1249094)), (6, (314645 / 1249094)), (10, (4743 / 2498188))]

def x7Wedge4D2K2G1C1 : X7Evidence := .floor [(0, (11714949 / 59231168)), (3, (118575 / 20360714)), (4, (2456158 / 10180357)), (6, (2574733 / 10180357)), (11, (118575 / 40721428))]

def x7Wedge4D2K2G1C2 : X7Evidence := .floor [(0, (27614439 / 151905248)), (3, (118575 / 4747039)), (4, (2195657 / 9494078)), (6, (2432807 / 9494078)), (12, (118575 / 18988156))]

def x7Wedge4D2K2G1C3 : X7Evidence := .floor [(0, (3314439 / 21975008)), (3, (118575 / 686719)), (4, (307787 / 1373438)), (6, (260357 / 1373438)), (12, (23715 / 2746876))]

def x7Wedge4D2K2G1C4 : X7Evidence := .floor [(0, (3314439 / 21975008)), (3, (118575 / 686719)), (4, (307787 / 1373438)), (6, (260357 / 1373438)), (12, (23715 / 2746876))]

def x7Wedge4D2K2G1 : ℕ → X7Evidence
  | 0 => x7Wedge4D2K2G1C0
  | 1 => x7Wedge4D2K2G1C0
  | 2 => x7Wedge4D2K2G1C0
  | 3 => x7Wedge4D2K2G1C0
  | 4 => x7Wedge4D2K2G1C0
  | 5 => x7Wedge4D2K2G1C1
  | 6 => x7Wedge4D2K2G1C1
  | 7 => x7Wedge4D2K2G1C2
  | 8 => x7Wedge4D2K2G1C2
  | 9 => x7Wedge4D2K2G1C3
  | 10 => x7Wedge4D2K2G1C3
  | 11 => x7Wedge4D2K2G1C4
  | _ => .floor []

def x7Wedge4D3K1G3C0 : X7Evidence := .floor [(0, (143695 / 187)), (1, (431017 / 561)), (6, (1 / 3)), (10, (1 / 6))]

def x7Wedge4D3K1G3C1 : X7Evidence := .floor [(0, (81820 / 187)), (1, (245392 / 561)), (4, (1 / 9)), (6, (1 / 3)), (11, (1 / 9))]

def x7Wedge4D3K1G3C2 : X7Evidence := .floor [(0, (101765 / 374)), (1, (305159 / 1122)), (4, (1 / 6)), (6, (1 / 3)), (12, (1 / 12))]

def x7Wedge4D3K1G3C3 : X7Evidence := .floor [(0, (32320 / 187)), (1, (96892 / 561)), (4, (1 / 5)), (6, (1 / 3)), (13, (1 / 15))]

def x7Wedge4D3K1G3C4 : X7Evidence := .floor [(0, (19945 / 187)), (1, (59767 / 561)), (4, (2 / 9)), (6, (1 / 3)), (14, (1 / 18))]

def x7Wedge4D3K1G3C5 : X7Evidence := .floor [(0, (77740 / 1309)), (1, (232744 / 3927)), (4, (5 / 21)), (6, (1 / 3)), (15, (1 / 21))]

def x7Wedge4D3K1G3C6 : X7Evidence := .floor [(1, (175495 / 2167466)), (3, (46010000 / 56800359)), (4, (22976243 / 113600718)), (15, (1 / 21)), (16, (4071547 / 227201436))]

def x7Wedge4D3K1G3C7 : X7Evidence := .floor [(0, (1033 / 74800)), (3, (2 / 3)), (4, (3423856 / 13921875)), (15, (226451 / 13921875)), (16, (763867 / 27843750))]

def x7Wedge4D3K1G3C8 : X7Evidence := .floor [(0, (1033 / 74800)), (3, (2 / 3)), (4, (3423856 / 13921875)), (15, (226451 / 13921875)), (16, (763867 / 27843750))]

def x7Wedge4D3K1G3C9 : X7Evidence := .floor [(0, (1033 / 74800)), (3, (2 / 3)), (4, (3423856 / 13921875)), (15, (226451 / 13921875)), (16, (763867 / 27843750))]

def x7Wedge4D3K1G3 : ℕ → X7Evidence
  | 0 => x7Wedge4D3K1G3C0
  | 1 => x7Wedge4D3K1G3C0
  | 2 => x7Wedge4D3K1G3C0
  | 3 => x7Wedge4D3K1G3C1
  | 4 => x7Wedge4D3K1G3C2
  | 5 => x7Wedge4D3K1G3C3
  | 6 => x7Wedge4D3K1G3C4
  | 7 => x7Wedge4D3K1G3C5
  | 8 => x7Wedge4D3K1G3C6
  | 9 => x7Wedge4D3K1G3C7
  | 10 => x7Wedge4D3K1G3C8
  | 11 => x7Wedge4D3K1G3C9
  | _ => .floor []

def x7Wedge4D3K1G1C0 : X7Evidence := .floor [(0, (81820 / 187)), (1, (245392 / 561)), (4, (1 / 9)), (6, (1 / 3)), (10, (1 / 9))]

def x7Wedge4D3K1G1C1 : X7Evidence := .floor [(0, (19945 / 187)), (1, (59767 / 561)), (4, (2 / 9)), (6, (1 / 3)), (11, (1 / 18))]

def x7Wedge4D3K1G1C2 : X7Evidence := .floor [(0, (90919 / 1005576)), (3, (52700 / 1131273)), (4, (2534237 / 10181457)), (6, (1 / 3)), (12, (429791 / 10181457))]

def x7Wedge4D3K1G1C3 : X7Evidence := .floor [(0, (6273411 / 31563136)), (3, (303025 / 2959044)), (4, (4008775 / 13315698)), (6, (185519 / 986348)), (12, (429791 / 26631396))]

def x7Wedge4D3K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge4D3K1G1C0
  | 1 => x7Wedge4D3K1G1C0
  | 2 => x7Wedge4D3K1G1C0
  | 3 => x7Wedge4D3K1G1C0
  | 4 => x7Wedge4D3K1G1C1
  | 5 => x7Wedge4D3K1G1C1
  | 6 => x7Wedge4D3K1G1C1
  | 7 => x7Wedge4D3K1G1C2
  | 8 => x7Wedge4D3K1G1C2
  | 9 => x7Wedge4D3K1G1C2
  | 10 => x7Wedge4D3K1G1C3
  | 11 => x7Wedge4D3K1G1C3
  | _ => .floor []

def x7Wedge4D4K1G4C0 : X7Evidence := .floor [(0, (1196973 / 5902336)), (3, (13175 / 4980096)), (4, (1231849 / 4980096)), (6, (1 / 4)), (10, (13175 / 9960192))]

def x7Wedge4D4K1G4C1 : X7Evidence := .floor [(0, (202347 / 1003904)), (3, (425 / 94116)), (4, (69737 / 282348)), (6, (1 / 4)), (11, (425 / 282348))]

def x7Wedge4D4K1G4C2 : X7Evidence := .floor [(0, (1340919 / 6707008)), (3, (13175 / 1886346)), (4, (464999 / 1886346)), (6, (1 / 4)), (12, (13175 / 7545384))]

def x7Wedge4D4K1G4C3 : X7Evidence := .floor [(0, (296973 / 1502336)), (3, (13175 / 1267596)), (4, (311629 / 1267596)), (6, (1 / 4)), (13, (2635 / 1267596))]

def x7Wedge4D4K1G4C4 : X7Evidence := .floor [(0, (1772757 / 9121024)), (3, (13175 / 855096)), (4, (628147 / 2565288)), (6, (1 / 4)), (14, (13175 / 5130576))]

def x7Wedge4D4K1G4C5 : X7Evidence := .floor [(0, (2636433 / 13949056)), (3, (92225 / 3923172)), (4, (954443 / 3923172)), (6, (1 / 4)), (15, (13175 / 3923172))]

def x7Wedge4D4K1G4C6 : X7Evidence := .floor [(1, (779585 / 17339728)), (3, (42916250 / 56800359)), (4, (161022817 / 908805744)), (15, (1 / 28)), (16, (1263923 / 1817611488))]

def x7Wedge4D4K1G4C7 : X7Evidence := .floor [(1, (24703 / 598400)), (3, (3 / 4)), (4, (106251989 / 594000000)), (15, (5123011 / 148500000)), (16, (1263923 / 1188000000))]

def x7Wedge4D4K1G4C8 : X7Evidence := .floor [(1, (24703 / 598400)), (3, (3 / 4)), (4, (106251989 / 594000000)), (15, (5123011 / 148500000)), (16, (1263923 / 1188000000))]

def x7Wedge4D4K1G4C9 : X7Evidence := .floor [(1, (24703 / 598400)), (3, (3 / 4)), (4, (106251989 / 594000000)), (15, (5123011 / 148500000)), (16, (1263923 / 1188000000))]

def x7Wedge4D4K1G4 : ℕ → X7Evidence
  | 0 => x7Wedge4D4K1G4C0
  | 1 => x7Wedge4D4K1G4C0
  | 2 => x7Wedge4D4K1G4C0
  | 3 => x7Wedge4D4K1G4C1
  | 4 => x7Wedge4D4K1G4C2
  | 5 => x7Wedge4D4K1G4C3
  | 6 => x7Wedge4D4K1G4C4
  | 7 => x7Wedge4D4K1G4C5
  | 8 => x7Wedge4D4K1G4C6
  | 9 => x7Wedge4D4K1G4C7
  | 10 => x7Wedge4D4K1G4C8
  | 11 => x7Wedge4D4K1G4C9
  | _ => .floor []

def x7Wedge4D4K1G1C0 : X7Evidence := .floor [(0, (1340919 / 6707008)), (3, (13175 / 1886346)), (4, (464999 / 1886346)), (6, (1 / 4)), (10, (13175 / 7545384))]

def x7Wedge4D4K1G1C1 : X7Evidence := .floor [(0, (727 / 4064)), (3, (13175 / 339471)), (4, (81574 / 339471)), (6, (1 / 4)), (11, (13175 / 2715768))]

def x7Wedge4D4K1G1C2 : X7Evidence := .floor [(0, (11968317 / 76752544)), (3, (355725 / 2398517)), (4, (1139971 / 4797034)), (6, (1924217 / 9594068)), (11, (118575 / 19188136))]

def x7Wedge4D4K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge4D4K1G1C0
  | 1 => x7Wedge4D4K1G1C0
  | 2 => x7Wedge4D4K1G1C0
  | 3 => x7Wedge4D4K1G1C0
  | 4 => x7Wedge4D4K1G1C0
  | 5 => x7Wedge4D4K1G1C1
  | 6 => x7Wedge4D4K1G1C1
  | 7 => x7Wedge4D4K1G1C1
  | 8 => x7Wedge4D4K1G1C1
  | 9 => x7Wedge4D4K1G1C2
  | 10 => x7Wedge4D4K1G1C2
  | 11 => x7Wedge4D4K1G1C2
  | _ => .floor []

def x7Wedge4D4K1G2C0 : X7Evidence := .floor [(0, (1196973 / 5902336)), (3, (13175 / 4980096)), (4, (1231849 / 4980096)), (6, (1 / 4)), (10, (13175 / 9960192))]

def x7Wedge4D4K1G2C1 : X7Evidence := .floor [(0, (1340919 / 6707008)), (3, (13175 / 1886346)), (4, (464999 / 1886346)), (6, (1 / 4)), (11, (13175 / 7545384))]

def x7Wedge4D4K1G2C2 : X7Evidence := .floor [(0, (1772757 / 9121024)), (3, (13175 / 855096)), (4, (628147 / 2565288)), (6, (1 / 4)), (12, (13175 / 5130576))]

def x7Wedge4D4K1G2C3 : X7Evidence := .floor [(0, (727 / 4064)), (3, (13175 / 339471)), (4, (81574 / 339471)), (6, (1 / 4)), (13, (13175 / 2715768))]

def x7Wedge4D4K1G2C4 : X7Evidence := .floor [(0, (11968317 / 76752544)), (3, (355725 / 2398517)), (4, (1139971 / 4797034)), (6, (1924217 / 9594068)), (13, (118575 / 19188136))]

def x7Wedge4D4K1G2C5 : X7Evidence := .floor [(0, (11968317 / 76752544)), (3, (355725 / 2398517)), (4, (1139971 / 4797034)), (6, (1924217 / 9594068)), (13, (118575 / 19188136))]

def x7Wedge4D4K1G2 : ℕ → X7Evidence
  | 0 => x7Wedge4D4K1G2C0
  | 1 => x7Wedge4D4K1G2C0
  | 2 => x7Wedge4D4K1G2C0
  | 3 => x7Wedge4D4K1G2C1
  | 4 => x7Wedge4D4K1G2C1
  | 5 => x7Wedge4D4K1G2C2
  | 6 => x7Wedge4D4K1G2C2
  | 7 => x7Wedge4D4K1G2C3
  | 8 => x7Wedge4D4K1G2C3
  | 9 => x7Wedge4D4K1G2C4
  | 10 => x7Wedge4D4K1G2C4
  | 11 => x7Wedge4D4K1G2C5
  | _ => .floor []

def x7Wedge4D5K1G5C0 : X7Evidence := .floor [(0, (6256011 / 748000)), (1, (192641 / 23375)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge4D5K1G5C1 : X7Evidence := .floor [(0, (6256011 / 748000)), (1, (192641 / 23375)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge4D5K1G5C2 : X7Evidence := .floor [(0, (6256011 / 748000)), (1, (192641 / 23375)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge4D5K1G5C3 : X7Evidence := .floor [(0, (6256011 / 748000)), (1, (192641 / 23375)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge4D5K1G5C4 : X7Evidence := .floor [(0, (6256011 / 748000)), (1, (192641 / 23375)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge4D5K1G5C5 : X7Evidence := .floor [(0, (6256011 / 748000)), (1, (192641 / 23375)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge4D5K1G5C6 : X7Evidence := .floor [(0, (6256011 / 748000)), (1, (192641 / 23375)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge4D5K1G5C7 : X7Evidence := .floor [(0, (6256011 / 748000)), (1, (192641 / 23375)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge4D5K1G5C8 : X7Evidence := .floor [(0, (6256011 / 748000)), (1, (192641 / 23375)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge4D5K1G5C9 : X7Evidence := .floor [(0, (6256011 / 748000)), (1, (192641 / 23375)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge4D5K1G5 : ℕ → X7Evidence
  | 0 => x7Wedge4D5K1G5C0
  | 1 => x7Wedge4D5K1G5C0
  | 2 => x7Wedge4D5K1G5C0
  | 3 => x7Wedge4D5K1G5C1
  | 4 => x7Wedge4D5K1G5C2
  | 5 => x7Wedge4D5K1G5C3
  | 6 => x7Wedge4D5K1G5C4
  | 7 => x7Wedge4D5K1G5C5
  | 8 => x7Wedge4D5K1G5C6
  | 9 => x7Wedge4D5K1G5C7
  | 10 => x7Wedge4D5K1G5C8
  | 11 => x7Wedge4D5K1G5C9
  | _ => .floor []

def x7Wedge4D5K1G1C0 : X7Evidence := .floor [(0, (6256011 / 748000)), (1, (192641 / 23375)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge4D5K1G1C1 : X7Evidence := .floor [(0, (6256011 / 748000)), (1, (192641 / 23375)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge4D5K1G1C2 : X7Evidence := .floor [(0, (6256011 / 748000)), (1, (192641 / 23375)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge4D5K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge4D5K1G1C0
  | 1 => x7Wedge4D5K1G1C0
  | 2 => x7Wedge4D5K1G1C0
  | 3 => x7Wedge4D5K1G1C0
  | 4 => x7Wedge4D5K1G1C0
  | 5 => x7Wedge4D5K1G1C0
  | 6 => x7Wedge4D5K1G1C1
  | 7 => x7Wedge4D5K1G1C1
  | 8 => x7Wedge4D5K1G1C1
  | 9 => x7Wedge4D5K1G1C1
  | 10 => x7Wedge4D5K1G1C1
  | 11 => x7Wedge4D5K1G1C2
  | _ => .floor []

def x7Wedge4Cases : X7Type → ℕ → X7Evidence
  | ⟨1, 1, 0⟩ => x7Wedge4D1K1G1
  | ⟨1, 2, 0⟩ => x7Wedge4D1K2G1
  | ⟨1, 3, 0⟩ => x7Wedge4D1K3G1
  | ⟨1, 4, 0⟩ => x7Wedge4D1K4G1
  | ⟨1, 5, 0⟩ => x7Wedge4D1K5G1
  | ⟨2, 1, 0⟩ => x7Wedge4D2K1G2
  | ⟨2, 1, 1⟩ => x7Wedge4D2K1G1
  | ⟨2, 2, 0⟩ => x7Wedge4D2K2G2
  | ⟨2, 2, 1⟩ => x7Wedge4D2K2G1
  | ⟨3, 1, 0⟩ => x7Wedge4D3K1G3
  | ⟨3, 1, 1⟩ => x7Wedge4D3K1G1
  | ⟨3, 1, 2⟩ => x7Wedge4D3K1G1
  | ⟨4, 1, 0⟩ => x7Wedge4D4K1G4
  | ⟨4, 1, 1⟩ => x7Wedge4D4K1G1
  | ⟨4, 1, 2⟩ => x7Wedge4D4K1G2
  | ⟨4, 1, 3⟩ => x7Wedge4D4K1G1
  | ⟨5, 1, 0⟩ => x7Wedge4D5K1G5
  | ⟨5, 1, 1⟩ => x7Wedge4D5K1G1
  | ⟨5, 1, 2⟩ => x7Wedge4D5K1G1
  | ⟨5, 1, 3⟩ => x7Wedge4D5K1G1
  | ⟨5, 1, 4⟩ => x7Wedge4D5K1G1
  | _ => fun _ => .floor []

theorem x7Wedge4Cases_ok : ∀ ty ∈ x7Types, ∀ q ≤ 11,
    (x7Wedge4Cases ty q).ok x7Wedge4Cell ty q = true := by
  intro ty hty q hq
  simp only [x7Types, List.mem_cons, List.not_mem_nil, or_false] at hty
  rcases hty with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> interval_cases q <;> decide +kernel

def x7Wedge4Strip : X7Strip x7Types := ⟨x7Wedge4Cell, x7Wedge4Cases, x7Wedge4Cases_ok⟩

end Erdos361.Certificates.Row24Signed
