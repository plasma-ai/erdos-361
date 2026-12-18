module

public import Erdos361.Certificates.Row24Signed.X7Checker
import Mathlib.Tactic.IntervalCases

/-! # Donor cuts for the lower packing wedge -/

@[expose] public section

namespace Erdos361.Certificates.Row24Signed

def x7Wedge13Cell : Cell := ⟨(22313 / 50625), (14881 / 33750), (18 / 77), (-24 / 77), (-3277847 / 17000000), (8991 / 13600), 0⟩

def x7Wedge13D1K1G1C0 : X7Evidence := .floor [(0, (2816505 / 1309)), (1, (256185 / 119)), (2, 2), (6, 1), (10, (1 / 2))]

def x7Wedge13D1K1G1C1 : X7Evidence := .floor [(0, (2440971 / 1309)), (1, (222027 / 119)), (2, (3 / 2)), (6, 1), (11, (1 / 2))]

def x7Wedge13D1K1G1C2 : X7Evidence := .floor [(0, (187767 / 119)), (1, (187869 / 119)), (2, 1), (6, 1), (12, (1 / 2))]

def x7Wedge13D1K1G1C3 : X7Evidence := .floor [(0, (1689903 / 1309)), (1, (153711 / 119)), (2, (1 / 2)), (6, 1), (13, (1 / 2))]

def x7Wedge13D1K1G1C4 : X7Evidence := .floor [(0, (187767 / 187)), (1, (17079 / 17)), (6, 1), (14, (1 / 2))]

def x7Wedge13D1K1G1C5 : X7Evidence := .floor [(0, (757494 / 1309)), (1, (68928 / 119)), (4, (1 / 7)), (6, 1), (15, (3 / 7))]

def x7Wedge13D1K1G1C6 : X7Evidence := .floor [(1, (399935 / 1044106)), (3, (34666000 / 27361719)), (4, (10877585 / 27361719)), (15, (1 / 7)), (16, (4333250 / 27361719))]

def x7Wedge13D1K1G1C7 : X7Evidence := .floor [(1, (30900665 / 83699704)), (3, (2300500 / 1846317)), (4, (31446559 / 66467412)), (16, (1 / 8)), (17, (2300500 / 16616853))]

def x7Wedge13D1K1G1C8 : X7Evidence := .floor [(1, (5045 / 14542)), (3, (238000 / 196317)), (4, (105091 / 196317)), (17, (1 / 9)), (18, (23800 / 196317))]

def x7Wedge13D1K1G1C9 : X7Evidence := .floor [(0, (5 / 11)), (4, (7909 / 10125)), (17, (191 / 2025)), (18, (17 / 1125))]

def x7Wedge13D1K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge13D1K1G1C0
  | 1 => x7Wedge13D1K1G1C0
  | 2 => x7Wedge13D1K1G1C0
  | 3 => x7Wedge13D1K1G1C1
  | 4 => x7Wedge13D1K1G1C2
  | 5 => x7Wedge13D1K1G1C3
  | 6 => x7Wedge13D1K1G1C4
  | 7 => x7Wedge13D1K1G1C5
  | 8 => x7Wedge13D1K1G1C6
  | 9 => x7Wedge13D1K1G1C7
  | 10 => x7Wedge13D1K1G1C8
  | 11 => x7Wedge13D1K1G1C9
  | _ => .floor []

def x7Wedge13D1K2G1C0 : X7Evidence := .floor [(1, (50625 / 132083)), (2, 1), (4, (55684 / 132083)), (6, (69494 / 132083)), (10, (6905 / 264166))]

def x7Wedge13D1K2G1C1 : X7Evidence := .floor [(0, (487346 / 1309)), (1, (133081 / 357)), (2, (5 / 6)), (6, (2 / 3)), (11, (1 / 6))]

def x7Wedge13D1K2G1C2 : X7Evidence := .floor [(0, (21304 / 77)), (1, (5819 / 21)), (2, (2 / 3)), (6, (2 / 3)), (12, (1 / 6))]

def x7Wedge13D1K2G1C3 : X7Evidence := .floor [(0, (236990 / 1309)), (1, (64765 / 357)), (2, (1 / 2)), (6, (2 / 3)), (13, (1 / 6))]

def x7Wedge13D1K2G1C4 : X7Evidence := .floor [(0, (111812 / 1309)), (1, (30607 / 357)), (2, (1 / 3)), (6, (2 / 3)), (14, (1 / 6))]

def x7Wedge13D1K2G1C5 : X7Evidence := .floor [(1, (1029395 / 10709677)), (3, (1288000 / 1546317)), (4, (3097414 / 28349145)), (14, (13400219 / 170094870)), (15, (4377049 / 85047435))]

def x7Wedge13D1K2G1C6 : X7Evidence := .floor [(0, (28337360 / 168567971)), (3, (31636000 / 73016073)), (4, (7297309 / 24338691)), (14, (4936511 / 146032146)), (15, (2403781 / 73016073))]

def x7Wedge13D1K2G1C7 : X7Evidence := .floor [(0, (28337360 / 168567971)), (3, (31636000 / 73016073)), (4, (7297309 / 24338691)), (14, (4936511 / 146032146)), (15, (2403781 / 73016073))]

def x7Wedge13D1K2G1 : ℕ → X7Evidence
  | 0 => x7Wedge13D1K2G1C0
  | 1 => x7Wedge13D1K2G1C0
  | 2 => x7Wedge13D1K2G1C0
  | 3 => x7Wedge13D1K2G1C0
  | 4 => x7Wedge13D1K2G1C0
  | 5 => x7Wedge13D1K2G1C1
  | 6 => x7Wedge13D1K2G1C2
  | 7 => x7Wedge13D1K2G1C3
  | 8 => x7Wedge13D1K2G1C4
  | 9 => x7Wedge13D1K2G1C5
  | 10 => x7Wedge13D1K2G1C6
  | 11 => x7Wedge13D1K2G1C7
  | _ => .floor []

def x7Wedge13D1K3G1C0 : X7Evidence := .floor [(1, (5625 / 201947)), (2, (74270 / 201947)), (4, (53407 / 201947)), (6, (74270 / 201947)), (10, (20863 / 1211682))]

def x7Wedge13D1K3G1C1 : X7Evidence := .floor [(1, (5625 / 139358)), (2, (299579 / 836148)), (4, (16272 / 69679)), (6, (53407 / 139358)), (11, (20863 / 836148))]

def x7Wedge13D1K3G1C2 : X7Evidence := .floor [(1, (5625 / 76769)), (2, (1 / 3)), (4, (11681 / 76769)), (6, (32544 / 76769)), (12, (20863 / 460614))]

def x7Wedge13D1K3G1C3 : X7Evidence := .floor [(0, (780 / 7930483)), (3, (7084000 / 10305387)), (4, (803 / 10305387)), (12, (1288073 / 20610774)), (13, (71515 / 3435129))]

def x7Wedge13D1K3G1C4 : X7Evidence := .floor [(0, (2147245 / 25022657)), (3, (18136000 / 32516073)), (4, (3755927 / 32516073)), (12, (1556146 / 32516073)), (13, (71515 / 10838691))]

def x7Wedge13D1K3G1C5 : X7Evidence := .floor [(0, (2147245 / 25022657)), (3, (18136000 / 32516073)), (4, (3755927 / 32516073)), (12, (1556146 / 32516073)), (13, (71515 / 10838691))]

def x7Wedge13D1K3G1 : ℕ → X7Evidence
  | 0 => x7Wedge13D1K3G1C0
  | 1 => x7Wedge13D1K3G1C0
  | 2 => x7Wedge13D1K3G1C0
  | 3 => x7Wedge13D1K3G1C0
  | 4 => x7Wedge13D1K3G1C0
  | 5 => x7Wedge13D1K3G1C0
  | 6 => x7Wedge13D1K3G1C0
  | 7 => x7Wedge13D1K3G1C1
  | 8 => x7Wedge13D1K3G1C2
  | 9 => x7Wedge13D1K3G1C3
  | 10 => x7Wedge13D1K3G1C4
  | 11 => x7Wedge13D1K3G1C5
  | _ => .floor []

def x7Wedge13D1K4G1C0 : X7Evidence := .floor [(0, (50625 / 329032)), (2, (357 / 7478)), (4, (5693 / 29912)), (6, (8549 / 29912)), (10, (357 / 29912))]

def x7Wedge13D1K4G1C1 : X7Evidence := .floor [(0, (1843317 / 18665636)), (3, (183600 / 424219)), (4, (118219 / 1696876)), (6, (118219 / 1696876)), (10, (15300 / 424219))]

def x7Wedge13D1K4G1C2 : X7Evidence := .floor [(0, (1843317 / 18665636)), (3, (183600 / 424219)), (4, (118219 / 1696876)), (6, (118219 / 1696876)), (10, (15300 / 424219))]

def x7Wedge13D1K4G1C3 : X7Evidence := .floor [(0, (1843317 / 18665636)), (3, (183600 / 424219)), (4, (118219 / 1696876)), (6, (118219 / 1696876)), (10, (15300 / 424219))]

def x7Wedge13D1K4G1 : ℕ → X7Evidence
  | 0 => x7Wedge13D1K4G1C0
  | 1 => x7Wedge13D1K4G1C0
  | 2 => x7Wedge13D1K4G1C0
  | 3 => x7Wedge13D1K4G1C0
  | 4 => x7Wedge13D1K4G1C0
  | 5 => x7Wedge13D1K4G1C0
  | 6 => x7Wedge13D1K4G1C0
  | 7 => x7Wedge13D1K4G1C0
  | 8 => x7Wedge13D1K4G1C0
  | 9 => x7Wedge13D1K4G1C1
  | 10 => x7Wedge13D1K4G1C2
  | 11 => x7Wedge13D1K4G1C3
  | _ => .floor []

def x7Wedge13D1K5G1C0 : X7Evidence := .floor [(0, (3539751 / 374000)), (1, (37369 / 4000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge13D1K5G1C1 : X7Evidence := .floor [(0, (3539751 / 374000)), (1, (37369 / 4000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge13D1K5G1 : ℕ → X7Evidence
  | 0 => x7Wedge13D1K5G1C0
  | 1 => x7Wedge13D1K5G1C0
  | 2 => x7Wedge13D1K5G1C0
  | 3 => x7Wedge13D1K5G1C0
  | 4 => x7Wedge13D1K5G1C0
  | 5 => x7Wedge13D1K5G1C0
  | 6 => x7Wedge13D1K5G1C0
  | 7 => x7Wedge13D1K5G1C0
  | 8 => x7Wedge13D1K5G1C0
  | 9 => x7Wedge13D1K5G1C0
  | 10 => x7Wedge13D1K5G1C0
  | 11 => x7Wedge13D1K5G1C1
  | _ => .floor []

def x7Wedge13D2K1G2C0 : X7Evidence := .floor [(0, (1459596 / 1309)), (1, (265429 / 238)), (2, (1 / 2)), (6, (1 / 2)), (10, (1 / 4))]

def x7Wedge13D2K1G2C1 : X7Evidence := .floor [(0, (1271829 / 1309)), (1, (231271 / 238)), (2, (1 / 4)), (6, (1 / 2)), (11, (1 / 4))]

def x7Wedge13D2K1G2C2 : X7Evidence := .floor [(0, (154866 / 187)), (1, (28159 / 34)), (6, (1 / 2)), (12, (1 / 4))]

def x7Wedge13D2K1G2C3 : X7Evidence := .floor [(0, (198357 / 374)), (1, (9017 / 17)), (4, (1 / 10)), (6, (1 / 2)), (13, (1 / 5))]

def x7Wedge13D2K1G2C4 : X7Evidence := .floor [(0, (124107 / 374)), (1, (5642 / 17)), (4, (1 / 6)), (6, (1 / 2)), (14, (1 / 6))]

def x7Wedge13D2K1G2C5 : X7Evidence := .floor [(0, (497499 / 2618)), (1, (22619 / 119)), (4, (3 / 14)), (6, (1 / 2)), (15, (1 / 7))]

def x7Wedge13D2K1G2C6 : X7Evidence := .floor [(1, (1326355 / 8352848)), (3, (25384750 / 27361719)), (4, (54768559 / 218893752)), (15, (1 / 14)), (16, (23407781 / 437787504))]

def x7Wedge13D2K1G2C7 : X7Evidence := .floor [(0, (11795 / 168893912)), (3, (698500 / 1016073)), (4, (24386555 / 73157256)), (16, (1 / 16)), (17, (380927 / 18289314))]

def x7Wedge13D2K1G2C8 : X7Evidence := .floor [(0, (37099 / 299200)), (3, (1 / 2)), (4, (30755927 / 81000000)), (16, (744073 / 18000000)), (17, (380927 / 20250000))]

def x7Wedge13D2K1G2C9 : X7Evidence := .floor [(0, (37099 / 299200)), (3, (1 / 2)), (4, (30755927 / 81000000)), (16, (744073 / 18000000)), (17, (380927 / 20250000))]

def x7Wedge13D2K1G2 : ℕ → X7Evidence
  | 0 => x7Wedge13D2K1G2C0
  | 1 => x7Wedge13D2K1G2C0
  | 2 => x7Wedge13D2K1G2C0
  | 3 => x7Wedge13D2K1G2C1
  | 4 => x7Wedge13D2K1G2C2
  | 5 => x7Wedge13D2K1G2C3
  | 6 => x7Wedge13D2K1G2C4
  | 7 => x7Wedge13D2K1G2C5
  | 8 => x7Wedge13D2K1G2C6
  | 9 => x7Wedge13D2K1G2C7
  | 10 => x7Wedge13D2K1G2C8
  | 11 => x7Wedge13D2K1G2C9
  | _ => .floor []

def x7Wedge13D2K1G1C0 : X7Evidence := .floor [(0, (1459596 / 1309)), (1, (265429 / 238)), (2, (1 / 2)), (6, (1 / 2)), (10, (1 / 4))]

def x7Wedge13D2K1G1C1 : X7Evidence := .floor [(0, (154866 / 187)), (1, (28159 / 34)), (6, (1 / 2)), (11, (1 / 4))]

def x7Wedge13D2K1G1C2 : X7Evidence := .floor [(0, (124107 / 374)), (1, (5642 / 17)), (4, (1 / 6)), (6, (1 / 2)), (12, (1 / 6))]

def x7Wedge13D2K1G1C3 : X7Evidence := .floor [(0, (62589 / 748)), (1, (5693 / 68)), (4, (1 / 4)), (6, (1 / 2)), (13, (1 / 8))]

def x7Wedge13D2K1G1C4 : X7Evidence := .floor [(1, (2059745 / 1977712)), (3, (444250 / 196317)), (4, (176023 / 7852680)), (13, (1 / 16)), (14, (692183 / 3926340))]

def x7Wedge13D2K1G1C5 : X7Evidence := .floor [(0, (37099 / 299200)), (3, (1 / 2)), (4, (30755927 / 81000000)), (13, (1644073 / 32400000)), (14, (380927 / 40500000))]

def x7Wedge13D2K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge13D2K1G1C0
  | 1 => x7Wedge13D2K1G1C0
  | 2 => x7Wedge13D2K1G1C0
  | 3 => x7Wedge13D2K1G1C1
  | 4 => x7Wedge13D2K1G1C1
  | 5 => x7Wedge13D2K1G1C2
  | 6 => x7Wedge13D2K1G1C2
  | 7 => x7Wedge13D2K1G1C3
  | 8 => x7Wedge13D2K1G1C3
  | 9 => x7Wedge13D2K1G1C4
  | 10 => x7Wedge13D2K1G1C4
  | 11 => x7Wedge13D2K1G1C5
  | _ => .floor []

def x7Wedge13D2K2G2C0 : X7Evidence := .floor [(0, (253125 / 1245728)), (4, (27853 / 113248)), (6, (28465 / 113248)), (10, (153 / 113248))]

def x7Wedge13D2K2G2C1 : X7Evidence := .floor [(0, (331364439 / 1641872012)), (3, (61200 / 37315273)), (4, (36580873 / 149261092)), (6, (37560073 / 149261092)), (11, (61200 / 37315273))]

def x7Wedge13D2K2G2C2 : X7Evidence := .floor [(0, (11714949 / 58662692)), (3, (61200 / 14665673)), (4, (14298473 / 58662692)), (6, (14788073 / 58662692)), (12, (30600 / 14665673))]

def x7Wedge13D2K2G2C3 : X7Evidence := .floor [(0, (184093317 / 939286436)), (3, (183600 / 21347419)), (4, (20613019 / 85389676)), (6, (21592219 / 85389676)), (13, (61200 / 21347419))]

def x7Wedge13D2K2G2C4 : X7Evidence := .floor [(0, (27614439 / 146998412)), (3, (61200 / 3340873)), (4, (3157273 / 13363492)), (6, (3402073 / 13363492)), (14, (15300 / 3340873))]

def x7Wedge13D2K2G2C5 : X7Evidence := .floor [(0, (3314439 / 20299532)), (3, (61200 / 461353)), (4, (424633 / 1845412)), (6, (375673 / 1845412)), (14, (3060 / 461353))]

def x7Wedge13D2K2G2C6 : X7Evidence := .floor [(0, (3314439 / 20299532)), (3, (61200 / 461353)), (4, (424633 / 1845412)), (6, (375673 / 1845412)), (14, (3060 / 461353))]

def x7Wedge13D2K2G2C7 : X7Evidence := .floor [(0, (3314439 / 20299532)), (3, (61200 / 461353)), (4, (424633 / 1845412)), (6, (375673 / 1845412)), (14, (3060 / 461353))]

def x7Wedge13D2K2G2 : ℕ → X7Evidence
  | 0 => x7Wedge13D2K2G2C0
  | 1 => x7Wedge13D2K2G2C0
  | 2 => x7Wedge13D2K2G2C0
  | 3 => x7Wedge13D2K2G2C0
  | 4 => x7Wedge13D2K2G2C0
  | 5 => x7Wedge13D2K2G2C1
  | 6 => x7Wedge13D2K2G2C2
  | 7 => x7Wedge13D2K2G2C3
  | 8 => x7Wedge13D2K2G2C4
  | 9 => x7Wedge13D2K2G2C5
  | 10 => x7Wedge13D2K2G2C6
  | 11 => x7Wedge13D2K2G2C7
  | _ => .floor []

def x7Wedge13D2K2G1C0 : X7Evidence := .floor [(0, (253125 / 1245728)), (4, (27853 / 113248)), (6, (28465 / 113248)), (10, (153 / 113248))]

def x7Wedge13D2K2G1C1 : X7Evidence := .floor [(0, (11714949 / 58662692)), (3, (61200 / 14665673)), (4, (14298473 / 58662692)), (6, (14788073 / 58662692)), (11, (30600 / 14665673))]

def x7Wedge13D2K2G1C2 : X7Evidence := .floor [(0, (27614439 / 146998412)), (3, (61200 / 3340873)), (4, (3157273 / 13363492)), (6, (3402073 / 13363492)), (12, (15300 / 3340873))]

def x7Wedge13D2K2G1C3 : X7Evidence := .floor [(0, (3314439 / 20299532)), (3, (61200 / 461353)), (4, (424633 / 1845412)), (6, (375673 / 1845412)), (12, (3060 / 461353))]

def x7Wedge13D2K2G1C4 : X7Evidence := .floor [(0, (3314439 / 20299532)), (3, (61200 / 461353)), (4, (424633 / 1845412)), (6, (375673 / 1845412)), (12, (3060 / 461353))]

def x7Wedge13D2K2G1 : ℕ → X7Evidence
  | 0 => x7Wedge13D2K2G1C0
  | 1 => x7Wedge13D2K2G1C0
  | 2 => x7Wedge13D2K2G1C0
  | 3 => x7Wedge13D2K2G1C0
  | 4 => x7Wedge13D2K2G1C0
  | 5 => x7Wedge13D2K2G1C1
  | 6 => x7Wedge13D2K2G1C1
  | 7 => x7Wedge13D2K2G1C2
  | 8 => x7Wedge13D2K2G1C2
  | 9 => x7Wedge13D2K2G1C3
  | 10 => x7Wedge13D2K2G1C3
  | 11 => x7Wedge13D2K2G1C4
  | _ => .floor []

def x7Wedge13D3K1G3C0 : X7Evidence := .floor [(0, (143899 / 187)), (1, (39239 / 51)), (6, (1 / 3)), (10, (1 / 6))]

def x7Wedge13D3K1G3C1 : X7Evidence := .floor [(0, (82024 / 187)), (1, (22364 / 51)), (4, (1 / 9)), (6, (1 / 3)), (11, (1 / 9))]

def x7Wedge13D3K1G3C2 : X7Evidence := .floor [(0, (102173 / 374)), (1, (27853 / 102)), (4, (1 / 6)), (6, (1 / 3)), (12, (1 / 12))]

def x7Wedge13D3K1G3C3 : X7Evidence := .floor [(0, (32524 / 187)), (1, (8864 / 51)), (4, (1 / 5)), (6, (1 / 3)), (13, (1 / 15))]

def x7Wedge13D3K1G3C4 : X7Evidence := .floor [(0, (20149 / 187)), (1, (5489 / 51)), (4, (2 / 9)), (6, (1 / 3)), (14, (1 / 18))]

def x7Wedge13D3K1G3C5 : X7Evidence := .floor [(0, (79168 / 1309)), (1, (21548 / 357)), (4, (5 / 21)), (6, (1 / 3)), (15, (1 / 21))]

def x7Wedge13D3K1G3C6 : X7Evidence := .floor [(1, (175495 / 2088212)), (3, (22291000 / 27361719)), (4, (11004463 / 54723438)), (15, (1 / 21)), (16, (2024927 / 109446876))]

def x7Wedge13D3K1G3C7 : X7Evidence := .floor [(0, (1033 / 74800)), (3, (2 / 3)), (4, (4979309 / 20250000)), (15, (83191 / 5062500)), (16, (1105163 / 40500000))]

def x7Wedge13D3K1G3C8 : X7Evidence := .floor [(0, (1033 / 74800)), (3, (2 / 3)), (4, (4979309 / 20250000)), (15, (83191 / 5062500)), (16, (1105163 / 40500000))]

def x7Wedge13D3K1G3C9 : X7Evidence := .floor [(0, (1033 / 74800)), (3, (2 / 3)), (4, (4979309 / 20250000)), (15, (83191 / 5062500)), (16, (1105163 / 40500000))]

def x7Wedge13D3K1G3 : ℕ → X7Evidence
  | 0 => x7Wedge13D3K1G3C0
  | 1 => x7Wedge13D3K1G3C0
  | 2 => x7Wedge13D3K1G3C0
  | 3 => x7Wedge13D3K1G3C1
  | 4 => x7Wedge13D3K1G3C2
  | 5 => x7Wedge13D3K1G3C3
  | 6 => x7Wedge13D3K1G3C4
  | 7 => x7Wedge13D3K1G3C5
  | 8 => x7Wedge13D3K1G3C6
  | 9 => x7Wedge13D3K1G3C7
  | 10 => x7Wedge13D3K1G3C8
  | 11 => x7Wedge13D3K1G3C9
  | _ => .floor []

def x7Wedge13D3K1G1C0 : X7Evidence := .floor [(0, (82024 / 187)), (1, (22364 / 51)), (4, (1 / 9)), (6, (1 / 3)), (10, (1 / 9))]

def x7Wedge13D3K1G1C1 : X7Evidence := .floor [(0, (20149 / 187)), (1, (5489 / 51)), (4, (2 / 9)), (6, (1 / 3)), (11, (1 / 18))]

def x7Wedge13D3K1G1C2 : X7Evidence := .floor [(0, (363676 / 3725601)), (3, (6400 / 179307)), (4, (405583 / 1613763)), (6, (1 / 3)), (12, (66169 / 1613763))]

def x7Wedge13D3K1G1C3 : X7Evidence := .floor [(0, (6273411 / 30239209)), (3, (36800 / 485121)), (4, (1323025 / 4366089)), (6, (31846 / 161707)), (12, (66169 / 4366089))]

def x7Wedge13D3K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge13D3K1G1C0
  | 1 => x7Wedge13D3K1G1C0
  | 2 => x7Wedge13D3K1G1C0
  | 3 => x7Wedge13D3K1G1C0
  | 4 => x7Wedge13D3K1G1C1
  | 5 => x7Wedge13D3K1G1C1
  | 6 => x7Wedge13D3K1G1C1
  | 7 => x7Wedge13D3K1G1C2
  | 8 => x7Wedge13D3K1G1C2
  | 9 => x7Wedge13D3K1G1C2
  | 10 => x7Wedge13D3K1G1C3
  | 11 => x7Wedge13D3K1G1C3
  | _ => .floor []

def x7Wedge13D4K1G4C0 : X7Evidence := .floor [(0, (1196973 / 5887684)), (3, (6800 / 3612897)), (4, (3585697 / 14451588)), (6, (1 / 4)), (10, (3400 / 3612897))]

def x7Wedge13D4K1G4C1 : X7Evidence := .floor [(0, (6272757 / 30989156)), (3, (6800 / 2112897)), (4, (6284291 / 25354764)), (6, (1 / 4)), (11, (6800 / 6338691))]

def x7Wedge13D4K1G4C2 : X7Evidence := .floor [(0, (1340919 / 6663052)), (3, (6800 / 1362897)), (4, (1349297 / 5451588)), (6, (1 / 4)), (12, (1700 / 1362897))]

def x7Wedge13D4K1G4C3 : X7Evidence := .floor [(0, (296973 / 1487684)), (3, (6800 / 912897)), (4, (902017 / 3651588)), (6, (1 / 4)), (13, (1360 / 912897))]

def x7Wedge13D4K1G4C4 : X7Evidence := .floor [(0, (1772757 / 8989156)), (3, (6800 / 612897)), (4, (1811491 / 7354764)), (6, (1 / 4)), (14, (3400 / 1838691))]

def x7Wedge13D4K1G4C5 : X7Evidence := .floor [(0, (2636433 / 13641364)), (3, (47600 / 2790279)), (4, (2735879 / 11161116)), (6, (1 / 4)), (15, (6800 / 2790279))]

def x7Wedge13D4K1G4C6 : X7Evidence := .floor [(1, (779585 / 16705696)), (3, (20744125 / 27361719)), (4, (77284997 / 437787504)), (15, (1 / 28)), (16, (891343 / 875575008))]

def x7Wedge13D4K1G4C7 : X7Evidence := .floor [(1, (24703 / 598400)), (3, (3 / 4)), (4, (53163049 / 297000000)), (15, (2524451 / 74250000)), (16, (891343 / 594000000))]

def x7Wedge13D4K1G4C8 : X7Evidence := .floor [(1, (24703 / 598400)), (3, (3 / 4)), (4, (53163049 / 297000000)), (15, (2524451 / 74250000)), (16, (891343 / 594000000))]

def x7Wedge13D4K1G4C9 : X7Evidence := .floor [(1, (24703 / 598400)), (3, (3 / 4)), (4, (53163049 / 297000000)), (15, (2524451 / 74250000)), (16, (891343 / 594000000))]

def x7Wedge13D4K1G4 : ℕ → X7Evidence
  | 0 => x7Wedge13D4K1G4C0
  | 1 => x7Wedge13D4K1G4C0
  | 2 => x7Wedge13D4K1G4C0
  | 3 => x7Wedge13D4K1G4C1
  | 4 => x7Wedge13D4K1G4C2
  | 5 => x7Wedge13D4K1G4C3
  | 6 => x7Wedge13D4K1G4C4
  | 7 => x7Wedge13D4K1G4C5
  | 8 => x7Wedge13D4K1G4C6
  | 9 => x7Wedge13D4K1G4C7
  | 10 => x7Wedge13D4K1G4C8
  | 11 => x7Wedge13D4K1G4C9
  | _ => .floor []

def x7Wedge13D4K1G1C0 : X7Evidence := .floor [(0, (1340919 / 6663052)), (3, (6800 / 1362897)), (4, (1349297 / 5451588)), (6, (1 / 4)), (10, (1700 / 1362897))]

def x7Wedge13D4K1G1C1 : X7Evidence := .floor [(0, (727 / 3916)), (3, (6800 / 237897)), (4, (231097 / 951588)), (6, (1 / 4)), (11, (850 / 237897))]

def x7Wedge13D4K1G1C2 : X7Evidence := .floor [(0, (11968317 / 71456836)), (3, (183600 / 1624019)), (4, (1562819 / 6496076)), (6, (1379219 / 6496076)), (11, (7650 / 1624019))]

def x7Wedge13D4K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge13D4K1G1C0
  | 1 => x7Wedge13D4K1G1C0
  | 2 => x7Wedge13D4K1G1C0
  | 3 => x7Wedge13D4K1G1C0
  | 4 => x7Wedge13D4K1G1C0
  | 5 => x7Wedge13D4K1G1C1
  | 6 => x7Wedge13D4K1G1C1
  | 7 => x7Wedge13D4K1G1C1
  | 8 => x7Wedge13D4K1G1C1
  | 9 => x7Wedge13D4K1G1C2
  | 10 => x7Wedge13D4K1G1C2
  | 11 => x7Wedge13D4K1G1C2
  | _ => .floor []

def x7Wedge13D4K1G2C0 : X7Evidence := .floor [(0, (1196973 / 5887684)), (3, (6800 / 3612897)), (4, (3585697 / 14451588)), (6, (1 / 4)), (10, (3400 / 3612897))]

def x7Wedge13D4K1G2C1 : X7Evidence := .floor [(0, (1340919 / 6663052)), (3, (6800 / 1362897)), (4, (1349297 / 5451588)), (6, (1 / 4)), (11, (1700 / 1362897))]

def x7Wedge13D4K1G2C2 : X7Evidence := .floor [(0, (1772757 / 8989156)), (3, (6800 / 612897)), (4, (1811491 / 7354764)), (6, (1 / 4)), (12, (3400 / 1838691))]

def x7Wedge13D4K1G2C3 : X7Evidence := .floor [(0, (727 / 3916)), (3, (6800 / 237897)), (4, (231097 / 951588)), (6, (1 / 4)), (13, (850 / 237897))]

def x7Wedge13D4K1G2C4 : X7Evidence := .floor [(0, (11968317 / 71456836)), (3, (183600 / 1624019)), (4, (1562819 / 6496076)), (6, (1379219 / 6496076)), (13, (7650 / 1624019))]

def x7Wedge13D4K1G2C5 : X7Evidence := .floor [(0, (11968317 / 71456836)), (3, (183600 / 1624019)), (4, (1562819 / 6496076)), (6, (1379219 / 6496076)), (13, (7650 / 1624019))]

def x7Wedge13D4K1G2 : ℕ → X7Evidence
  | 0 => x7Wedge13D4K1G2C0
  | 1 => x7Wedge13D4K1G2C0
  | 2 => x7Wedge13D4K1G2C0
  | 3 => x7Wedge13D4K1G2C1
  | 4 => x7Wedge13D4K1G2C1
  | 5 => x7Wedge13D4K1G2C2
  | 6 => x7Wedge13D4K1G2C2
  | 7 => x7Wedge13D4K1G2C3
  | 8 => x7Wedge13D4K1G2C3
  | 9 => x7Wedge13D4K1G2C4
  | 10 => x7Wedge13D4K1G2C4
  | 11 => x7Wedge13D4K1G2C5
  | _ => .floor []

def x7Wedge13D5K1G5C0 : X7Evidence := .floor [(0, (3539751 / 374000)), (1, (37369 / 4000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge13D5K1G5C1 : X7Evidence := .floor [(0, (3539751 / 374000)), (1, (37369 / 4000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge13D5K1G5C2 : X7Evidence := .floor [(0, (3539751 / 374000)), (1, (37369 / 4000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge13D5K1G5C3 : X7Evidence := .floor [(0, (3539751 / 374000)), (1, (37369 / 4000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge13D5K1G5C4 : X7Evidence := .floor [(0, (3539751 / 374000)), (1, (37369 / 4000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge13D5K1G5C5 : X7Evidence := .floor [(0, (3539751 / 374000)), (1, (37369 / 4000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge13D5K1G5C6 : X7Evidence := .floor [(0, (3539751 / 374000)), (1, (37369 / 4000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge13D5K1G5C7 : X7Evidence := .floor [(0, (3539751 / 374000)), (1, (37369 / 4000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge13D5K1G5C8 : X7Evidence := .floor [(0, (3539751 / 374000)), (1, (37369 / 4000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge13D5K1G5C9 : X7Evidence := .floor [(0, (3539751 / 374000)), (1, (37369 / 4000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge13D5K1G5 : ℕ → X7Evidence
  | 0 => x7Wedge13D5K1G5C0
  | 1 => x7Wedge13D5K1G5C0
  | 2 => x7Wedge13D5K1G5C0
  | 3 => x7Wedge13D5K1G5C1
  | 4 => x7Wedge13D5K1G5C2
  | 5 => x7Wedge13D5K1G5C3
  | 6 => x7Wedge13D5K1G5C4
  | 7 => x7Wedge13D5K1G5C5
  | 8 => x7Wedge13D5K1G5C6
  | 9 => x7Wedge13D5K1G5C7
  | 10 => x7Wedge13D5K1G5C8
  | 11 => x7Wedge13D5K1G5C9
  | _ => .floor []

def x7Wedge13D5K1G1C0 : X7Evidence := .floor [(0, (3539751 / 374000)), (1, (37369 / 4000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge13D5K1G1C1 : X7Evidence := .floor [(0, (3539751 / 374000)), (1, (37369 / 4000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge13D5K1G1C2 : X7Evidence := .floor [(0, (3539751 / 374000)), (1, (37369 / 4000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge13D5K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge13D5K1G1C0
  | 1 => x7Wedge13D5K1G1C0
  | 2 => x7Wedge13D5K1G1C0
  | 3 => x7Wedge13D5K1G1C0
  | 4 => x7Wedge13D5K1G1C0
  | 5 => x7Wedge13D5K1G1C0
  | 6 => x7Wedge13D5K1G1C1
  | 7 => x7Wedge13D5K1G1C1
  | 8 => x7Wedge13D5K1G1C1
  | 9 => x7Wedge13D5K1G1C1
  | 10 => x7Wedge13D5K1G1C1
  | 11 => x7Wedge13D5K1G1C2
  | _ => .floor []

def x7Wedge13Cases : X7Type → ℕ → X7Evidence
  | ⟨1, 1, 0⟩ => x7Wedge13D1K1G1
  | ⟨1, 2, 0⟩ => x7Wedge13D1K2G1
  | ⟨1, 3, 0⟩ => x7Wedge13D1K3G1
  | ⟨1, 4, 0⟩ => x7Wedge13D1K4G1
  | ⟨1, 5, 0⟩ => x7Wedge13D1K5G1
  | ⟨2, 1, 0⟩ => x7Wedge13D2K1G2
  | ⟨2, 1, 1⟩ => x7Wedge13D2K1G1
  | ⟨2, 2, 0⟩ => x7Wedge13D2K2G2
  | ⟨2, 2, 1⟩ => x7Wedge13D2K2G1
  | ⟨3, 1, 0⟩ => x7Wedge13D3K1G3
  | ⟨3, 1, 1⟩ => x7Wedge13D3K1G1
  | ⟨3, 1, 2⟩ => x7Wedge13D3K1G1
  | ⟨4, 1, 0⟩ => x7Wedge13D4K1G4
  | ⟨4, 1, 1⟩ => x7Wedge13D4K1G1
  | ⟨4, 1, 2⟩ => x7Wedge13D4K1G2
  | ⟨4, 1, 3⟩ => x7Wedge13D4K1G1
  | ⟨5, 1, 0⟩ => x7Wedge13D5K1G5
  | ⟨5, 1, 1⟩ => x7Wedge13D5K1G1
  | ⟨5, 1, 2⟩ => x7Wedge13D5K1G1
  | ⟨5, 1, 3⟩ => x7Wedge13D5K1G1
  | ⟨5, 1, 4⟩ => x7Wedge13D5K1G1
  | _ => fun _ => .floor []

theorem x7Wedge13Cases_ok : ∀ ty ∈ x7Types, ∀ q ≤ 11,
    (x7Wedge13Cases ty q).ok x7Wedge13Cell ty q = true := by
  intro ty hty q hq
  simp only [x7Types, List.mem_cons, List.not_mem_nil, or_false] at hty
  rcases hty with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> interval_cases q <;> decide +kernel

def x7Wedge13Strip : X7Strip x7Types := ⟨x7Wedge13Cell, x7Wedge13Cases, x7Wedge13Cases_ok⟩

end Erdos361.Certificates.Row24Signed
