module

public import Erdos361.Certificates.Row24Signed.X7Checker
import Mathlib.Tactic.IntervalCases

/-! # Donor cuts for the lower packing wedge -/

@[expose] public section

namespace Erdos361.Certificates.Row24Signed

def x7Wedge12Cell : Cell := ⟨(44609 / 101250), (22313 / 50625), (18 / 77), (-24 / 77), (-3277847 / 17000000), (8991 / 13600), 0⟩

def x7Wedge12D1K1G1C0 : X7Evidence := .floor [(0, (256185 / 119)), (1, (402795 / 187)), (2, 2), (6, 1), (10, (1 / 2))]

def x7Wedge12D1K1G1C1 : X7Evidence := .floor [(0, (222027 / 119)), (1, (349089 / 187)), (2, (3 / 2)), (6, 1), (11, (1 / 2))]

def x7Wedge12D1K1G1C2 : X7Evidence := .floor [(0, (187869 / 119)), (1, (26853 / 17)), (2, 1), (6, 1), (12, (1 / 2))]

def x7Wedge12D1K1G1C3 : X7Evidence := .floor [(0, (153711 / 119)), (1, (241677 / 187)), (2, (1 / 2)), (6, 1), (13, (1 / 2))]

def x7Wedge12D1K1G1C4 : X7Evidence := .floor [(0, (17079 / 17)), (1, (187971 / 187)), (6, 1), (14, (1 / 2))]

def x7Wedge12D1K1G1C5 : X7Evidence := .floor [(0, (68928 / 119)), (1, (758922 / 1309)), (4, (1 / 7)), (6, 1), (15, (3 / 7))]

def x7Wedge12D1K1G1C6 : X7Evidence := .floor [(1, (399935 / 1048509)), (3, (18952000 / 14987511)), (4, (5967365 / 14987511)), (15, (1 / 7)), (16, (2369000 / 14987511))]

def x7Wedge12D1K1G1C7 : X7Evidence := .floor [(1, (30900665 / 84446956)), (3, (1261000 / 1016073)), (4, (17345971 / 36578628)), (16, (1 / 8)), (17, (1261000 / 9144657))]

def x7Wedge12D1K1G1C8 : X7Evidence := .floor [(1, (5045 / 15763)), (3, (136000 / 116073)), (4, (63079 / 116073)), (17, (1 / 9)), (18, (13600 / 116073))]

def x7Wedge12D1K1G1C9 : X7Evidence := .floor [(0, (5 / 11)), (4, (87016 / 111375)), (17, (2084 / 22275)), (18, (391 / 24750))]

def x7Wedge12D1K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge12D1K1G1C0
  | 1 => x7Wedge12D1K1G1C0
  | 2 => x7Wedge12D1K1G1C0
  | 3 => x7Wedge12D1K1G1C1
  | 4 => x7Wedge12D1K1G1C2
  | 5 => x7Wedge12D1K1G1C3
  | 6 => x7Wedge12D1K1G1C4
  | 7 => x7Wedge12D1K1G1C5
  | 8 => x7Wedge12D1K1G1C6
  | 9 => x7Wedge12D1K1G1C7
  | 10 => x7Wedge12D1K1G1C8
  | 11 => x7Wedge12D1K1G1C9
  | _ => .floor []

def x7Wedge12D1K2G1C0 : X7Evidence := .floor [(1, (151875 / 396368)), (2, 1), (4, (167239 / 396368)), (6, (208499 / 396368)), (10, (10315 / 396368))]

def x7Wedge12D1K2G1C1 : X7Evidence := .floor [(0, (133081 / 357)), (1, (209392 / 561)), (2, (5 / 6)), (6, (2 / 3)), (11, (1 / 6))]

def x7Wedge12D1K2G1C2 : X7Evidence := .floor [(0, (5819 / 21)), (1, (9158 / 33)), (2, (2 / 3)), (6, (2 / 3)), (12, (1 / 6))]

def x7Wedge12D1K2G1C3 : X7Evidence := .floor [(0, (64765 / 357)), (1, (101980 / 561)), (2, (1 / 2)), (6, (2 / 3)), (13, (1 / 6))]

def x7Wedge12D1K2G1C4 : X7Evidence := .floor [(0, (30607 / 357)), (1, (48274 / 561)), (2, (1 / 3)), (6, (2 / 3)), (14, (1 / 6))]

def x7Wedge12D1K2G1C5 : X7Evidence := .floor [(1, (2058790 / 21647681)), (3, (7796000 / 9376803)), (4, (1717966 / 15628005)), (14, (7384511 / 93768030)), (15, (2403781 / 46884015))]

def x7Wedge12D1K2G1C6 : X7Evidence := .floor [(0, (3542170 / 21073591)), (3, (43508000 / 100409463)), (4, (10038179 / 33469821)), (14, (6738241 / 200818926)), (15, (475373 / 14344209))]

def x7Wedge12D1K2G1C7 : X7Evidence := .floor [(0, (3542170 / 21073591)), (3, (43508000 / 100409463)), (4, (10038179 / 33469821)), (14, (6738241 / 200818926)), (15, (475373 / 14344209))]

def x7Wedge12D1K2G1 : ℕ → X7Evidence
  | 0 => x7Wedge12D1K2G1C0
  | 1 => x7Wedge12D1K2G1C0
  | 2 => x7Wedge12D1K2G1C0
  | 3 => x7Wedge12D1K2G1C0
  | 4 => x7Wedge12D1K2G1C0
  | 5 => x7Wedge12D1K2G1C1
  | 6 => x7Wedge12D1K2G1C2
  | 7 => x7Wedge12D1K2G1C3
  | 8 => x7Wedge12D1K2G1C4
  | 9 => x7Wedge12D1K2G1C5
  | 10 => x7Wedge12D1K2G1C6
  | 11 => x7Wedge12D1K2G1C7
  | _ => .floor []

def x7Wedge12D1K3G1C0 : X7Evidence := .floor [(1, (33750 / 1213399)), (2, (40565 / 110309)), (4, (29179 / 110309)), (6, (40565 / 110309)), (10, (5693 / 330927))]

def x7Wedge12D1K3G1C1 : X7Evidence := .floor [(1, (33750 / 837661)), (2, (81844 / 228453)), (4, (17793 / 76151)), (6, (29179 / 76151)), (11, (5693 / 228453))]

def x7Wedge12D1K3G1C2 : X7Evidence := .floor [(1, (33750 / 461923)), (2, (1 / 3)), (4, (6407 / 41993)), (6, (17793 / 41993)), (12, (5693 / 125979))]

def x7Wedge12D1K3G1C3 : X7Evidence := .floor [(0, (195 / 2015486)), (3, (9902000 / 14404797)), (4, (1093 / 14404797)), (12, (1800463 / 28809594)), (13, (99965 / 4801599))]

def x7Wedge12D1K3G1C4 : X7Evidence := .floor [(0, (2147245 / 25029576)), (3, (24945500 / 44721963)), (4, (5169037 / 44721963)), (12, (2134676 / 44721963)), (13, (99965 / 14907321))]

def x7Wedge12D1K3G1C5 : X7Evidence := .floor [(0, (2147245 / 25029576)), (3, (24945500 / 44721963)), (4, (5169037 / 44721963)), (12, (2134676 / 44721963)), (13, (99965 / 14907321))]

def x7Wedge12D1K3G1 : ℕ → X7Evidence
  | 0 => x7Wedge12D1K3G1C0
  | 1 => x7Wedge12D1K3G1C0
  | 2 => x7Wedge12D1K3G1C0
  | 3 => x7Wedge12D1K3G1C0
  | 4 => x7Wedge12D1K3G1C0
  | 5 => x7Wedge12D1K3G1C0
  | 6 => x7Wedge12D1K3G1C0
  | 7 => x7Wedge12D1K3G1C1
  | 8 => x7Wedge12D1K3G1C2
  | 9 => x7Wedge12D1K3G1C3
  | 10 => x7Wedge12D1K3G1C4
  | 11 => x7Wedge12D1K3G1C5
  | _ => .floor []

def x7Wedge12D1K4G1C0 : X7Evidence := .floor [(0, (50625 / 332738)), (2, (1173 / 23767)), (4, (8951 / 47534)), (6, (13643 / 47534)), (10, (1173 / 95068))]

def x7Wedge12D1K4G1C1 : X7Evidence := .floor [(0, (1843317 / 19104448)), (3, (263925 / 597014)), (4, (157139 / 2388056)), (6, (157139 / 2388056)), (10, (87975 / 2388056))]

def x7Wedge12D1K4G1C2 : X7Evidence := .floor [(0, (1843317 / 19104448)), (3, (263925 / 597014)), (4, (157139 / 2388056)), (6, (157139 / 2388056)), (10, (87975 / 2388056))]

def x7Wedge12D1K4G1C3 : X7Evidence := .floor [(0, (1843317 / 19104448)), (3, (263925 / 597014)), (4, (157139 / 2388056)), (6, (157139 / 2388056)), (10, (87975 / 2388056))]

def x7Wedge12D1K4G1 : ℕ → X7Evidence
  | 0 => x7Wedge12D1K4G1C0
  | 1 => x7Wedge12D1K4G1C0
  | 2 => x7Wedge12D1K4G1C0
  | 3 => x7Wedge12D1K4G1C0
  | 4 => x7Wedge12D1K4G1C0
  | 5 => x7Wedge12D1K4G1C0
  | 6 => x7Wedge12D1K4G1C0
  | 7 => x7Wedge12D1K4G1C0
  | 8 => x7Wedge12D1K4G1C0
  | 9 => x7Wedge12D1K4G1C1
  | 10 => x7Wedge12D1K4G1C2
  | 11 => x7Wedge12D1K4G1C3
  | _ => .floor []

def x7Wedge12D1K5G1C0 : X7Evidence := .floor [(0, (37369 / 4000)), (1, (862063 / 93500)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge12D1K5G1C1 : X7Evidence := .floor [(0, (37369 / 4000)), (1, (862063 / 93500)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge12D1K5G1 : ℕ → X7Evidence
  | 0 => x7Wedge12D1K5G1C0
  | 1 => x7Wedge12D1K5G1C0
  | 2 => x7Wedge12D1K5G1C0
  | 3 => x7Wedge12D1K5G1C0
  | 4 => x7Wedge12D1K5G1C0
  | 5 => x7Wedge12D1K5G1C0
  | 6 => x7Wedge12D1K5G1C0
  | 7 => x7Wedge12D1K5G1C0
  | 8 => x7Wedge12D1K5G1C0
  | 9 => x7Wedge12D1K5G1C0
  | 10 => x7Wedge12D1K5G1C0
  | 11 => x7Wedge12D1K5G1C1
  | _ => .floor []

def x7Wedge12D2K1G2C0 : X7Evidence := .floor [(0, (265429 / 238)), (1, (208589 / 187)), (2, (1 / 2)), (6, (1 / 2)), (10, (1 / 4))]

def x7Wedge12D2K1G2C1 : X7Evidence := .floor [(0, (231271 / 238)), (1, (181736 / 187)), (2, (1 / 4)), (6, (1 / 2)), (11, (1 / 4))]

def x7Wedge12D2K1G2C2 : X7Evidence := .floor [(0, (28159 / 34)), (1, (154883 / 187)), (6, (1 / 2)), (12, (1 / 4))]

def x7Wedge12D2K1G2C3 : X7Evidence := .floor [(0, (9017 / 17)), (1, (198391 / 374)), (4, (1 / 10)), (6, (1 / 2)), (13, (1 / 5))]

def x7Wedge12D2K1G2C4 : X7Evidence := .floor [(0, (5642 / 17)), (1, (124141 / 374)), (4, (1 / 6)), (6, (1 / 2)), (14, (1 / 6))]

def x7Wedge12D2K1G2C5 : X7Evidence := .floor [(0, (22619 / 119)), (1, (497737 / 2618)), (4, (3 / 14)), (6, (1 / 2)), (15, (1 / 7))]

def x7Wedge12D2K1G2C6 : X7Evidence := .floor [(1, (1326355 / 8388072)), (3, (13889500 / 14987511)), (4, (30029971 / 119900088)), (15, (1 / 14)), (16, (12791489 / 239800176))]

def x7Wedge12D2K1G2C7 : X7Evidence := .floor [(0, (11795 / 170388416)), (3, (1937875 / 2818926)), (4, (33828205 / 101481336)), (16, (1 / 16)), (17, (264206 / 12685167))]

def x7Wedge12D2K1G2C8 : X7Evidence := .floor [(0, (37099 / 299200)), (3, (1 / 2)), (4, (42294037 / 111375000)), (16, (1018463 / 24750000)), (17, (264206 / 13921875))]

def x7Wedge12D2K1G2C9 : X7Evidence := .floor [(0, (37099 / 299200)), (3, (1 / 2)), (4, (42294037 / 111375000)), (16, (1018463 / 24750000)), (17, (264206 / 13921875))]

def x7Wedge12D2K1G2 : ℕ → X7Evidence
  | 0 => x7Wedge12D2K1G2C0
  | 1 => x7Wedge12D2K1G2C0
  | 2 => x7Wedge12D2K1G2C0
  | 3 => x7Wedge12D2K1G2C1
  | 4 => x7Wedge12D2K1G2C2
  | 5 => x7Wedge12D2K1G2C3
  | 6 => x7Wedge12D2K1G2C4
  | 7 => x7Wedge12D2K1G2C5
  | 8 => x7Wedge12D2K1G2C6
  | 9 => x7Wedge12D2K1G2C7
  | 10 => x7Wedge12D2K1G2C8
  | 11 => x7Wedge12D2K1G2C9
  | _ => .floor []

def x7Wedge12D2K1G1C0 : X7Evidence := .floor [(0, (265429 / 238)), (1, (208589 / 187)), (2, (1 / 2)), (6, (1 / 2)), (10, (1 / 4))]

def x7Wedge12D2K1G1C1 : X7Evidence := .floor [(0, (28159 / 34)), (1, (154883 / 187)), (6, (1 / 2)), (11, (1 / 4))]

def x7Wedge12D2K1G1C2 : X7Evidence := .floor [(0, (5642 / 17)), (1, (124141 / 374)), (4, (1 / 6)), (6, (1 / 2)), (12, (1 / 6))]

def x7Wedge12D2K1G1C3 : X7Evidence := .floor [(0, (5693 / 68)), (1, (62657 / 748)), (4, (1 / 4)), (6, (1 / 2)), (13, (1 / 8))]

def x7Wedge12D2K1G1C4 : X7Evidence := .floor [(1, (2059745 / 2143768)), (3, (248500 / 116073)), (4, (217387 / 4642920)), (13, (1 / 16)), (14, (380927 / 2321460))]

def x7Wedge12D2K1G1C5 : X7Evidence := .floor [(0, (37099 / 299200)), (3, (1 / 2)), (4, (42294037 / 111375000)), (13, (2255963 / 44550000)), (14, (132103 / 13921875))]

def x7Wedge12D2K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge12D2K1G1C0
  | 1 => x7Wedge12D2K1G1C0
  | 2 => x7Wedge12D2K1G1C0
  | 3 => x7Wedge12D2K1G1C1
  | 4 => x7Wedge12D2K1G1C1
  | 5 => x7Wedge12D2K1G1C2
  | 6 => x7Wedge12D2K1G1C2
  | 7 => x7Wedge12D2K1G1C3
  | 8 => x7Wedge12D2K1G1C3
  | 9 => x7Wedge12D2K1G1C4
  | 10 => x7Wedge12D2K1G1C4
  | 11 => x7Wedge12D2K1G1C5
  | _ => .floor []

def x7Wedge12D2K2G2C0 : X7Evidence := .floor [(0, (253125 / 1246102)), (4, (306247 / 1246102)), (6, (313285 / 1246102)), (10, (3519 / 2492204))]

def x7Wedge12D2K2G2C1 : X7Evidence := .floor [(0, (331364439 / 1642866016)), (3, (87975 / 51339563)), (4, (50283863 / 205358252)), (6, (51691463 / 205358252)), (11, (87975 / 51339563))]

def x7Wedge12D2K2G2C2 : X7Evidence := .floor [(0, (11714949 / 58725856)), (3, (87975 / 20187013)), (4, (19659163 / 80748052)), (6, (20362963 / 80748052)), (12, (87975 / 40374026))]

def x7Wedge12D2K2G2C3 : X7Evidence := .floor [(0, (184093317 / 941071648)), (3, (263925 / 29408489)), (4, (28352789 / 117633956)), (6, (29760389 / 117633956)), (13, (87975 / 29408489))]

def x7Wedge12D2K2G2C4 : X7Evidence := .floor [(0, (27614439 / 147543616)), (3, (87975 / 4610738)), (4, (4346813 / 18442952)), (6, (4698713 / 18442952)), (14, (87975 / 18442952))]

def x7Wedge12D2K2G2C5 : X7Evidence := .floor [(0, (3314439 / 20485696)), (3, (87975 / 640178)), (4, (587393 / 2560712)), (6, (73859 / 365816)), (14, (17595 / 2560712))]

def x7Wedge12D2K2G2C6 : X7Evidence := .floor [(0, (3314439 / 20485696)), (3, (87975 / 640178)), (4, (587393 / 2560712)), (6, (73859 / 365816)), (14, (17595 / 2560712))]

def x7Wedge12D2K2G2C7 : X7Evidence := .floor [(0, (3314439 / 20485696)), (3, (87975 / 640178)), (4, (587393 / 2560712)), (6, (73859 / 365816)), (14, (17595 / 2560712))]

def x7Wedge12D2K2G2 : ℕ → X7Evidence
  | 0 => x7Wedge12D2K2G2C0
  | 1 => x7Wedge12D2K2G2C0
  | 2 => x7Wedge12D2K2G2C0
  | 3 => x7Wedge12D2K2G2C0
  | 4 => x7Wedge12D2K2G2C0
  | 5 => x7Wedge12D2K2G2C1
  | 6 => x7Wedge12D2K2G2C2
  | 7 => x7Wedge12D2K2G2C3
  | 8 => x7Wedge12D2K2G2C4
  | 9 => x7Wedge12D2K2G2C5
  | 10 => x7Wedge12D2K2G2C6
  | 11 => x7Wedge12D2K2G2C7
  | _ => .floor []

def x7Wedge12D2K2G1C0 : X7Evidence := .floor [(0, (253125 / 1246102)), (4, (306247 / 1246102)), (6, (313285 / 1246102)), (10, (3519 / 2492204))]

def x7Wedge12D2K2G1C1 : X7Evidence := .floor [(0, (11714949 / 58725856)), (3, (87975 / 20187013)), (4, (19659163 / 80748052)), (6, (20362963 / 80748052)), (11, (87975 / 40374026))]

def x7Wedge12D2K2G1C2 : X7Evidence := .floor [(0, (27614439 / 147543616)), (3, (87975 / 4610738)), (4, (4346813 / 18442952)), (6, (4698713 / 18442952)), (12, (87975 / 18442952))]

def x7Wedge12D2K2G1C3 : X7Evidence := .floor [(0, (3314439 / 20485696)), (3, (87975 / 640178)), (4, (587393 / 2560712)), (6, (73859 / 365816)), (12, (17595 / 2560712))]

def x7Wedge12D2K2G1C4 : X7Evidence := .floor [(0, (3314439 / 20485696)), (3, (87975 / 640178)), (4, (587393 / 2560712)), (6, (73859 / 365816)), (12, (17595 / 2560712))]

def x7Wedge12D2K2G1 : ℕ → X7Evidence
  | 0 => x7Wedge12D2K2G1C0
  | 1 => x7Wedge12D2K2G1C0
  | 2 => x7Wedge12D2K2G1C0
  | 3 => x7Wedge12D2K2G1C0
  | 4 => x7Wedge12D2K2G1C0
  | 5 => x7Wedge12D2K2G1C1
  | 6 => x7Wedge12D2K2G1C1
  | 7 => x7Wedge12D2K2G1C2
  | 8 => x7Wedge12D2K2G1C2
  | 9 => x7Wedge12D2K2G1C3
  | 10 => x7Wedge12D2K2G1C3
  | 11 => x7Wedge12D2K2G1C4
  | _ => .floor []

def x7Wedge12D3K1G3C0 : X7Evidence := .floor [(0, (39239 / 51)), (1, (431561 / 561)), (6, (1 / 3)), (10, (1 / 6))]

def x7Wedge12D3K1G3C1 : X7Evidence := .floor [(0, (22364 / 51)), (1, (245936 / 561)), (4, (1 / 9)), (6, (1 / 3)), (11, (1 / 9))]

def x7Wedge12D3K1G3C2 : X7Evidence := .floor [(0, (27853 / 102)), (1, (306247 / 1122)), (4, (1 / 6)), (6, (1 / 3)), (12, (1 / 12))]

def x7Wedge12D3K1G3C3 : X7Evidence := .floor [(0, (8864 / 51)), (1, (97436 / 561)), (4, (1 / 5)), (6, (1 / 3)), (13, (1 / 15))]

def x7Wedge12D3K1G3C4 : X7Evidence := .floor [(0, (5489 / 51)), (1, (60311 / 561)), (4, (2 / 9)), (6, (1 / 3)), (14, (1 / 18))]

def x7Wedge12D3K1G3C5 : X7Evidence := .floor [(0, (21548 / 357)), (1, (236552 / 3927)), (4, (5 / 21)), (6, (1 / 3)), (15, (1 / 21))]

def x7Wedge12D3K1G3C6 : X7Evidence := .floor [(1, (175495 / 2097018)), (3, (12202000 / 14987511)), (4, (6031747 / 29975022)), (15, (1 / 21)), (16, (1105163 / 59950044))]

def x7Wedge12D3K1G3C7 : X7Evidence := .floor [(0, (1033 / 74800)), (3, (2 / 3)), (4, (6846679 / 27843750)), (15, (228517 / 13921875)), (16, (1520503 / 55687500))]

def x7Wedge12D3K1G3C8 : X7Evidence := .floor [(0, (1033 / 74800)), (3, (2 / 3)), (4, (6846679 / 27843750)), (15, (228517 / 13921875)), (16, (1520503 / 55687500))]

def x7Wedge12D3K1G3C9 : X7Evidence := .floor [(0, (1033 / 74800)), (3, (2 / 3)), (4, (6846679 / 27843750)), (15, (228517 / 13921875)), (16, (1520503 / 55687500))]

def x7Wedge12D3K1G3 : ℕ → X7Evidence
  | 0 => x7Wedge12D3K1G3C0
  | 1 => x7Wedge12D3K1G3C0
  | 2 => x7Wedge12D3K1G3C0
  | 3 => x7Wedge12D3K1G3C1
  | 4 => x7Wedge12D3K1G3C2
  | 5 => x7Wedge12D3K1G3C3
  | 6 => x7Wedge12D3K1G3C4
  | 7 => x7Wedge12D3K1G3C5
  | 8 => x7Wedge12D3K1G3C6
  | 9 => x7Wedge12D3K1G3C7
  | 10 => x7Wedge12D3K1G3C8
  | 11 => x7Wedge12D3K1G3C9
  | _ => .floor []

def x7Wedge12D3K1G1C0 : X7Evidence := .floor [(0, (22364 / 51)), (1, (245936 / 561)), (4, (1 / 9)), (6, (1 / 3)), (10, (1 / 9))]

def x7Wedge12D3K1G1C1 : X7Evidence := .floor [(0, (5489 / 51)), (1, (60311 / 561)), (4, (2 / 9)), (6, (1 / 3)), (11, (1 / 18))]

def x7Wedge12D3K1G1C2 : X7Evidence := .floor [(0, (3953 / 40854)), (3, (6800 / 183843)), (4, (415367 / 1654587)), (6, (1 / 3)), (12, (68081 / 1654587))]

def x7Wedge12D3K1G1C3 : X7Evidence := .floor [(0, (272757 / 1321144)), (3, (39100 / 495429)), (4, (1350125 / 4458861)), (6, (32354 / 165143)), (12, (68081 / 4458861))]

def x7Wedge12D3K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge12D3K1G1C0
  | 1 => x7Wedge12D3K1G1C0
  | 2 => x7Wedge12D3K1G1C0
  | 3 => x7Wedge12D3K1G1C0
  | 4 => x7Wedge12D3K1G1C1
  | 5 => x7Wedge12D3K1G1C1
  | 6 => x7Wedge12D3K1G1C1
  | 7 => x7Wedge12D3K1G1C2
  | 8 => x7Wedge12D3K1G1C2
  | 9 => x7Wedge12D3K1G1C2
  | 10 => x7Wedge12D3K1G1C3
  | 11 => x7Wedge12D3K1G1C3
  | _ => .floor []

def x7Wedge12D4K1G4C0 : X7Evidence := .floor [(0, (132997 / 654368)), (3, (9775 / 4969107)), (4, (4930007 / 19876428)), (6, (1 / 4)), (10, (9775 / 9938214))]

def x7Wedge12D4K1G4C1 : X7Evidence := .floor [(0, (6272757 / 31003808)), (3, (9775 / 2906607)), (4, (8641621 / 34879284)), (6, (1 / 4)), (11, (9775 / 8719821))]

def x7Wedge12D4K1G4C2 : X7Evidence := .floor [(0, (1340919 / 6667936)), (3, (9775 / 1875357)), (4, (1855807 / 7501428)), (6, (1 / 4)), (12, (9775 / 7501428))]

def x7Wedge12D4K1G4C3 : X7Evidence := .floor [(0, (296973 / 1489312)), (3, (9775 / 1256607)), (4, (1240967 / 5026428)), (6, (1 / 4)), (13, (1955 / 1256607))]

def x7Wedge12D4K1G4C4 : X7Evidence := .floor [(0, (1772757 / 9003808)), (3, (9775 / 844107)), (4, (2493221 / 10129284)), (6, (1 / 4)), (14, (9775 / 5064642))]

def x7Wedge12D4K1G4C5 : X7Evidence := .floor [(0, (2636433 / 13675552)), (3, (68425 / 3846249)), (4, (3768049 / 15384996)), (6, (1 / 4)), (15, (9775 / 3846249))]

def x7Wedge12D4K1G4C6 : X7Evidence := .floor [(1, (779585 / 16776144)), (3, (11358250 / 14987511)), (4, (42350993 / 239800176)), (15, (1 / 28)), (16, (470467 / 479600352))]

def x7Wedge12D4K1G4C7 : X7Evidence := .floor [(1, (24703 / 598400)), (3, (3 / 4)), (4, (28995781 / 162000000)), (15, (1379219 / 40500000)), (16, (470467 / 324000000))]

def x7Wedge12D4K1G4C8 : X7Evidence := .floor [(1, (24703 / 598400)), (3, (3 / 4)), (4, (28995781 / 162000000)), (15, (1379219 / 40500000)), (16, (470467 / 324000000))]

def x7Wedge12D4K1G4C9 : X7Evidence := .floor [(1, (24703 / 598400)), (3, (3 / 4)), (4, (28995781 / 162000000)), (15, (1379219 / 40500000)), (16, (470467 / 324000000))]

def x7Wedge12D4K1G4 : ℕ → X7Evidence
  | 0 => x7Wedge12D4K1G4C0
  | 1 => x7Wedge12D4K1G4C0
  | 2 => x7Wedge12D4K1G4C0
  | 3 => x7Wedge12D4K1G4C1
  | 4 => x7Wedge12D4K1G4C2
  | 5 => x7Wedge12D4K1G4C3
  | 6 => x7Wedge12D4K1G4C4
  | 7 => x7Wedge12D4K1G4C5
  | 8 => x7Wedge12D4K1G4C6
  | 9 => x7Wedge12D4K1G4C7
  | 10 => x7Wedge12D4K1G4C8
  | 11 => x7Wedge12D4K1G4C9
  | _ => .floor []

def x7Wedge12D4K1G1C0 : X7Evidence := .floor [(0, (1340919 / 6667936)), (3, (9775 / 1875357)), (4, (1855807 / 7501428)), (6, (1 / 4)), (10, (9775 / 7501428))]

def x7Wedge12D4K1G1C1 : X7Evidence := .floor [(0, (6543 / 35392)), (3, (9775 / 328482)), (4, (318707 / 1313928)), (6, (1 / 4)), (11, (9775 / 2627856))]

def x7Wedge12D4K1G1C2 : X7Evidence := .floor [(0, (11968317 / 72045248)), (3, (263925 / 2251414)), (4, (2163439 / 9005656)), (6, (949757 / 4502828)), (11, (87975 / 18011312))]

def x7Wedge12D4K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge12D4K1G1C0
  | 1 => x7Wedge12D4K1G1C0
  | 2 => x7Wedge12D4K1G1C0
  | 3 => x7Wedge12D4K1G1C0
  | 4 => x7Wedge12D4K1G1C0
  | 5 => x7Wedge12D4K1G1C1
  | 6 => x7Wedge12D4K1G1C1
  | 7 => x7Wedge12D4K1G1C1
  | 8 => x7Wedge12D4K1G1C1
  | 9 => x7Wedge12D4K1G1C2
  | 10 => x7Wedge12D4K1G1C2
  | 11 => x7Wedge12D4K1G1C2
  | _ => .floor []

def x7Wedge12D4K1G2C0 : X7Evidence := .floor [(0, (132997 / 654368)), (3, (9775 / 4969107)), (4, (4930007 / 19876428)), (6, (1 / 4)), (10, (9775 / 9938214))]

def x7Wedge12D4K1G2C1 : X7Evidence := .floor [(0, (1340919 / 6667936)), (3, (9775 / 1875357)), (4, (1855807 / 7501428)), (6, (1 / 4)), (11, (9775 / 7501428))]

def x7Wedge12D4K1G2C2 : X7Evidence := .floor [(0, (1772757 / 9003808)), (3, (9775 / 844107)), (4, (2493221 / 10129284)), (6, (1 / 4)), (12, (9775 / 5064642))]

def x7Wedge12D4K1G2C3 : X7Evidence := .floor [(0, (6543 / 35392)), (3, (9775 / 328482)), (4, (318707 / 1313928)), (6, (1 / 4)), (13, (9775 / 2627856))]

def x7Wedge12D4K1G2C4 : X7Evidence := .floor [(0, (11968317 / 72045248)), (3, (263925 / 2251414)), (4, (2163439 / 9005656)), (6, (949757 / 4502828)), (13, (87975 / 18011312))]

def x7Wedge12D4K1G2C5 : X7Evidence := .floor [(0, (11968317 / 72045248)), (3, (263925 / 2251414)), (4, (2163439 / 9005656)), (6, (949757 / 4502828)), (13, (87975 / 18011312))]

def x7Wedge12D4K1G2 : ℕ → X7Evidence
  | 0 => x7Wedge12D4K1G2C0
  | 1 => x7Wedge12D4K1G2C0
  | 2 => x7Wedge12D4K1G2C0
  | 3 => x7Wedge12D4K1G2C1
  | 4 => x7Wedge12D4K1G2C1
  | 5 => x7Wedge12D4K1G2C2
  | 6 => x7Wedge12D4K1G2C2
  | 7 => x7Wedge12D4K1G2C3
  | 8 => x7Wedge12D4K1G2C3
  | 9 => x7Wedge12D4K1G2C4
  | 10 => x7Wedge12D4K1G2C4
  | 11 => x7Wedge12D4K1G2C5
  | _ => .floor []

def x7Wedge12D5K1G5C0 : X7Evidence := .floor [(0, (37369 / 4000)), (1, (862063 / 93500)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge12D5K1G5C1 : X7Evidence := .floor [(0, (37369 / 4000)), (1, (862063 / 93500)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge12D5K1G5C2 : X7Evidence := .floor [(0, (37369 / 4000)), (1, (862063 / 93500)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge12D5K1G5C3 : X7Evidence := .floor [(0, (37369 / 4000)), (1, (862063 / 93500)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge12D5K1G5C4 : X7Evidence := .floor [(0, (37369 / 4000)), (1, (862063 / 93500)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge12D5K1G5C5 : X7Evidence := .floor [(0, (37369 / 4000)), (1, (862063 / 93500)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge12D5K1G5C6 : X7Evidence := .floor [(0, (37369 / 4000)), (1, (862063 / 93500)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge12D5K1G5C7 : X7Evidence := .floor [(0, (37369 / 4000)), (1, (862063 / 93500)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge12D5K1G5C8 : X7Evidence := .floor [(0, (37369 / 4000)), (1, (862063 / 93500)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge12D5K1G5C9 : X7Evidence := .floor [(0, (37369 / 4000)), (1, (862063 / 93500)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge12D5K1G5 : ℕ → X7Evidence
  | 0 => x7Wedge12D5K1G5C0
  | 1 => x7Wedge12D5K1G5C0
  | 2 => x7Wedge12D5K1G5C0
  | 3 => x7Wedge12D5K1G5C1
  | 4 => x7Wedge12D5K1G5C2
  | 5 => x7Wedge12D5K1G5C3
  | 6 => x7Wedge12D5K1G5C4
  | 7 => x7Wedge12D5K1G5C5
  | 8 => x7Wedge12D5K1G5C6
  | 9 => x7Wedge12D5K1G5C7
  | 10 => x7Wedge12D5K1G5C8
  | 11 => x7Wedge12D5K1G5C9
  | _ => .floor []

def x7Wedge12D5K1G1C0 : X7Evidence := .floor [(0, (37369 / 4000)), (1, (862063 / 93500)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge12D5K1G1C1 : X7Evidence := .floor [(0, (37369 / 4000)), (1, (862063 / 93500)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge12D5K1G1C2 : X7Evidence := .floor [(0, (37369 / 4000)), (1, (862063 / 93500)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge12D5K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge12D5K1G1C0
  | 1 => x7Wedge12D5K1G1C0
  | 2 => x7Wedge12D5K1G1C0
  | 3 => x7Wedge12D5K1G1C0
  | 4 => x7Wedge12D5K1G1C0
  | 5 => x7Wedge12D5K1G1C0
  | 6 => x7Wedge12D5K1G1C1
  | 7 => x7Wedge12D5K1G1C1
  | 8 => x7Wedge12D5K1G1C1
  | 9 => x7Wedge12D5K1G1C1
  | 10 => x7Wedge12D5K1G1C1
  | 11 => x7Wedge12D5K1G1C2
  | _ => .floor []

def x7Wedge12Cases : X7Type → ℕ → X7Evidence
  | ⟨1, 1, 0⟩ => x7Wedge12D1K1G1
  | ⟨1, 2, 0⟩ => x7Wedge12D1K2G1
  | ⟨1, 3, 0⟩ => x7Wedge12D1K3G1
  | ⟨1, 4, 0⟩ => x7Wedge12D1K4G1
  | ⟨1, 5, 0⟩ => x7Wedge12D1K5G1
  | ⟨2, 1, 0⟩ => x7Wedge12D2K1G2
  | ⟨2, 1, 1⟩ => x7Wedge12D2K1G1
  | ⟨2, 2, 0⟩ => x7Wedge12D2K2G2
  | ⟨2, 2, 1⟩ => x7Wedge12D2K2G1
  | ⟨3, 1, 0⟩ => x7Wedge12D3K1G3
  | ⟨3, 1, 1⟩ => x7Wedge12D3K1G1
  | ⟨3, 1, 2⟩ => x7Wedge12D3K1G1
  | ⟨4, 1, 0⟩ => x7Wedge12D4K1G4
  | ⟨4, 1, 1⟩ => x7Wedge12D4K1G1
  | ⟨4, 1, 2⟩ => x7Wedge12D4K1G2
  | ⟨4, 1, 3⟩ => x7Wedge12D4K1G1
  | ⟨5, 1, 0⟩ => x7Wedge12D5K1G5
  | ⟨5, 1, 1⟩ => x7Wedge12D5K1G1
  | ⟨5, 1, 2⟩ => x7Wedge12D5K1G1
  | ⟨5, 1, 3⟩ => x7Wedge12D5K1G1
  | ⟨5, 1, 4⟩ => x7Wedge12D5K1G1
  | _ => fun _ => .floor []

theorem x7Wedge12Cases_ok : ∀ ty ∈ x7Types, ∀ q ≤ 11,
    (x7Wedge12Cases ty q).ok x7Wedge12Cell ty q = true := by
  intro ty hty q hq
  simp only [x7Types, List.mem_cons, List.not_mem_nil, or_false] at hty
  rcases hty with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> interval_cases q <;> decide +kernel

def x7Wedge12Strip : X7Strip x7Types := ⟨x7Wedge12Cell, x7Wedge12Cases, x7Wedge12Cases_ok⟩

end Erdos361.Certificates.Row24Signed
