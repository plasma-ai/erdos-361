module

public import Erdos361.Certificates.Row24Signed.X7Checker
import Mathlib.Tactic.IntervalCases

/-! # Donor cuts for the lower packing wedge -/

@[expose] public section

namespace Erdos361.Certificates.Row24Signed

def x7Wedge8Cell : Cell := ⟨(4949 / 11250), (22279 / 50625), (18 / 77), (-24 / 77), (-3277847 / 17000000), (8991 / 13600), 0⟩

def x7Wedge8D1K1G1C0 : X7Evidence := .floor [(0, (2824155 / 1309)), (1, (2825685 / 1309)), (2, 2), (6, 1), (10, (1 / 2))]

def x7Wedge8D1K1G1C1 : X7Evidence := .floor [(0, (2447601 / 1309)), (1, (2448927 / 1309)), (2, (3 / 2)), (6, 1), (11, (1 / 2))]

def x7Wedge8D1K1G1C2 : X7Evidence := .floor [(0, (188277 / 119)), (1, (188379 / 119)), (2, 1), (6, 1), (12, (1 / 2))]

def x7Wedge8D1K1G1C3 : X7Evidence := .floor [(0, (1694493 / 1309)), (1, (1695411 / 1309)), (2, (1 / 2)), (6, 1), (13, (1 / 2))]

def x7Wedge8D1K1G1C4 : X7Evidence := .floor [(0, (188277 / 187)), (1, (188379 / 187)), (6, 1), (14, (1 / 2))]

def x7Wedge8D1K1G1C5 : X7Evidence := .floor [(0, (761064 / 1309)), (1, (761778 / 1309)), (4, (1 / 7)), (6, 1), (15, (3 / 7))]

def x7Wedge8D1K1G1C6 : X7Evidence := .floor [(1, (399935 / 1066121)), (3, (210376000 / 167631849)), (4, (67143035 / 167631849)), (15, (1 / 7)), (16, (26297000 / 167631849))]

def x7Wedge8D1K1G1C7 : X7Evidence := .floor [(1, (30900665 / 87435964)), (3, (14143000 / 11572407)), (4, (199310989 / 416606652)), (16, (1 / 8)), (17, (14143000 / 104151663))]

def x7Wedge8D1K1G1C8 : X7Evidence := .floor [(1, (5045 / 20647)), (3, (1768000 / 1672407)), (4, (947161 / 1672407)), (17, (1 / 9)), (18, (176800 / 1672407))]

def x7Wedge8D1K1G1C9 : X7Evidence := .floor [(0, (5 / 11)), (4, (9676 / 12375)), (17, (224 / 2475)), (18, (51 / 2750))]

def x7Wedge8D1K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge8D1K1G1C0
  | 1 => x7Wedge8D1K1G1C0
  | 2 => x7Wedge8D1K1G1C0
  | 3 => x7Wedge8D1K1G1C1
  | 4 => x7Wedge8D1K1G1C2
  | 5 => x7Wedge8D1K1G1C3
  | 6 => x7Wedge8D1K1G1C4
  | 7 => x7Wedge8D1K1G1C5
  | 8 => x7Wedge8D1K1G1C6
  | 9 => x7Wedge8D1K1G1C7
  | 10 => x7Wedge8D1K1G1C8
  | 11 => x7Wedge8D1K1G1C9
  | _ => .floor []

def x7Wedge8D1K2G1C0 : X7Evidence := .floor [(1, (151875 / 396844)), (2, 1), (4, (167987 / 396844)), (6, (208567 / 396844)), (10, (10145 / 396844))]

def x7Wedge8D1K2G1C1 : X7Evidence := .floor [(0, (1471303 / 3927)), (1, (491052 / 1309)), (2, (5 / 6)), (6, (2 / 3)), (11, (1 / 6))]

def x7Wedge8D1K2G1C2 : X7Evidence := .floor [(0, (64397 / 231)), (1, (21498 / 77)), (2, (2 / 3)), (6, (2 / 3)), (12, (1 / 6))]

def x7Wedge8D1K2G1C3 : X7Evidence := .floor [(0, (718195 / 3927)), (1, (239880 / 1309)), (2, (1 / 2)), (6, (2 / 3)), (13, (1 / 6))]

def x7Wedge8D1K2G1C4 : X7Evidence := .floor [(0, (341641 / 3927)), (1, (114294 / 1309)), (2, (1 / 3)), (6, (2 / 3)), (14, (1 / 6))]

def x7Wedge8D1K2G1C5 : X7Evidence := .floor [(1, (2058790 / 22560989)), (3, (8068000 / 9772407)), (4, (20150194 / 179160795)), (14, (84542849 / 1074964770)), (15, (27158779 / 537482385))]

def x7Wedge8D1K2G1C6 : X7Evidence := .floor [(0, (7084340 / 42167939)), (3, (9676000 / 22324203)), (4, (2234599 / 7441401)), (14, (1453421 / 44648406)), (15, (759391 / 22324203))]

def x7Wedge8D1K2G1C7 : X7Evidence := .floor [(0, (7084340 / 42167939)), (3, (9676000 / 22324203)), (4, (2234599 / 7441401)), (14, (1453421 / 44648406)), (15, (759391 / 22324203))]

def x7Wedge8D1K2G1 : ℕ → X7Evidence
  | 0 => x7Wedge8D1K2G1C0
  | 1 => x7Wedge8D1K2G1C0
  | 2 => x7Wedge8D1K2G1C0
  | 3 => x7Wedge8D1K2G1C0
  | 4 => x7Wedge8D1K2G1C0
  | 5 => x7Wedge8D1K2G1C1
  | 6 => x7Wedge8D1K2G1C2
  | 7 => x7Wedge8D1K2G1C3
  | 8 => x7Wedge8D1K2G1C4
  | 9 => x7Wedge8D1K2G1C5
  | 10 => x7Wedge8D1K2G1C6
  | 11 => x7Wedge8D1K2G1C7
  | _ => .floor []

def x7Wedge8D1K3G1C0 : X7Evidence := .floor [(1, (33750 / 1220267)), (2, (448595 / 1220267)), (4, (323077 / 1220267)), (6, (448595 / 1220267)), (10, (62759 / 3660801))]

def x7Wedge8D1K3G1C1 : X7Evidence := .floor [(1, (33750 / 843713)), (2, (906472 / 2531139)), (4, (197559 / 843713)), (6, (323077 / 843713)), (11, (62759 / 2531139))]

def x7Wedge8D1K3G1C2 : X7Evidence := .floor [(1, (33750 / 467159)), (2, (1 / 3)), (4, (72041 / 467159)), (6, (197559 / 467159)), (12, (62759 / 1401477))]

def x7Wedge8D1K3G1C3 : X7Evidence := .floor [(0, (65 / 715649)), (3, (2344000 / 3409857)), (4, (233 / 3409857)), (12, (426203 / 6819714)), (13, (23665 / 1136619))]

def x7Wedge8D1K3G1C4 : X7Evidence := .floor [(0, (2147245 / 25057252)), (3, (5551000 / 9949203)), (4, (1152797 / 9949203)), (12, (469906 / 9949203)), (13, (23665 / 3316401))]

def x7Wedge8D1K3G1C5 : X7Evidence := .floor [(0, (2147245 / 25057252)), (3, (5551000 / 9949203)), (4, (1152797 / 9949203)), (12, (469906 / 9949203)), (13, (23665 / 3316401))]

def x7Wedge8D1K3G1 : ℕ → X7Evidence
  | 0 => x7Wedge8D1K3G1C0
  | 1 => x7Wedge8D1K3G1C0
  | 2 => x7Wedge8D1K3G1C0
  | 3 => x7Wedge8D1K3G1C0
  | 4 => x7Wedge8D1K3G1C0
  | 5 => x7Wedge8D1K3G1C0
  | 6 => x7Wedge8D1K3G1C0
  | 7 => x7Wedge8D1K3G1C1
  | 8 => x7Wedge8D1K3G1C2
  | 9 => x7Wedge8D1K3G1C3
  | 10 => x7Wedge8D1K3G1C4
  | 11 => x7Wedge8D1K3G1C5
  | _ => .floor []

def x7Wedge8D1K4G1C0 : X7Evidence := .floor [(0, (5625 / 38618)), (2, (1071 / 19309)), (4, (6977 / 38618)), (6, (11261 / 38618)), (10, (1071 / 77236))]

def x7Wedge8D1K4G1C1 : X7Evidence := .floor [(0, (204813 / 2317744)), (3, (68850 / 144859)), (4, (30109 / 579436)), (6, (30109 / 579436)), (10, (11475 / 289718))]

def x7Wedge8D1K4G1C2 : X7Evidence := .floor [(0, (204813 / 2317744)), (3, (68850 / 144859)), (4, (30109 / 579436)), (6, (30109 / 579436)), (10, (11475 / 289718))]

def x7Wedge8D1K4G1C3 : X7Evidence := .floor [(0, (204813 / 2317744)), (3, (68850 / 144859)), (4, (30109 / 579436)), (6, (30109 / 579436)), (10, (11475 / 289718))]

def x7Wedge8D1K4G1 : ℕ → X7Evidence
  | 0 => x7Wedge8D1K4G1C0
  | 1 => x7Wedge8D1K4G1C0
  | 2 => x7Wedge8D1K4G1C0
  | 3 => x7Wedge8D1K4G1C0
  | 4 => x7Wedge8D1K4G1C0
  | 5 => x7Wedge8D1K4G1C0
  | 6 => x7Wedge8D1K4G1C0
  | 7 => x7Wedge8D1K4G1C0
  | 8 => x7Wedge8D1K4G1C0
  | 9 => x7Wedge8D1K4G1C1
  | 10 => x7Wedge8D1K4G1C2
  | 11 => x7Wedge8D1K4G1C3
  | _ => .floor []

def x7Wedge8D1K5G1C0 : X7Evidence := .floor [(0, (6622007 / 748000)), (1, (1632627 / 187000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge8D1K5G1C1 : X7Evidence := .floor [(0, (6622007 / 748000)), (1, (1632627 / 187000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge8D1K5G1 : ℕ → X7Evidence
  | 0 => x7Wedge8D1K5G1C0
  | 1 => x7Wedge8D1K5G1C0
  | 2 => x7Wedge8D1K5G1C0
  | 3 => x7Wedge8D1K5G1C0
  | 4 => x7Wedge8D1K5G1C0
  | 5 => x7Wedge8D1K5G1C0
  | 6 => x7Wedge8D1K5G1C0
  | 7 => x7Wedge8D1K5G1C0
  | 8 => x7Wedge8D1K5G1C0
  | 9 => x7Wedge8D1K5G1C0
  | 10 => x7Wedge8D1K5G1C0
  | 11 => x7Wedge8D1K5G1C1
  | _ => .floor []

def x7Wedge8D2K1G2C0 : X7Evidence := .floor [(0, (2921827 / 2618)), (1, (1461177 / 1309)), (2, (1 / 2)), (6, (1 / 2)), (10, (1 / 4))]

def x7Wedge8D2K1G2C1 : X7Evidence := .floor [(0, (2545273 / 2618)), (1, (1272798 / 1309)), (2, (1 / 4)), (6, (1 / 2)), (11, (1 / 4))]

def x7Wedge8D2K1G2C2 : X7Evidence := .floor [(0, (309817 / 374)), (1, (154917 / 187)), (6, (1 / 2)), (12, (1 / 4))]

def x7Wedge8D2K1G2C3 : X7Evidence := .floor [(0, (99221 / 187)), (1, (198459 / 374)), (4, (1 / 10)), (6, (1 / 2)), (13, (1 / 5))]

def x7Wedge8D2K1G2C4 : X7Evidence := .floor [(0, (62096 / 187)), (1, (124209 / 374)), (4, (1 / 6)), (6, (1 / 2)), (14, (1 / 6))]

def x7Wedge8D2K1G2C5 : X7Evidence := .floor [(0, (249047 / 1309)), (1, (498213 / 2618)), (4, (3 / 14)), (6, (1 / 2)), (15, (1 / 7))]

def x7Wedge8D2K1G2C6 : X7Evidence := .floor [(1, (1326355 / 8528968)), (3, (154688500 / 167631849)), (4, (337202989 / 1341054792)), (15, (1 / 14)), (16, (141745151 / 2682109584))]

def x7Wedge8D2K1G2C7 : X7Evidence := .floor [(0, (11795 / 176366432)), (3, (222875 / 324203)), (4, (7781105 / 23342616)), (16, (1 / 16)), (17, (121547 / 5835654))]

def x7Wedge8D2K1G2C8 : X7Evidence := .floor [(0, (37099 / 299200)), (3, (1 / 2)), (4, (9402797 / 24750000)), (16, (222203 / 5500000)), (17, (121547 / 6187500))]

def x7Wedge8D2K1G2C9 : X7Evidence := .floor [(0, (37099 / 299200)), (3, (1 / 2)), (4, (9402797 / 24750000)), (16, (222203 / 5500000)), (17, (121547 / 6187500))]

def x7Wedge8D2K1G2 : ℕ → X7Evidence
  | 0 => x7Wedge8D2K1G2C0
  | 1 => x7Wedge8D2K1G2C0
  | 2 => x7Wedge8D2K1G2C0
  | 3 => x7Wedge8D2K1G2C1
  | 4 => x7Wedge8D2K1G2C2
  | 5 => x7Wedge8D2K1G2C3
  | 6 => x7Wedge8D2K1G2C4
  | 7 => x7Wedge8D2K1G2C5
  | 8 => x7Wedge8D2K1G2C6
  | 9 => x7Wedge8D2K1G2C7
  | 10 => x7Wedge8D2K1G2C8
  | 11 => x7Wedge8D2K1G2C9
  | _ => .floor []

def x7Wedge8D2K1G1C0 : X7Evidence := .floor [(0, (2921827 / 2618)), (1, (1461177 / 1309)), (2, (1 / 2)), (6, (1 / 2)), (10, (1 / 4))]

def x7Wedge8D2K1G1C1 : X7Evidence := .floor [(0, (309817 / 374)), (1, (154917 / 187)), (6, (1 / 2)), (11, (1 / 4))]

def x7Wedge8D2K1G1C2 : X7Evidence := .floor [(0, (62096 / 187)), (1, (124209 / 374)), (4, (1 / 6)), (6, (1 / 2)), (12, (1 / 6))]

def x7Wedge8D2K1G1C3 : X7Evidence := .floor [(0, (62759 / 748)), (1, (62793 / 748)), (4, (1 / 4)), (6, (1 / 2)), (13, (1 / 8))]

def x7Wedge8D2K1G1C4 : X7Evidence := .floor [(1, (2059745 / 2807992)), (3, (3005500 / 1672407)), (4, (7731733 / 66896280)), (13, (1 / 16)), (14, (4338593 / 33448140))]

def x7Wedge8D2K1G1C5 : X7Evidence := .floor [(0, (37099 / 299200)), (3, (1 / 2)), (4, (9402797 / 24750000)), (13, (497203 / 9900000)), (14, (121547 / 12375000))]

def x7Wedge8D2K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge8D2K1G1C0
  | 1 => x7Wedge8D2K1G1C0
  | 2 => x7Wedge8D2K1G1C0
  | 3 => x7Wedge8D2K1G1C1
  | 4 => x7Wedge8D2K1G1C1
  | 5 => x7Wedge8D2K1G1C2
  | 6 => x7Wedge8D2K1G1C2
  | 7 => x7Wedge8D2K1G1C3
  | 8 => x7Wedge8D2K1G1C3
  | 9 => x7Wedge8D2K1G1C4
  | 10 => x7Wedge8D2K1G1C4
  | 11 => x7Wedge8D2K1G1C5
  | _ => .floor []

def x7Wedge8D2K2G2C0 : X7Evidence := .floor [(0, (28125 / 138622)), (4, (33967 / 138622)), (6, (34885 / 138622)), (10, (459 / 277244))]

def x7Wedge8D2K2G2C1 : X7Evidence := .floor [(0, (36818271 / 182982448)), (3, (22950 / 11436403)), (4, (11161003 / 45745612)), (6, (11528203 / 45745612)), (11, (22950 / 11436403))]

def x7Wedge8D2K2G2C2 : X7Evidence := .floor [(0, (1301661 / 6553168)), (3, (22950 / 4505303)), (4, (4367603 / 18021212)), (6, (4551203 / 18021212)), (12, (11475 / 4505303))]

def x7Wedge8D2K2G2C3 : X7Evidence := .floor [(0, (20454813 / 105356944)), (3, (68850 / 6584809)), (4, (6309409 / 26339236)), (6, (6676609 / 26339236)), (13, (22950 / 6584809))]

def x7Wedge8D2K2G2C4 : X7Evidence := .floor [(0, (3068271 / 16636048)), (3, (22950 / 1039753)), (4, (970903 / 4159012)), (6, (1062703 / 4159012)), (14, (11475 / 2079506))]

def x7Wedge8D2K2G2C5 : X7Evidence := .floor [(0, (368271 / 2358928)), (3, (22950 / 147433)), (4, (133663 / 589732)), (6, (115303 / 589732)), (14, (2295 / 294866))]

def x7Wedge8D2K2G2C6 : X7Evidence := .floor [(0, (368271 / 2358928)), (3, (22950 / 147433)), (4, (133663 / 589732)), (6, (115303 / 589732)), (14, (2295 / 294866))]

def x7Wedge8D2K2G2C7 : X7Evidence := .floor [(0, (368271 / 2358928)), (3, (22950 / 147433)), (4, (133663 / 589732)), (6, (115303 / 589732)), (14, (2295 / 294866))]

def x7Wedge8D2K2G2 : ℕ → X7Evidence
  | 0 => x7Wedge8D2K2G2C0
  | 1 => x7Wedge8D2K2G2C0
  | 2 => x7Wedge8D2K2G2C0
  | 3 => x7Wedge8D2K2G2C0
  | 4 => x7Wedge8D2K2G2C0
  | 5 => x7Wedge8D2K2G2C1
  | 6 => x7Wedge8D2K2G2C2
  | 7 => x7Wedge8D2K2G2C3
  | 8 => x7Wedge8D2K2G2C4
  | 9 => x7Wedge8D2K2G2C5
  | 10 => x7Wedge8D2K2G2C6
  | 11 => x7Wedge8D2K2G2C7
  | _ => .floor []

def x7Wedge8D2K2G1C0 : X7Evidence := .floor [(0, (28125 / 138622)), (4, (33967 / 138622)), (6, (34885 / 138622)), (10, (459 / 277244))]

def x7Wedge8D2K2G1C1 : X7Evidence := .floor [(0, (1301661 / 6553168)), (3, (22950 / 4505303)), (4, (4367603 / 18021212)), (6, (4551203 / 18021212)), (11, (11475 / 4505303))]

def x7Wedge8D2K2G1C2 : X7Evidence := .floor [(0, (3068271 / 16636048)), (3, (22950 / 1039753)), (4, (970903 / 4159012)), (6, (1062703 / 4159012)), (12, (11475 / 2079506))]

def x7Wedge8D2K2G1C3 : X7Evidence := .floor [(0, (368271 / 2358928)), (3, (22950 / 147433)), (4, (133663 / 589732)), (6, (115303 / 589732)), (12, (2295 / 294866))]

def x7Wedge8D2K2G1C4 : X7Evidence := .floor [(0, (368271 / 2358928)), (3, (22950 / 147433)), (4, (133663 / 589732)), (6, (115303 / 589732)), (12, (2295 / 294866))]

def x7Wedge8D2K2G1 : ℕ → X7Evidence
  | 0 => x7Wedge8D2K2G1C0
  | 1 => x7Wedge8D2K2G1C0
  | 2 => x7Wedge8D2K2G1C0
  | 3 => x7Wedge8D2K2G1C0
  | 4 => x7Wedge8D2K2G1C0
  | 5 => x7Wedge8D2K2G1C1
  | 6 => x7Wedge8D2K2G1C1
  | 7 => x7Wedge8D2K2G1C2
  | 8 => x7Wedge8D2K2G1C2
  | 9 => x7Wedge8D2K2G1C3
  | 10 => x7Wedge8D2K2G1C3
  | 11 => x7Wedge8D2K2G1C4
  | _ => .floor []

def x7Wedge8D3K1G3C0 : X7Evidence := .floor [(0, (431357 / 561)), (1, (143763 / 187)), (6, (1 / 3)), (10, (1 / 6))]

def x7Wedge8D3K1G3C1 : X7Evidence := .floor [(0, (245732 / 561)), (1, (81888 / 187)), (4, (1 / 9)), (6, (1 / 3)), (11, (1 / 9))]

def x7Wedge8D3K1G3C2 : X7Evidence := .floor [(0, (305839 / 1122)), (1, (101901 / 374)), (4, (1 / 6)), (6, (1 / 3)), (12, (1 / 12))]

def x7Wedge8D3K1G3C3 : X7Evidence := .floor [(0, (97232 / 561)), (1, (32388 / 187)), (4, (1 / 5)), (6, (1 / 3)), (13, (1 / 15))]

def x7Wedge8D3K1G3C4 : X7Evidence := .floor [(0, (60107 / 561)), (1, (20013 / 187)), (4, (2 / 9)), (6, (1 / 3)), (14, (1 / 18))]

def x7Wedge8D3K1G3C5 : X7Evidence := .floor [(0, (235124 / 3927)), (1, (78216 / 1309)), (4, (5 / 21)), (6, (1 / 3)), (15, (1 / 21))]

def x7Wedge8D3K1G3C6 : X7Evidence := .floor [(1, (175495 / 2132242)), (3, (136126000 / 167631849)), (4, (67638973 / 335263698)), (15, (1 / 21)), (16, (12185717 / 670527396))]

def x7Wedge8D3K1G3C7 : X7Evidence := .floor [(0, (1033 / 74800)), (3, (2 / 3)), (4, (1521599 / 6187500)), (15, (25276 / 1546875)), (16, (338693 / 12375000))]

def x7Wedge8D3K1G3C8 : X7Evidence := .floor [(0, (1033 / 74800)), (3, (2 / 3)), (4, (1521599 / 6187500)), (15, (25276 / 1546875)), (16, (338693 / 12375000))]

def x7Wedge8D3K1G3C9 : X7Evidence := .floor [(0, (1033 / 74800)), (3, (2 / 3)), (4, (1521599 / 6187500)), (15, (25276 / 1546875)), (16, (338693 / 12375000))]

def x7Wedge8D3K1G3 : ℕ → X7Evidence
  | 0 => x7Wedge8D3K1G3C0
  | 1 => x7Wedge8D3K1G3C0
  | 2 => x7Wedge8D3K1G3C0
  | 3 => x7Wedge8D3K1G3C1
  | 4 => x7Wedge8D3K1G3C2
  | 5 => x7Wedge8D3K1G3C3
  | 6 => x7Wedge8D3K1G3C4
  | 7 => x7Wedge8D3K1G3C5
  | 8 => x7Wedge8D3K1G3C6
  | 9 => x7Wedge8D3K1G3C7
  | 10 => x7Wedge8D3K1G3C8
  | 11 => x7Wedge8D3K1G3C9
  | _ => .floor []

def x7Wedge8D3K1G1C0 : X7Evidence := .floor [(0, (245732 / 561)), (1, (81888 / 187)), (4, (1 / 9)), (6, (1 / 3)), (10, (1 / 9))]

def x7Wedge8D3K1G1C1 : X7Evidence := .floor [(0, (60107 / 561)), (1, (20013 / 187)), (4, (2 / 9)), (6, (1 / 3)), (11, (1 / 18))]

def x7Wedge8D3K1G1C2 : X7Evidence := .floor [(0, (90919 / 972609)), (3, (13600 / 324203)), (4, (2187821 / 8753481)), (6, (1 / 3)), (12, (365003 / 8753481))]

def x7Wedge8D3K1G1C3 : X7Evidence := .floor [(0, (2091137 / 10324908)), (3, (78200 / 860409)), (4, (7013675 / 23231043)), (6, (495406 / 2581227)), (12, (365003 / 23231043))]

def x7Wedge8D3K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge8D3K1G1C0
  | 1 => x7Wedge8D3K1G1C0
  | 2 => x7Wedge8D3K1G1C0
  | 3 => x7Wedge8D3K1G1C0
  | 4 => x7Wedge8D3K1G1C1
  | 5 => x7Wedge8D3K1G1C1
  | 6 => x7Wedge8D3K1G1C1
  | 7 => x7Wedge8D3K1G1C2
  | 8 => x7Wedge8D3K1G1C2
  | 9 => x7Wedge8D3K1G1C2
  | 10 => x7Wedge8D3K1G1C3
  | 11 => x7Wedge8D3K1G1C3
  | _ => .floor []

def x7Wedge8D4K1G4C0 : X7Evidence := .floor [(0, (1196973 / 5895824)), (3, (850 / 368489)), (4, (365089 / 1473956)), (6, (1 / 4)), (10, (425 / 368489))]

def x7Wedge8D4K1G4C1 : X7Evidence := .floor [(0, (6272757 / 31062416)), (3, (7650 / 1941401)), (4, (1921001 / 7765604)), (6, (1 / 4)), (11, (2550 / 1941401))]

def x7Wedge8D4K1G4C2 : X7Evidence := .floor [(0, (1340919 / 6687472)), (3, (2550 / 417967)), (4, (412867 / 1671868)), (6, (1 / 4)), (12, (1275 / 835934))]

def x7Wedge8D4K1G4C3 : X7Evidence := .floor [(0, (98991 / 498608)), (3, (850 / 93489)), (4, (92129 / 373956)), (6, (1 / 4)), (13, (170 / 93489))]

def x7Wedge8D4K1G4C4 : X7Evidence := .floor [(0, (1772757 / 9062416)), (3, (7650 / 566401)), (4, (556201 / 2265604)), (6, (1 / 4)), (14, (1275 / 566401))]

def x7Wedge8D4K1G4C5 : X7Evidence := .floor [(0, (2636433 / 13812304)), (3, (17850 / 863269)), (4, (842869 / 3453076)), (6, (1 / 4)), (15, (2550 / 863269))]

def x7Wedge8D4K1G4C6 : X7Evidence := .floor [(1, (779585 / 17057936)), (3, (126844750 / 167631849)), (4, (474464687 / 2682109584)), (15, (1 / 28)), (16, (4483453 / 5364219168))]

def x7Wedge8D4K1G4C7 : X7Evidence := .floor [(1, (24703 / 598400)), (3, (3 / 4)), (4, (318854779 / 1782000000)), (15, (15270221 / 445500000)), (16, (4483453 / 3564000000))]

def x7Wedge8D4K1G4C8 : X7Evidence := .floor [(1, (24703 / 598400)), (3, (3 / 4)), (4, (318854779 / 1782000000)), (15, (15270221 / 445500000)), (16, (4483453 / 3564000000))]

def x7Wedge8D4K1G4C9 : X7Evidence := .floor [(1, (24703 / 598400)), (3, (3 / 4)), (4, (318854779 / 1782000000)), (15, (15270221 / 445500000)), (16, (4483453 / 3564000000))]

def x7Wedge8D4K1G4 : ℕ → X7Evidence
  | 0 => x7Wedge8D4K1G4C0
  | 1 => x7Wedge8D4K1G4C0
  | 2 => x7Wedge8D4K1G4C0
  | 3 => x7Wedge8D4K1G4C1
  | 4 => x7Wedge8D4K1G4C2
  | 5 => x7Wedge8D4K1G4C3
  | 6 => x7Wedge8D4K1G4C4
  | 7 => x7Wedge8D4K1G4C5
  | 8 => x7Wedge8D4K1G4C6
  | 9 => x7Wedge8D4K1G4C7
  | 10 => x7Wedge8D4K1G4C8
  | 11 => x7Wedge8D4K1G4C9
  | _ => .floor []

def x7Wedge8D4K1G1C0 : X7Evidence := .floor [(0, (1340919 / 6687472)), (3, (2550 / 417967)), (4, (412867 / 1671868)), (6, (1 / 4)), (10, (1275 / 835934))]

def x7Wedge8D4K1G1C1 : X7Evidence := .floor [(0, (6543 / 35984)), (3, (850 / 24739)), (4, (23889 / 98956)), (6, (1 / 4)), (11, (425 / 98956))]

def x7Wedge8D4K1G1C2 : X7Evidence := .floor [(0, (1329813 / 8266544)), (3, (68850 / 516659)), (4, (493709 / 2066636)), (6, (424859 / 2066636)), (11, (11475 / 2066636))]

def x7Wedge8D4K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge8D4K1G1C0
  | 1 => x7Wedge8D4K1G1C0
  | 2 => x7Wedge8D4K1G1C0
  | 3 => x7Wedge8D4K1G1C0
  | 4 => x7Wedge8D4K1G1C0
  | 5 => x7Wedge8D4K1G1C1
  | 6 => x7Wedge8D4K1G1C1
  | 7 => x7Wedge8D4K1G1C1
  | 8 => x7Wedge8D4K1G1C1
  | 9 => x7Wedge8D4K1G1C2
  | 10 => x7Wedge8D4K1G1C2
  | 11 => x7Wedge8D4K1G1C2
  | _ => .floor []

def x7Wedge8D4K1G2C0 : X7Evidence := .floor [(0, (1196973 / 5895824)), (3, (850 / 368489)), (4, (365089 / 1473956)), (6, (1 / 4)), (10, (425 / 368489))]

def x7Wedge8D4K1G2C1 : X7Evidence := .floor [(0, (1340919 / 6687472)), (3, (2550 / 417967)), (4, (412867 / 1671868)), (6, (1 / 4)), (11, (1275 / 835934))]

def x7Wedge8D4K1G2C2 : X7Evidence := .floor [(0, (1772757 / 9062416)), (3, (7650 / 566401)), (4, (556201 / 2265604)), (6, (1 / 4)), (12, (1275 / 566401))]

def x7Wedge8D4K1G2C3 : X7Evidence := .floor [(0, (6543 / 35984)), (3, (850 / 24739)), (4, (23889 / 98956)), (6, (1 / 4)), (13, (425 / 98956))]

def x7Wedge8D4K1G2C4 : X7Evidence := .floor [(0, (1329813 / 8266544)), (3, (68850 / 516659)), (4, (493709 / 2066636)), (6, (424859 / 2066636)), (13, (11475 / 2066636))]

def x7Wedge8D4K1G2C5 : X7Evidence := .floor [(0, (1329813 / 8266544)), (3, (68850 / 516659)), (4, (493709 / 2066636)), (6, (424859 / 2066636)), (13, (11475 / 2066636))]

def x7Wedge8D4K1G2 : ℕ → X7Evidence
  | 0 => x7Wedge8D4K1G2C0
  | 1 => x7Wedge8D4K1G2C0
  | 2 => x7Wedge8D4K1G2C0
  | 3 => x7Wedge8D4K1G2C1
  | 4 => x7Wedge8D4K1G2C1
  | 5 => x7Wedge8D4K1G2C2
  | 6 => x7Wedge8D4K1G2C2
  | 7 => x7Wedge8D4K1G2C3
  | 8 => x7Wedge8D4K1G2C3
  | 9 => x7Wedge8D4K1G2C4
  | 10 => x7Wedge8D4K1G2C4
  | 11 => x7Wedge8D4K1G2C5
  | _ => .floor []

def x7Wedge8D5K1G5C0 : X7Evidence := .floor [(0, (6622007 / 748000)), (1, (1632627 / 187000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge8D5K1G5C1 : X7Evidence := .floor [(0, (6622007 / 748000)), (1, (1632627 / 187000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge8D5K1G5C2 : X7Evidence := .floor [(0, (6622007 / 748000)), (1, (1632627 / 187000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge8D5K1G5C3 : X7Evidence := .floor [(0, (6622007 / 748000)), (1, (1632627 / 187000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge8D5K1G5C4 : X7Evidence := .floor [(0, (6622007 / 748000)), (1, (1632627 / 187000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge8D5K1G5C5 : X7Evidence := .floor [(0, (6622007 / 748000)), (1, (1632627 / 187000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge8D5K1G5C6 : X7Evidence := .floor [(0, (6622007 / 748000)), (1, (1632627 / 187000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge8D5K1G5C7 : X7Evidence := .floor [(0, (6622007 / 748000)), (1, (1632627 / 187000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge8D5K1G5C8 : X7Evidence := .floor [(0, (6622007 / 748000)), (1, (1632627 / 187000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge8D5K1G5C9 : X7Evidence := .floor [(0, (6622007 / 748000)), (1, (1632627 / 187000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge8D5K1G5 : ℕ → X7Evidence
  | 0 => x7Wedge8D5K1G5C0
  | 1 => x7Wedge8D5K1G5C0
  | 2 => x7Wedge8D5K1G5C0
  | 3 => x7Wedge8D5K1G5C1
  | 4 => x7Wedge8D5K1G5C2
  | 5 => x7Wedge8D5K1G5C3
  | 6 => x7Wedge8D5K1G5C4
  | 7 => x7Wedge8D5K1G5C5
  | 8 => x7Wedge8D5K1G5C6
  | 9 => x7Wedge8D5K1G5C7
  | 10 => x7Wedge8D5K1G5C8
  | 11 => x7Wedge8D5K1G5C9
  | _ => .floor []

def x7Wedge8D5K1G1C0 : X7Evidence := .floor [(0, (6622007 / 748000)), (1, (1632627 / 187000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge8D5K1G1C1 : X7Evidence := .floor [(0, (6622007 / 748000)), (1, (1632627 / 187000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge8D5K1G1C2 : X7Evidence := .floor [(0, (6622007 / 748000)), (1, (1632627 / 187000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge8D5K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge8D5K1G1C0
  | 1 => x7Wedge8D5K1G1C0
  | 2 => x7Wedge8D5K1G1C0
  | 3 => x7Wedge8D5K1G1C0
  | 4 => x7Wedge8D5K1G1C0
  | 5 => x7Wedge8D5K1G1C0
  | 6 => x7Wedge8D5K1G1C1
  | 7 => x7Wedge8D5K1G1C1
  | 8 => x7Wedge8D5K1G1C1
  | 9 => x7Wedge8D5K1G1C1
  | 10 => x7Wedge8D5K1G1C1
  | 11 => x7Wedge8D5K1G1C2
  | _ => .floor []

def x7Wedge8Cases : X7Type → ℕ → X7Evidence
  | ⟨1, 1, 0⟩ => x7Wedge8D1K1G1
  | ⟨1, 2, 0⟩ => x7Wedge8D1K2G1
  | ⟨1, 3, 0⟩ => x7Wedge8D1K3G1
  | ⟨1, 4, 0⟩ => x7Wedge8D1K4G1
  | ⟨1, 5, 0⟩ => x7Wedge8D1K5G1
  | ⟨2, 1, 0⟩ => x7Wedge8D2K1G2
  | ⟨2, 1, 1⟩ => x7Wedge8D2K1G1
  | ⟨2, 2, 0⟩ => x7Wedge8D2K2G2
  | ⟨2, 2, 1⟩ => x7Wedge8D2K2G1
  | ⟨3, 1, 0⟩ => x7Wedge8D3K1G3
  | ⟨3, 1, 1⟩ => x7Wedge8D3K1G1
  | ⟨3, 1, 2⟩ => x7Wedge8D3K1G1
  | ⟨4, 1, 0⟩ => x7Wedge8D4K1G4
  | ⟨4, 1, 1⟩ => x7Wedge8D4K1G1
  | ⟨4, 1, 2⟩ => x7Wedge8D4K1G2
  | ⟨4, 1, 3⟩ => x7Wedge8D4K1G1
  | ⟨5, 1, 0⟩ => x7Wedge8D5K1G5
  | ⟨5, 1, 1⟩ => x7Wedge8D5K1G1
  | ⟨5, 1, 2⟩ => x7Wedge8D5K1G1
  | ⟨5, 1, 3⟩ => x7Wedge8D5K1G1
  | ⟨5, 1, 4⟩ => x7Wedge8D5K1G1
  | _ => fun _ => .floor []

theorem x7Wedge8Cases_ok : ∀ ty ∈ x7Types, ∀ q ≤ 11,
    (x7Wedge8Cases ty q).ok x7Wedge8Cell ty q = true := by
  intro ty hty q hq
  simp only [x7Types, List.mem_cons, List.not_mem_nil, or_false] at hty
  rcases hty with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> interval_cases q <;> decide +kernel

def x7Wedge8Strip : X7Strip x7Types := ⟨x7Wedge8Cell, x7Wedge8Cases, x7Wedge8Cases_ok⟩

end Erdos361.Certificates.Row24Signed
