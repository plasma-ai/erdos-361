module

public import Erdos361.Certificates.Row24Signed.X7Checker
import Mathlib.Tactic.IntervalCases

/-! # Donor cuts for the lower packing wedge -/

@[expose] public section

namespace Erdos361.Certificates.Row24Signed

def x7Wedge9Cell : Cell := ⟨(22279 / 50625), (1783 / 4050), (18 / 77), (-24 / 77), (-3277847 / 17000000), (8991 / 13600), 0⟩

def x7Wedge9D1K1G1C0 : X7Evidence := .floor [(0, (2822625 / 1309)), (1, (2824155 / 1309)), (2, 2), (6, 1), (10, (1 / 2))]

def x7Wedge9D1K1G1C1 : X7Evidence := .floor [(0, (2446275 / 1309)), (1, (2447601 / 1309)), (2, (3 / 2)), (6, 1), (11, (1 / 2))]

def x7Wedge9D1K1G1C2 : X7Evidence := .floor [(0, (188175 / 119)), (1, (188277 / 119)), (2, 1), (6, 1), (12, (1 / 2))]

def x7Wedge9D1K1G1C3 : X7Evidence := .floor [(0, (1693575 / 1309)), (1, (1694493 / 1309)), (2, (1 / 2)), (6, 1), (13, (1 / 2))]

def x7Wedge9D1K1G1C4 : X7Evidence := .floor [(0, (188175 / 187)), (1, (188277 / 187)), (6, 1), (14, (1 / 2))]

def x7Wedge9D1K1G1C5 : X7Evidence := .floor [(0, (760350 / 1309)), (1, (761064 / 1309)), (4, (1 / 7)), (6, 1), (15, (3 / 7))]

def x7Wedge9D1K1G1C6 : X7Evidence := .floor [(1, (399935 / 1061718)), (3, (104950000 / 83469771)), (4, (33383765 / 83469771)), (15, (1 / 7)), (16, (13118750 / 83469771))]

def x7Wedge9D1K1G1C7 : X7Evidence := .floor [(1, (30900665 / 86688712)), (3, (7037500 / 5736753)), (4, (98592331 / 206523108)), (16, (1 / 8)), (17, (7037500 / 51630777))]

def x7Wedge9D1K1G1C8 : X7Evidence := .floor [(1, (5045 / 19426)), (3, (850000 / 786753)), (4, (441919 / 786753)), (17, (1 / 9)), (18, (85000 / 786753))]

def x7Wedge9D1K1G1C9 : X7Evidence := .floor [(0, (5 / 11)), (4, (87067 / 111375)), (17, (2033 / 22275)), (18, (221 / 12375))]

def x7Wedge9D1K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge9D1K1G1C0
  | 1 => x7Wedge9D1K1G1C0
  | 2 => x7Wedge9D1K1G1C0
  | 3 => x7Wedge9D1K1G1C1
  | 4 => x7Wedge9D1K1G1C2
  | 5 => x7Wedge9D1K1G1C3
  | 6 => x7Wedge9D1K1G1C4
  | 7 => x7Wedge9D1K1G1C5
  | 8 => x7Wedge9D1K1G1C6
  | 9 => x7Wedge9D1K1G1C7
  | 10 => x7Wedge9D1K1G1C8
  | 11 => x7Wedge9D1K1G1C9
  | _ => .floor []

def x7Wedge9D1K2G1C0 : X7Evidence := .floor [(1, (6075 / 15869)), (2, 1), (4, (6712 / 15869)), (6, (8342 / 15869)), (10, (815 / 31738))]

def x7Wedge9D1K2G1C1 : X7Evidence := .floor [(0, (1469450 / 3927)), (1, (1471303 / 3927)), (2, (5 / 6)), (6, (2 / 3)), (11, (1 / 6))]

def x7Wedge9D1K2G1C2 : X7Evidence := .floor [(0, (64300 / 231)), (1, (64397 / 231)), (2, (2 / 3)), (6, (2 / 3)), (12, (1 / 6))]

def x7Wedge9D1K2G1C3 : X7Evidence := .floor [(0, (716750 / 3927)), (1, (718195 / 3927)), (2, (1 / 2)), (6, (2 / 3)), (13, (1 / 6))]

def x7Wedge9D1K2G1C4 : X7Evidence := .floor [(0, (340400 / 3927)), (1, (341641 / 3927)), (2, (1 / 3)), (6, (2 / 3)), (14, (1 / 6))]

def x7Wedge9D1K2G1C5 : X7Evidence := .floor [(1, (1029395 / 11166331)), (3, (4000000 / 4836753)), (4, (9918526 / 88673805)), (14, (41857271 / 532042830)), (15, (13489741 / 266021415))]

def x7Wedge9D1K2G1C6 : X7Evidence := .floor [(0, (28337360 / 168650999)), (3, (348268000 / 803572407)), (4, (80410531 / 267857469)), (14, (52718849 / 1607144814)), (15, (27158779 / 803572407))]

def x7Wedge9D1K2G1C7 : X7Evidence := .floor [(0, (28337360 / 168650999)), (3, (348268000 / 803572407)), (4, (80410531 / 267857469)), (14, (52718849 / 1607144814)), (15, (27158779 / 803572407))]

def x7Wedge9D1K2G1 : ℕ → X7Evidence
  | 0 => x7Wedge9D1K2G1C0
  | 1 => x7Wedge9D1K2G1C0
  | 2 => x7Wedge9D1K2G1C0
  | 3 => x7Wedge9D1K2G1C0
  | 4 => x7Wedge9D1K2G1C0
  | 5 => x7Wedge9D1K2G1C1
  | 6 => x7Wedge9D1K2G1C2
  | 7 => x7Wedge9D1K2G1C3
  | 8 => x7Wedge9D1K2G1C4
  | 9 => x7Wedge9D1K2G1C5
  | 10 => x7Wedge9D1K2G1C6
  | 11 => x7Wedge9D1K2G1C7
  | _ => .floor []

def x7Wedge9D1K3G1C0 : X7Evidence := .floor [(1, (675 / 24371)), (2, (8960 / 24371)), (4, (6451 / 24371)), (6, (8960 / 24371)), (10, (2509 / 146226))]

def x7Wedge9D1K3G1C1 : X7Evidence := .floor [(1, (675 / 16844)), (2, (36197 / 101064)), (4, (1971 / 8422)), (6, (6451 / 16844)), (11, (2509 / 101064))]

def x7Wedge9D1K3G1C2 : X7Evidence := .floor [(1, (675 / 9317)), (2, (1 / 3)), (4, (1433 / 9317)), (6, (3942 / 9317)), (12, (2509 / 55902))]

def x7Wedge9D1K3G1C3 : X7Evidence := .floor [(0, (780 / 8456327)), (3, (83092000 / 120875733)), (4, (8477 / 120875733)), (12, (15108407 / 241751466)), (13, (838885 / 40291911))]

def x7Wedge9D1K3G1C4 : X7Evidence := .floor [(0, (2147245 / 25050333)), (3, (199768000 / 358072407)), (4, (41463593 / 358072407)), (12, (2422402 / 51153201)), (13, (838885 / 119357469))]

def x7Wedge9D1K3G1C5 : X7Evidence := .floor [(0, (2147245 / 25050333)), (3, (199768000 / 358072407)), (4, (41463593 / 358072407)), (12, (2422402 / 51153201)), (13, (838885 / 119357469))]

def x7Wedge9D1K3G1 : ℕ → X7Evidence
  | 0 => x7Wedge9D1K3G1C0
  | 1 => x7Wedge9D1K3G1C0
  | 2 => x7Wedge9D1K3G1C0
  | 3 => x7Wedge9D1K3G1C0
  | 4 => x7Wedge9D1K3G1C0
  | 5 => x7Wedge9D1K3G1C0
  | 6 => x7Wedge9D1K3G1C0
  | 7 => x7Wedge9D1K3G1C1
  | 8 => x7Wedge9D1K3G1C2
  | 9 => x7Wedge9D1K3G1C3
  | 10 => x7Wedge9D1K3G1C4
  | 11 => x7Wedge9D1K3G1C5
  | _ => .floor []

def x7Wedge9D1K4G1C0 : X7Evidence := .floor [(0, (50625 / 343856)), (2, (4641 / 85964)), (4, (62759 / 343856)), (6, (99887 / 343856)), (10, (4641 / 343856))]

def x7Wedge9D1K4G1C1 : X7Evidence := .floor [(0, (1843317 / 20420884)), (3, (2386800 / 5105221)), (4, (1127221 / 20420884)), (6, (1127221 / 20420884)), (10, (198900 / 5105221))]

def x7Wedge9D1K4G1C2 : X7Evidence := .floor [(0, (1843317 / 20420884)), (3, (2386800 / 5105221)), (4, (1127221 / 20420884)), (6, (1127221 / 20420884)), (10, (198900 / 5105221))]

def x7Wedge9D1K4G1C3 : X7Evidence := .floor [(0, (1843317 / 20420884)), (3, (2386800 / 5105221)), (4, (1127221 / 20420884)), (6, (1127221 / 20420884)), (10, (198900 / 5105221))]

def x7Wedge9D1K4G1 : ℕ → X7Evidence
  | 0 => x7Wedge9D1K4G1C0
  | 1 => x7Wedge9D1K4G1C0
  | 2 => x7Wedge9D1K4G1C0
  | 3 => x7Wedge9D1K4G1C0
  | 4 => x7Wedge9D1K4G1C0
  | 5 => x7Wedge9D1K4G1C0
  | 6 => x7Wedge9D1K4G1C0
  | 7 => x7Wedge9D1K4G1C0
  | 8 => x7Wedge9D1K4G1C0
  | 9 => x7Wedge9D1K4G1C1
  | 10 => x7Wedge9D1K4G1C2
  | 11 => x7Wedge9D1K4G1C3
  | _ => .floor []

def x7Wedge9D1K5G1C0 : X7Evidence := .floor [(0, (3356753 / 374000)), (1, (6622007 / 748000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge9D1K5G1C1 : X7Evidence := .floor [(0, (3356753 / 374000)), (1, (6622007 / 748000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge9D1K5G1 : ℕ → X7Evidence
  | 0 => x7Wedge9D1K5G1C0
  | 1 => x7Wedge9D1K5G1C0
  | 2 => x7Wedge9D1K5G1C0
  | 3 => x7Wedge9D1K5G1C0
  | 4 => x7Wedge9D1K5G1C0
  | 5 => x7Wedge9D1K5G1C0
  | 6 => x7Wedge9D1K5G1C0
  | 7 => x7Wedge9D1K5G1C0
  | 8 => x7Wedge9D1K5G1C0
  | 9 => x7Wedge9D1K5G1C0
  | 10 => x7Wedge9D1K5G1C0
  | 11 => x7Wedge9D1K5G1C1
  | _ => .floor []

def x7Wedge9D2K1G2C0 : X7Evidence := .floor [(0, (1460650 / 1309)), (1, (2921827 / 2618)), (2, (1 / 2)), (6, (1 / 2)), (10, (1 / 4))]

def x7Wedge9D2K1G2C1 : X7Evidence := .floor [(0, (1272475 / 1309)), (1, (2545273 / 2618)), (2, (1 / 4)), (6, (1 / 2)), (11, (1 / 4))]

def x7Wedge9D2K1G2C2 : X7Evidence := .floor [(0, (154900 / 187)), (1, (309817 / 374)), (6, (1 / 2)), (12, (1 / 4))]

def x7Wedge9D2K1G2C3 : X7Evidence := .floor [(0, (198425 / 374)), (1, (99221 / 187)), (4, (1 / 10)), (6, (1 / 2)), (13, (1 / 5))]

def x7Wedge9D2K1G2C4 : X7Evidence := .floor [(0, (124175 / 374)), (1, (62096 / 187)), (4, (1 / 6)), (6, (1 / 2)), (14, (1 / 6))]

def x7Wedge9D2K1G2C5 : X7Evidence := .floor [(0, (497975 / 2618)), (1, (249047 / 1309)), (4, (3 / 14)), (6, (1 / 2)), (15, (1 / 7))]

def x7Wedge9D2K1G2C6 : X7Evidence := .floor [(1, (1326355 / 8493744)), (3, (77106250 / 83469771)), (4, (167742331 / 667758168)), (15, (1 / 14)), (16, (70742729 / 1335516336))]

def x7Wedge9D2K1G2C7 : X7Evidence := .floor [(0, (1685 / 24981704)), (3, (1136500 / 1653201)), (4, (39678035 / 119030472)), (16, (1 / 16)), (17, (619799 / 29757618))]

def x7Wedge9D2K1G2C8 : X7Evidence := .floor [(0, (37099 / 299200)), (3, (1 / 2)), (4, (338463593 / 891000000)), (16, (8036407 / 198000000)), (17, (4338593 / 222750000))]

def x7Wedge9D2K1G2C9 : X7Evidence := .floor [(0, (37099 / 299200)), (3, (1 / 2)), (4, (338463593 / 891000000)), (16, (8036407 / 198000000)), (17, (4338593 / 222750000))]

def x7Wedge9D2K1G2 : ℕ → X7Evidence
  | 0 => x7Wedge9D2K1G2C0
  | 1 => x7Wedge9D2K1G2C0
  | 2 => x7Wedge9D2K1G2C0
  | 3 => x7Wedge9D2K1G2C1
  | 4 => x7Wedge9D2K1G2C2
  | 5 => x7Wedge9D2K1G2C3
  | 6 => x7Wedge9D2K1G2C4
  | 7 => x7Wedge9D2K1G2C5
  | 8 => x7Wedge9D2K1G2C6
  | 9 => x7Wedge9D2K1G2C7
  | 10 => x7Wedge9D2K1G2C8
  | 11 => x7Wedge9D2K1G2C9
  | _ => .floor []

def x7Wedge9D2K1G1C0 : X7Evidence := .floor [(0, (1460650 / 1309)), (1, (2921827 / 2618)), (2, (1 / 2)), (6, (1 / 2)), (10, (1 / 4))]

def x7Wedge9D2K1G1C1 : X7Evidence := .floor [(0, (154900 / 187)), (1, (309817 / 374)), (6, (1 / 2)), (11, (1 / 4))]

def x7Wedge9D2K1G1C2 : X7Evidence := .floor [(0, (124175 / 374)), (1, (62096 / 187)), (4, (1 / 6)), (6, (1 / 2)), (12, (1 / 6))]

def x7Wedge9D2K1G1C3 : X7Evidence := .floor [(0, (62725 / 748)), (1, (62759 / 748)), (4, (1 / 4)), (6, (1 / 2)), (13, (1 / 8))]

def x7Wedge9D2K1G1C4 : X7Evidence := .floor [(1, (2059745 / 2641936)), (3, (1468750 / 786753)), (4, (3198307 / 31470120)), (13, (1 / 16)), (14, (2150747 / 15735060))]

def x7Wedge9D2K1G1C5 : X7Evidence := .floor [(0, (37099 / 299200)), (3, (1 / 2)), (4, (338463593 / 891000000)), (13, (17936407 / 356400000)), (14, (4338593 / 445500000))]

def x7Wedge9D2K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge9D2K1G1C0
  | 1 => x7Wedge9D2K1G1C0
  | 2 => x7Wedge9D2K1G1C0
  | 3 => x7Wedge9D2K1G1C1
  | 4 => x7Wedge9D2K1G1C1
  | 5 => x7Wedge9D2K1G1C2
  | 6 => x7Wedge9D2K1G1C2
  | 7 => x7Wedge9D2K1G1C3
  | 8 => x7Wedge9D2K1G1C3
  | 9 => x7Wedge9D2K1G1C4
  | 10 => x7Wedge9D2K1G1C4
  | 11 => x7Wedge9D2K1G1C5
  | _ => .floor []

def x7Wedge9D2K2G2C0 : X7Evidence := .floor [(0, (253125 / 1247224)), (4, (305839 / 1247224)), (6, (313795 / 1247224)), (10, (1989 / 1247224))]

def x7Wedge9D2K2G2C1 : X7Evidence := .floor [(0, (331364439 / 1645848028)), (3, (795600 / 411462007)), (4, (401914807 / 1645848028)), (6, (414644407 / 1645848028)), (11, (795600 / 411462007))]

def x7Wedge9D2K2G2C2 : X7Evidence := .floor [(0, (11714949 / 58915348)), (3, (795600 / 162017207)), (4, (157243607 / 648068828)), (6, (163608407 / 648068828)), (12, (397800 / 162017207))]

def x7Wedge9D2K2G2C3 : X7Evidence := .floor [(0, (184093317 / 946427284)), (3, (2386800 / 236606821)), (4, (227059621 / 946427284)), (6, (239789221 / 946427284)), (13, (795600 / 236606821))]

def x7Wedge9D2K2G2C4 : X7Evidence := .floor [(0, (27614439 / 149179228)), (3, (795600 / 37294807)), (4, (34908007 / 149179228)), (6, (38090407 / 149179228)), (14, (198900 / 37294807))]

def x7Wedge9D2K2G2C5 : X7Evidence := .floor [(0, (3314439 / 21044188)), (3, (795600 / 5261047)), (4, (4783687 / 21044188)), (6, (4147207 / 21044188)), (14, (39780 / 5261047))]

def x7Wedge9D2K2G2C6 : X7Evidence := .floor [(0, (3314439 / 21044188)), (3, (795600 / 5261047)), (4, (4783687 / 21044188)), (6, (4147207 / 21044188)), (14, (39780 / 5261047))]

def x7Wedge9D2K2G2C7 : X7Evidence := .floor [(0, (3314439 / 21044188)), (3, (795600 / 5261047)), (4, (4783687 / 21044188)), (6, (4147207 / 21044188)), (14, (39780 / 5261047))]

def x7Wedge9D2K2G2 : ℕ → X7Evidence
  | 0 => x7Wedge9D2K2G2C0
  | 1 => x7Wedge9D2K2G2C0
  | 2 => x7Wedge9D2K2G2C0
  | 3 => x7Wedge9D2K2G2C0
  | 4 => x7Wedge9D2K2G2C0
  | 5 => x7Wedge9D2K2G2C1
  | 6 => x7Wedge9D2K2G2C2
  | 7 => x7Wedge9D2K2G2C3
  | 8 => x7Wedge9D2K2G2C4
  | 9 => x7Wedge9D2K2G2C5
  | 10 => x7Wedge9D2K2G2C6
  | 11 => x7Wedge9D2K2G2C7
  | _ => .floor []

def x7Wedge9D2K2G1C0 : X7Evidence := .floor [(0, (253125 / 1247224)), (4, (305839 / 1247224)), (6, (313795 / 1247224)), (10, (1989 / 1247224))]

def x7Wedge9D2K2G1C1 : X7Evidence := .floor [(0, (11714949 / 58915348)), (3, (795600 / 162017207)), (4, (157243607 / 648068828)), (6, (163608407 / 648068828)), (11, (397800 / 162017207))]

def x7Wedge9D2K2G1C2 : X7Evidence := .floor [(0, (27614439 / 149179228)), (3, (795600 / 37294807)), (4, (34908007 / 149179228)), (6, (38090407 / 149179228)), (12, (198900 / 37294807))]

def x7Wedge9D2K2G1C3 : X7Evidence := .floor [(0, (3314439 / 21044188)), (3, (795600 / 5261047)), (4, (4783687 / 21044188)), (6, (4147207 / 21044188)), (12, (39780 / 5261047))]

def x7Wedge9D2K2G1C4 : X7Evidence := .floor [(0, (3314439 / 21044188)), (3, (795600 / 5261047)), (4, (4783687 / 21044188)), (6, (4147207 / 21044188)), (12, (39780 / 5261047))]

def x7Wedge9D2K2G1 : ℕ → X7Evidence
  | 0 => x7Wedge9D2K2G1C0
  | 1 => x7Wedge9D2K2G1C0
  | 2 => x7Wedge9D2K2G1C0
  | 3 => x7Wedge9D2K2G1C0
  | 4 => x7Wedge9D2K2G1C0
  | 5 => x7Wedge9D2K2G1C1
  | 6 => x7Wedge9D2K2G1C1
  | 7 => x7Wedge9D2K2G1C2
  | 8 => x7Wedge9D2K2G1C2
  | 9 => x7Wedge9D2K2G1C3
  | 10 => x7Wedge9D2K2G1C3
  | 11 => x7Wedge9D2K2G1C4
  | _ => .floor []

def x7Wedge9D3K1G3C0 : X7Evidence := .floor [(0, (431425 / 561)), (1, (431357 / 561)), (6, (1 / 3)), (10, (1 / 6))]

def x7Wedge9D3K1G3C1 : X7Evidence := .floor [(0, (245800 / 561)), (1, (245732 / 561)), (4, (1 / 9)), (6, (1 / 3)), (11, (1 / 9))]

def x7Wedge9D3K1G3C2 : X7Evidence := .floor [(0, (305975 / 1122)), (1, (305839 / 1122)), (4, (1 / 6)), (6, (1 / 3)), (12, (1 / 12))]

def x7Wedge9D3K1G3C3 : X7Evidence := .floor [(0, (97300 / 561)), (1, (97232 / 561)), (4, (1 / 5)), (6, (1 / 3)), (13, (1 / 15))]

def x7Wedge9D3K1G3C4 : X7Evidence := .floor [(0, (60175 / 561)), (1, (60107 / 561)), (4, (2 / 9)), (6, (1 / 3)), (14, (1 / 18))]

def x7Wedge9D3K1G3C5 : X7Evidence := .floor [(0, (235600 / 3927)), (1, (235124 / 3927)), (4, (5 / 21)), (6, (1 / 3)), (15, (1 / 21))]

def x7Wedge9D3K1G3C6 : X7Evidence := .floor [(1, (175495 / 2123436)), (3, (67825000 / 83469771)), (4, (33658267 / 166939542)), (15, (1 / 21)), (16, (6089243 / 333879084))]

def x7Wedge9D3K1G3C7 : X7Evidence := .floor [(0, (1033 / 74800)), (3, (2 / 3)), (4, (54776531 / 222750000)), (15, (910969 / 55687500)), (16, (12185717 / 445500000))]

def x7Wedge9D3K1G3C8 : X7Evidence := .floor [(0, (1033 / 74800)), (3, (2 / 3)), (4, (54776531 / 222750000)), (15, (910969 / 55687500)), (16, (12185717 / 445500000))]

def x7Wedge9D3K1G3C9 : X7Evidence := .floor [(0, (1033 / 74800)), (3, (2 / 3)), (4, (54776531 / 222750000)), (15, (910969 / 55687500)), (16, (12185717 / 445500000))]

def x7Wedge9D3K1G3 : ℕ → X7Evidence
  | 0 => x7Wedge9D3K1G3C0
  | 1 => x7Wedge9D3K1G3C0
  | 2 => x7Wedge9D3K1G3C0
  | 3 => x7Wedge9D3K1G3C1
  | 4 => x7Wedge9D3K1G3C2
  | 5 => x7Wedge9D3K1G3C3
  | 6 => x7Wedge9D3K1G3C4
  | 7 => x7Wedge9D3K1G3C5
  | 8 => x7Wedge9D3K1G3C6
  | 9 => x7Wedge9D3K1G3C7
  | 10 => x7Wedge9D3K1G3C8
  | 11 => x7Wedge9D3K1G3C9
  | _ => .floor []

def x7Wedge9D3K1G1C0 : X7Evidence := .floor [(0, (245800 / 561)), (1, (245732 / 561)), (4, (1 / 9)), (6, (1 / 3)), (10, (1 / 9))]

def x7Wedge9D3K1G1C1 : X7Evidence := .floor [(0, (60175 / 561)), (1, (60107 / 561)), (4, (2 / 9)), (6, (1 / 3)), (11, (1 / 18))]

def x7Wedge9D3K1G1C2 : X7Evidence := .floor [(0, (363676 / 3857469)), (3, (1414400 / 34717221)), (4, (78178049 / 312454989)), (6, (1 / 3)), (12, (12986807 / 312454989))]

def x7Wedge9D3K1G1C3 : X7Evidence := .floor [(0, (6273411 / 30827621)), (3, (8132800 / 92482863)), (4, (251474975 / 832345767)), (6, (5946938 / 30827621)), (12, (12986807 / 832345767))]

def x7Wedge9D3K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge9D3K1G1C0
  | 1 => x7Wedge9D3K1G1C0
  | 2 => x7Wedge9D3K1G1C0
  | 3 => x7Wedge9D3K1G1C0
  | 4 => x7Wedge9D3K1G1C1
  | 5 => x7Wedge9D3K1G1C1
  | 6 => x7Wedge9D3K1G1C1
  | 7 => x7Wedge9D3K1G1C2
  | 8 => x7Wedge9D3K1G1C2
  | 9 => x7Wedge9D3K1G1C2
  | 10 => x7Wedge9D3K1G1C3
  | 11 => x7Wedge9D3K1G1C3
  | _ => .floor []

def x7Wedge9D4K1G4C0 : X7Evidence := .floor [(0, (398991 / 1964732)), (3, (88400 / 39785823)), (4, (39432223 / 159143292)), (6, (1 / 4)), (10, (44200 / 39785823))]

def x7Wedge9D4K1G4C1 : X7Evidence := .floor [(0, (6272757 / 31047764)), (3, (88400 / 23285823)), (4, (69150269 / 279429876)), (6, (1 / 4)), (11, (88400 / 69857469))]

def x7Wedge9D4K1G4C2 : X7Evidence := .floor [(0, (1340919 / 6682588)), (3, (88400 / 15035823)), (4, (14859023 / 60143292)), (6, (1 / 4)), (12, (22100 / 15035823))]

def x7Wedge9D4K1G4C3 : X7Evidence := .floor [(0, (296973 / 1494196)), (3, (88400 / 10085823)), (4, (9944383 / 40343292)), (6, (1 / 4)), (13, (17680 / 10085823))]

def x7Wedge9D4K1G4C4 : X7Evidence := .floor [(0, (1772757 / 9047764)), (3, (88400 / 6785823)), (4, (20003869 / 81429876)), (6, (1 / 4)), (14, (44200 / 20357469))]

def x7Wedge9D4K1G4C5 : X7Evidence := .floor [(0, (2636433 / 13778116)), (3, (618800 / 31000761)), (4, (30293561 / 124003044)), (6, (1 / 4)), (15, (88400 / 31000761))]

def x7Wedge9D4K1G4C6 : X7Evidence := .floor [(1, (779585 / 16987488)), (3, (63184375 / 83469771)), (4, (236156873 / 1335516336)), (15, (1 / 28)), (16, (2328187 / 2671032672))]

def x7Wedge9D4K1G4C7 : X7Evidence := .floor [(1, (24703 / 598400)), (3, (3 / 4)), (4, (159439741 / 891000000)), (15, (7622759 / 222750000)), (16, (2328187 / 1782000000))]

def x7Wedge9D4K1G4C8 : X7Evidence := .floor [(1, (24703 / 598400)), (3, (3 / 4)), (4, (159439741 / 891000000)), (15, (7622759 / 222750000)), (16, (2328187 / 1782000000))]

def x7Wedge9D4K1G4C9 : X7Evidence := .floor [(1, (24703 / 598400)), (3, (3 / 4)), (4, (159439741 / 891000000)), (15, (7622759 / 222750000)), (16, (2328187 / 1782000000))]

def x7Wedge9D4K1G4 : ℕ → X7Evidence
  | 0 => x7Wedge9D4K1G4C0
  | 1 => x7Wedge9D4K1G4C0
  | 2 => x7Wedge9D4K1G4C0
  | 3 => x7Wedge9D4K1G4C1
  | 4 => x7Wedge9D4K1G4C2
  | 5 => x7Wedge9D4K1G4C3
  | 6 => x7Wedge9D4K1G4C4
  | 7 => x7Wedge9D4K1G4C5
  | 8 => x7Wedge9D4K1G4C6
  | 9 => x7Wedge9D4K1G4C7
  | 10 => x7Wedge9D4K1G4C8
  | 11 => x7Wedge9D4K1G4C9
  | _ => .floor []

def x7Wedge9D4K1G1C0 : X7Evidence := .floor [(0, (1340919 / 6682588)), (3, (88400 / 15035823)), (4, (14859023 / 60143292)), (6, (1 / 4)), (10, (22100 / 15035823))]

def x7Wedge9D4K1G1C1 : X7Evidence := .floor [(0, (6543 / 35836)), (3, (5200 / 156519)), (4, (151319 / 626076)), (6, (1 / 4)), (11, (650 / 156519))]

def x7Wedge9D4K1G1C2 : X7Evidence := .floor [(0, (11968317 / 73810484)), (3, (2386800 / 18452621)), (4, (17657021 / 73810484)), (6, (15270221 / 73810484)), (11, (99450 / 18452621))]

def x7Wedge9D4K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge9D4K1G1C0
  | 1 => x7Wedge9D4K1G1C0
  | 2 => x7Wedge9D4K1G1C0
  | 3 => x7Wedge9D4K1G1C0
  | 4 => x7Wedge9D4K1G1C0
  | 5 => x7Wedge9D4K1G1C1
  | 6 => x7Wedge9D4K1G1C1
  | 7 => x7Wedge9D4K1G1C1
  | 8 => x7Wedge9D4K1G1C1
  | 9 => x7Wedge9D4K1G1C2
  | 10 => x7Wedge9D4K1G1C2
  | 11 => x7Wedge9D4K1G1C2
  | _ => .floor []

def x7Wedge9D4K1G2C0 : X7Evidence := .floor [(0, (398991 / 1964732)), (3, (88400 / 39785823)), (4, (39432223 / 159143292)), (6, (1 / 4)), (10, (44200 / 39785823))]

def x7Wedge9D4K1G2C1 : X7Evidence := .floor [(0, (1340919 / 6682588)), (3, (88400 / 15035823)), (4, (14859023 / 60143292)), (6, (1 / 4)), (11, (22100 / 15035823))]

def x7Wedge9D4K1G2C2 : X7Evidence := .floor [(0, (1772757 / 9047764)), (3, (88400 / 6785823)), (4, (20003869 / 81429876)), (6, (1 / 4)), (12, (44200 / 20357469))]

def x7Wedge9D4K1G2C3 : X7Evidence := .floor [(0, (6543 / 35836)), (3, (5200 / 156519)), (4, (151319 / 626076)), (6, (1 / 4)), (13, (650 / 156519))]

def x7Wedge9D4K1G2C4 : X7Evidence := .floor [(0, (11968317 / 73810484)), (3, (2386800 / 18452621)), (4, (17657021 / 73810484)), (6, (15270221 / 73810484)), (13, (99450 / 18452621))]

def x7Wedge9D4K1G2C5 : X7Evidence := .floor [(0, (11968317 / 73810484)), (3, (2386800 / 18452621)), (4, (17657021 / 73810484)), (6, (15270221 / 73810484)), (13, (99450 / 18452621))]

def x7Wedge9D4K1G2 : ℕ → X7Evidence
  | 0 => x7Wedge9D4K1G2C0
  | 1 => x7Wedge9D4K1G2C0
  | 2 => x7Wedge9D4K1G2C0
  | 3 => x7Wedge9D4K1G2C1
  | 4 => x7Wedge9D4K1G2C1
  | 5 => x7Wedge9D4K1G2C2
  | 6 => x7Wedge9D4K1G2C2
  | 7 => x7Wedge9D4K1G2C3
  | 8 => x7Wedge9D4K1G2C3
  | 9 => x7Wedge9D4K1G2C4
  | 10 => x7Wedge9D4K1G2C4
  | 11 => x7Wedge9D4K1G2C5
  | _ => .floor []

def x7Wedge9D5K1G5C0 : X7Evidence := .floor [(0, (3356753 / 374000)), (1, (6622007 / 748000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge9D5K1G5C1 : X7Evidence := .floor [(0, (3356753 / 374000)), (1, (6622007 / 748000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge9D5K1G5C2 : X7Evidence := .floor [(0, (3356753 / 374000)), (1, (6622007 / 748000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge9D5K1G5C3 : X7Evidence := .floor [(0, (3356753 / 374000)), (1, (6622007 / 748000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge9D5K1G5C4 : X7Evidence := .floor [(0, (3356753 / 374000)), (1, (6622007 / 748000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge9D5K1G5C5 : X7Evidence := .floor [(0, (3356753 / 374000)), (1, (6622007 / 748000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge9D5K1G5C6 : X7Evidence := .floor [(0, (3356753 / 374000)), (1, (6622007 / 748000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge9D5K1G5C7 : X7Evidence := .floor [(0, (3356753 / 374000)), (1, (6622007 / 748000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge9D5K1G5C8 : X7Evidence := .floor [(0, (3356753 / 374000)), (1, (6622007 / 748000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge9D5K1G5C9 : X7Evidence := .floor [(0, (3356753 / 374000)), (1, (6622007 / 748000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge9D5K1G5 : ℕ → X7Evidence
  | 0 => x7Wedge9D5K1G5C0
  | 1 => x7Wedge9D5K1G5C0
  | 2 => x7Wedge9D5K1G5C0
  | 3 => x7Wedge9D5K1G5C1
  | 4 => x7Wedge9D5K1G5C2
  | 5 => x7Wedge9D5K1G5C3
  | 6 => x7Wedge9D5K1G5C4
  | 7 => x7Wedge9D5K1G5C5
  | 8 => x7Wedge9D5K1G5C6
  | 9 => x7Wedge9D5K1G5C7
  | 10 => x7Wedge9D5K1G5C8
  | 11 => x7Wedge9D5K1G5C9
  | _ => .floor []

def x7Wedge9D5K1G1C0 : X7Evidence := .floor [(0, (3356753 / 374000)), (1, (6622007 / 748000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge9D5K1G1C1 : X7Evidence := .floor [(0, (3356753 / 374000)), (1, (6622007 / 748000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge9D5K1G1C2 : X7Evidence := .floor [(0, (3356753 / 374000)), (1, (6622007 / 748000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge9D5K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge9D5K1G1C0
  | 1 => x7Wedge9D5K1G1C0
  | 2 => x7Wedge9D5K1G1C0
  | 3 => x7Wedge9D5K1G1C0
  | 4 => x7Wedge9D5K1G1C0
  | 5 => x7Wedge9D5K1G1C0
  | 6 => x7Wedge9D5K1G1C1
  | 7 => x7Wedge9D5K1G1C1
  | 8 => x7Wedge9D5K1G1C1
  | 9 => x7Wedge9D5K1G1C1
  | 10 => x7Wedge9D5K1G1C1
  | 11 => x7Wedge9D5K1G1C2
  | _ => .floor []

def x7Wedge9Cases : X7Type → ℕ → X7Evidence
  | ⟨1, 1, 0⟩ => x7Wedge9D1K1G1
  | ⟨1, 2, 0⟩ => x7Wedge9D1K2G1
  | ⟨1, 3, 0⟩ => x7Wedge9D1K3G1
  | ⟨1, 4, 0⟩ => x7Wedge9D1K4G1
  | ⟨1, 5, 0⟩ => x7Wedge9D1K5G1
  | ⟨2, 1, 0⟩ => x7Wedge9D2K1G2
  | ⟨2, 1, 1⟩ => x7Wedge9D2K1G1
  | ⟨2, 2, 0⟩ => x7Wedge9D2K2G2
  | ⟨2, 2, 1⟩ => x7Wedge9D2K2G1
  | ⟨3, 1, 0⟩ => x7Wedge9D3K1G3
  | ⟨3, 1, 1⟩ => x7Wedge9D3K1G1
  | ⟨3, 1, 2⟩ => x7Wedge9D3K1G1
  | ⟨4, 1, 0⟩ => x7Wedge9D4K1G4
  | ⟨4, 1, 1⟩ => x7Wedge9D4K1G1
  | ⟨4, 1, 2⟩ => x7Wedge9D4K1G2
  | ⟨4, 1, 3⟩ => x7Wedge9D4K1G1
  | ⟨5, 1, 0⟩ => x7Wedge9D5K1G5
  | ⟨5, 1, 1⟩ => x7Wedge9D5K1G1
  | ⟨5, 1, 2⟩ => x7Wedge9D5K1G1
  | ⟨5, 1, 3⟩ => x7Wedge9D5K1G1
  | ⟨5, 1, 4⟩ => x7Wedge9D5K1G1
  | _ => fun _ => .floor []

theorem x7Wedge9Cases_ok : ∀ ty ∈ x7Types, ∀ q ≤ 11,
    (x7Wedge9Cases ty q).ok x7Wedge9Cell ty q = true := by
  intro ty hty q hq
  simp only [x7Types, List.mem_cons, List.not_mem_nil, or_false] at hty
  rcases hty with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> interval_cases q <;> decide +kernel

def x7Wedge9Strip : X7Strip x7Types := ⟨x7Wedge9Cell, x7Wedge9Cases, x7Wedge9Cases_ok⟩

end Erdos361.Certificates.Row24Signed
