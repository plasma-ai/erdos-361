module

public import Erdos361.Certificates.Row24Signed.X7Checker
import Mathlib.Tactic.IntervalCases

/-! # Donor cuts for the lower packing reduction -/

@[expose] public section

namespace Erdos361.Certificates.Row24Signed

def x7Reduce4Cell : Cell := ⟨(661 / 1512), (13231 / 30240), (18 / 77), (-24 / 77), (-3450571 / 11000000), (13041 / 13750), 0⟩

def x7Reduce4D1K2G1C0 : X7Evidence := .floor [(1, (6480 / 17009)), (2, 1), (4, (51019 / 119063)), (6, (62369 / 119063)), (10, (5675 / 238126))]

def x7Reduce4D1K2G1C1 : X7Evidence := .floor [(0, (3701 / 21)), (1, (40820 / 231)), (2, (5 / 6)), (6, (2 / 3)), (11, (1 / 6))]

def x7Reduce4D1K2G1C2 : X7Evidence := .floor [(0, (30403 / 231)), (1, (30500 / 231)), (2, (2 / 3)), (6, (2 / 3)), (12, (1 / 6))]

def x7Reduce4D1K2G1C3 : X7Evidence := .floor [(0, (20095 / 231)), (1, (20180 / 231)), (2, (1 / 2)), (6, (2 / 3)), (13, (1 / 6))]

def x7Reduce4D1K2G1C4 : X7Evidence := .floor [(0, (9787 / 231)), (1, (9860 / 231)), (2, (1 / 3)), (6, (2 / 3)), (14, (1 / 6))]

def x7Reduce4D1K2G1C5 : X7Evidence := .floor [(1, (20105 / 20284)), (3, (265625 / 174258)), (5, (16178 / 87129)), (14, (9283 / 87129)), (15, (8885 / 58086))]

def x7Reduce4D1K2G1C6 : X7Evidence := .floor [(0, (134535 / 3296557)), (3, (74125000 / 169922529)), (4, (17484157 / 56640843)), (14, (3457703 / 339845058)), (15, (1301059 / 24274647))]

def x7Reduce4D1K2G1C7 : X7Evidence := .floor [(0, (134535 / 3296557)), (3, (74125000 / 169922529)), (4, (17484157 / 56640843)), (14, (3457703 / 339845058)), (15, (1301059 / 24274647))]

def x7Reduce4D1K2G1 : ℕ → X7Evidence
  | 0 => x7Reduce4D1K2G1C0
  | 1 => x7Reduce4D1K2G1C0
  | 2 => x7Reduce4D1K2G1C0
  | 3 => x7Reduce4D1K2G1C0
  | 4 => x7Reduce4D1K2G1C0
  | 5 => x7Reduce4D1K2G1C1
  | 6 => x7Reduce4D1K2G1C2
  | 7 => x7Reduce4D1K2G1C3
  | 8 => x7Reduce4D1K2G1C4
  | 9 => x7Reduce4D1K2G1C5
  | 10 => x7Reduce4D1K2G1C6
  | 11 => x7Reduce4D1K2G1C7
  | _ => .floor []

def x7Reduce4D1K5G1C0 : X7Evidence := .floor [(0, (97412 / 171875)), (1, (172529 / 343750)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce4D1K5G1C1 : X7Evidence := .floor [(0, (97412 / 171875)), (1, (172529 / 343750)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce4D1K5G1 : ℕ → X7Evidence
  | 0 => x7Reduce4D1K5G1C0
  | 1 => x7Reduce4D1K5G1C0
  | 2 => x7Reduce4D1K5G1C0
  | 3 => x7Reduce4D1K5G1C0
  | 4 => x7Reduce4D1K5G1C0
  | 5 => x7Reduce4D1K5G1C0
  | 6 => x7Reduce4D1K5G1C0
  | 7 => x7Reduce4D1K5G1C0
  | 8 => x7Reduce4D1K5G1C0
  | 9 => x7Reduce4D1K5G1C0
  | 10 => x7Reduce4D1K5G1C0
  | 11 => x7Reduce4D1K5G1C1
  | _ => .floor []

def x7Reduce4D2K1G2C0 : X7Evidence := .floor [(0, (79549 / 154)), (1, (39790 / 77)), (2, (1 / 2)), (6, (1 / 2)), (10, (1 / 4))]

def x7Reduce4D2K1G2C1 : X7Evidence := .floor [(0, (69241 / 154)), (1, (34630 / 77)), (2, (1 / 4)), (6, (1 / 2)), (11, (1 / 4))]

def x7Reduce4D2K1G2C2 : X7Evidence := .floor [(0, (8419 / 22)), (1, (4210 / 11)), (6, (1 / 2)), (12, (1 / 4))]

def x7Reduce4D2K1G2C3 : X7Evidence := .floor [(0, (5395 / 22)), (1, (2698 / 11)), (4, (1 / 10)), (6, (1 / 2)), (13, (1 / 5))]

def x7Reduce4D2K1G2C4 : X7Evidence := .floor [(0, (3379 / 22)), (1, (1690 / 11)), (4, (1 / 6)), (6, (1 / 2)), (14, (1 / 6))]

def x7Reduce4D2K1G2C5 : X7Evidence := .floor [(0, (1939 / 22)), (1, (970 / 11)), (4, (3 / 14)), (6, (1 / 2)), (15, (1 / 7))]

def x7Reduce4D2K1G2C6 : X7Evidence := .floor [(0, (859 / 22)), (1, (430 / 11)), (4, (1 / 4)), (6, (1 / 2)), (16, (1 / 8))]

def x7Reduce4D2K1G2C7 : X7Evidence := .floor [(1, (504805 / 972884)), (3, (953125 / 928662)), (4, (8626585 / 33431832)), (16, (1 / 16)), (17, (244397 / 4178979))]

def x7Reduce4D2K1G2C8 : X7Evidence := .floor [(1, (541 / 27500)), (3, (1 / 2)), (4, (2275943 / 5906250)), (16, (5233 / 328125)), (17, (244397 / 5906250))]

def x7Reduce4D2K1G2C9 : X7Evidence := .floor [(1, (541 / 27500)), (3, (1 / 2)), (4, (2275943 / 5906250)), (16, (5233 / 328125)), (17, (244397 / 5906250))]

def x7Reduce4D2K1G2 : ℕ → X7Evidence
  | 0 => x7Reduce4D2K1G2C0
  | 1 => x7Reduce4D2K1G2C0
  | 2 => x7Reduce4D2K1G2C0
  | 3 => x7Reduce4D2K1G2C1
  | 4 => x7Reduce4D2K1G2C2
  | 5 => x7Reduce4D2K1G2C3
  | 6 => x7Reduce4D2K1G2C4
  | 7 => x7Reduce4D2K1G2C5
  | 8 => x7Reduce4D2K1G2C6
  | 9 => x7Reduce4D2K1G2C7
  | 10 => x7Reduce4D2K1G2C8
  | 11 => x7Reduce4D2K1G2C9
  | _ => .floor []

def x7Reduce4D2K1G1C0 : X7Evidence := .floor [(0, (79549 / 154)), (1, (39790 / 77)), (2, (1 / 2)), (6, (1 / 2)), (10, (1 / 4))]

def x7Reduce4D2K1G1C1 : X7Evidence := .floor [(0, (8419 / 22)), (1, (4210 / 11)), (6, (1 / 2)), (11, (1 / 4))]

def x7Reduce4D2K1G1C2 : X7Evidence := .floor [(0, (3379 / 22)), (1, (1690 / 11)), (4, (1 / 6)), (6, (1 / 2)), (12, (1 / 6))]

def x7Reduce4D2K1G1C3 : X7Evidence := .floor [(0, (859 / 22)), (1, (430 / 11)), (4, (1 / 4)), (6, (1 / 2)), (13, (1 / 8))]

def x7Reduce4D2K1G1C4 : X7Evidence := .shell [(0, (1944067 / 68750)), (1, (7957703 / 275000)), (3, (7 / 4))] [[(1, (18041 / 55000)), (3, (1 / 4))], [(0, (38961027 / 28545638)), (3, (3937500 / 1297529)), (4, (16778051 / 5190116)), (5, (1207703 / 5190116)), (7, (24742877 / 2595058))], [(1, (36041 / 11000)), (3, (5 / 4)), (5, 1), (6, 1)], [(1, (15120 / 24629)), (2, (1197 / 4478)), (4, (12054 / 2239)), (5, (9815 / 2239)), (7, (2760 / 2239))]]

def x7Reduce4D2K1G1C5 : X7Evidence := .floor [(1, (541 / 27500)), (3, (1 / 2)), (4, (2275943 / 5906250)), (13, (86557 / 2362500)), (14, (244397 / 11812500))]

def x7Reduce4D2K1G1 : ℕ → X7Evidence
  | 0 => x7Reduce4D2K1G1C0
  | 1 => x7Reduce4D2K1G1C0
  | 2 => x7Reduce4D2K1G1C0
  | 3 => x7Reduce4D2K1G1C1
  | 4 => x7Reduce4D2K1G1C1
  | 5 => x7Reduce4D2K1G1C2
  | 6 => x7Reduce4D2K1G1C2
  | 7 => x7Reduce4D2K1G1C3
  | 8 => x7Reduce4D2K1G1C3
  | 9 => x7Reduce4D2K1G1C4
  | 10 => x7Reduce4D2K1G1C4
  | 11 => x7Reduce4D2K1G1C5
  | _ => .floor []

def x7Reduce4D2K2G2C0 : X7Evidence := .floor [(0, (1890 / 9361)), (4, (206 / 851)), (6, (215 / 851)), (10, (9 / 3404))]

def x7Reduce4D2K2G2C1 : X7Evidence := .floor [(0, (761565861 / 3841091276)), (3, (281250 / 87297529)), (4, (83922529 / 349190116)), (6, (88422529 / 349190116)), (11, (281250 / 87297529))]

def x7Reduce4D2K2G2C2 : X7Evidence := .floor [(0, (289065861 / 1500841276)), (3, (281250 / 34110029)), (4, (32422529 / 136440116)), (6, (34672529 / 136440116)), (12, (140625 / 34110029))]

def x7Reduce4D2K2G2C3 : X7Evidence := .floor [(0, (394697583 / 2162273828)), (3, (843750 / 49142587)), (4, (45767587 / 196570348)), (6, (50267587 / 196570348)), (13, (281250 / 49142587))]

def x7Reduce4D2K2G2C4 : X7Evidence := .floor [(0, (52815861 / 330716276)), (3, (281250 / 7516279)), (4, (6672529 / 30065116)), (6, (7797529 / 30065116)), (14, (140625 / 15032558))]

def x7Reduce4D2K2G2C5 : X7Evidence := .floor [(1, (220945 / 944636)), (3, (5890625 / 8115282)), (4, (186385 / 1352547)), (14, (583081 / 16230564)), (15, (1709 / 1159326))]

def x7Reduce4D2K2G2C6 : X7Evidence := .floor [(1, (734865 / 3295292)), (3, (60671875 / 84928662)), (4, (4052767 / 28309554)), (14, (5929613 / 169857324)), (15, (8545 / 12132666))]

def x7Reduce4D2K2G2C7 : X7Evidence := .floor [(1, (734865 / 3295292)), (3, (60671875 / 84928662)), (4, (4052767 / 28309554)), (14, (5929613 / 169857324)), (15, (8545 / 12132666))]

def x7Reduce4D2K2G2 : ℕ → X7Evidence
  | 0 => x7Reduce4D2K2G2C0
  | 1 => x7Reduce4D2K2G2C0
  | 2 => x7Reduce4D2K2G2C0
  | 3 => x7Reduce4D2K2G2C0
  | 4 => x7Reduce4D2K2G2C0
  | 5 => x7Reduce4D2K2G2C1
  | 6 => x7Reduce4D2K2G2C2
  | 7 => x7Reduce4D2K2G2C3
  | 8 => x7Reduce4D2K2G2C4
  | 9 => x7Reduce4D2K2G2C5
  | 10 => x7Reduce4D2K2G2C6
  | 11 => x7Reduce4D2K2G2C7
  | _ => .floor []

def x7Reduce4D2K2G1C0 : X7Evidence := .floor [(0, (1890 / 9361)), (4, (206 / 851)), (6, (215 / 851)), (10, (9 / 3404))]

def x7Reduce4D2K2G1C1 : X7Evidence := .floor [(0, (289065861 / 1500841276)), (3, (281250 / 34110029)), (4, (32422529 / 136440116)), (6, (34672529 / 136440116)), (11, (140625 / 34110029))]

def x7Reduce4D2K2G1C2 : X7Evidence := .floor [(0, (52815861 / 330716276)), (3, (281250 / 7516279)), (4, (6672529 / 30065116)), (6, (7797529 / 30065116)), (12, (140625 / 15032558))]

def x7Reduce4D2K2G1C3 : X7Evidence := .shell [(0, (1944067 / 68750)), (1, (7957703 / 275000)), (3, (7 / 4))] [[(1, (18041 / 55000)), (3, (1 / 4))], [(0, (38961027 / 28545638)), (3, (3937500 / 1297529)), (4, (21968167 / 5190116)), (5, (16778051 / 5190116)), (7, (24742877 / 2595058))], [(1, (52920 / 36091)), (2, (8379 / 13124)), (5, (3098 / 3281)), (6, (10026 / 3281)), (7, (20784 / 3281))], [(1, (15120 / 24629)), (2, (1197 / 4478)), (4, (5337 / 2239)), (5, (12054 / 2239)), (7, (2760 / 2239))]]

def x7Reduce4D2K2G1C4 : X7Evidence := .floor [(1, (734865 / 3295292)), (3, (60671875 / 84928662)), (4, (4052767 / 28309554)), (12, (166373 / 4718259)), (13, (8545 / 24265332))]

def x7Reduce4D2K2G1 : ℕ → X7Evidence
  | 0 => x7Reduce4D2K2G1C0
  | 1 => x7Reduce4D2K2G1C0
  | 2 => x7Reduce4D2K2G1C0
  | 3 => x7Reduce4D2K2G1C0
  | 4 => x7Reduce4D2K2G1C0
  | 5 => x7Reduce4D2K2G1C1
  | 6 => x7Reduce4D2K2G1C1
  | 7 => x7Reduce4D2K2G1C2
  | 8 => x7Reduce4D2K2G1C2
  | 9 => x7Reduce4D2K2G1C3
  | 10 => x7Reduce4D2K2G1C3
  | 11 => x7Reduce4D2K2G1C4
  | _ => .floor []

def x7Reduce4D3K1G3C0 : X7Evidence := .floor [(0, (11684 / 33)), (1, (11680 / 33)), (6, (1 / 3)), (10, (1 / 6))]

def x7Reduce4D3K1G3C1 : X7Evidence := .floor [(0, (604 / 3)), (1, (6640 / 33)), (4, (1 / 9)), (6, (1 / 3)), (11, (1 / 9))]

def x7Reduce4D3K1G3C2 : X7Evidence := .floor [(0, (4124 / 33)), (1, (4120 / 33)), (4, (1 / 6)), (6, (1 / 3)), (12, (1 / 12))]

def x7Reduce4D3K1G3C3 : X7Evidence := .floor [(0, (2612 / 33)), (1, (2608 / 33)), (4, (1 / 5)), (6, (1 / 3)), (13, (1 / 15))]

def x7Reduce4D3K1G3C4 : X7Evidence := .floor [(0, (1604 / 33)), (1, (1600 / 33)), (4, (2 / 9)), (6, (1 / 3)), (14, (1 / 18))]

def x7Reduce4D3K1G3C5 : X7Evidence := .floor [(0, (884 / 33)), (1, (80 / 3)), (4, (5 / 21)), (6, (1 / 3)), (15, (1 / 21))]

def x7Reduce4D3K1G3C6 : X7Evidence := .floor [(0, (344 / 33)), (1, (340 / 33)), (4, (1 / 4)), (6, (1 / 3)), (16, (1 / 24))]

def x7Reduce4D3K1G3C7 : X7Evidence := .floor [(1, (287455 / 972884)), (3, (734375 / 928662)), (4, (3717911 / 16715916)), (16, (1 / 24)), (17, (115267 / 8357958))]

def x7Reduce4D3K1G3C8 : X7Evidence := .floor [(1, (1222 / 6875)), (3, (2 / 3)), (4, (11927767 / 47250000)), (16, (107411 / 3500000)), (17, (115267 / 11812500))]

def x7Reduce4D3K1G3C9 : X7Evidence := .floor [(1, (1222 / 6875)), (3, (2 / 3)), (4, (11927767 / 47250000)), (16, (107411 / 3500000)), (17, (115267 / 11812500))]

def x7Reduce4D3K1G3 : ℕ → X7Evidence
  | 0 => x7Reduce4D3K1G3C0
  | 1 => x7Reduce4D3K1G3C0
  | 2 => x7Reduce4D3K1G3C0
  | 3 => x7Reduce4D3K1G3C1
  | 4 => x7Reduce4D3K1G3C2
  | 5 => x7Reduce4D3K1G3C3
  | 6 => x7Reduce4D3K1G3C4
  | 7 => x7Reduce4D3K1G3C5
  | 8 => x7Reduce4D3K1G3C6
  | 9 => x7Reduce4D3K1G3C7
  | 10 => x7Reduce4D3K1G3C8
  | 11 => x7Reduce4D3K1G3C9
  | _ => .floor []

def x7Reduce4D3K1G1C0 : X7Evidence := .floor [(0, (604 / 3)), (1, (6640 / 33)), (4, (1 / 9)), (6, (1 / 3)), (10, (1 / 9))]

def x7Reduce4D3K1G1C1 : X7Evidence := .floor [(0, (1604 / 33)), (1, (1600 / 33)), (4, (2 / 9)), (6, (1 / 3)), (11, (1 / 18))]

def x7Reduce4D3K1G1C2 : X7Evidence := .floor [(0, (117796 / 3021117)), (3, (500000 / 5767587)), (4, (12457703 / 51908283)), (6, (1 / 3)), (12, (2422529 / 51908283))]

def x7Reduce4D3K1G1C3 : X7Evidence := .floor [(0, (4741289 / 48318457)), (3, (2875000 / 13177761)), (4, (34688225 / 118599849)), (6, (656686 / 4392587)), (12, (2422529 / 118599849))]

def x7Reduce4D3K1G1 : ℕ → X7Evidence
  | 0 => x7Reduce4D3K1G1C0
  | 1 => x7Reduce4D3K1G1C0
  | 2 => x7Reduce4D3K1G1C0
  | 3 => x7Reduce4D3K1G1C0
  | 4 => x7Reduce4D3K1G1C1
  | 5 => x7Reduce4D3K1G1C1
  | 6 => x7Reduce4D3K1G1C1
  | 7 => x7Reduce4D3K1G1C2
  | 8 => x7Reduce4D3K1G1C2
  | 9 => x7Reduce4D3K1G1C2
  | 10 => x7Reduce4D3K1G1C3
  | 11 => x7Reduce4D3K1G1C3
  | _ => .floor []

def x7Reduce4D4K1G4C0 : X7Evidence := .floor [(0, (320859 / 1596244)), (3, (31250 / 8380281)), (4, (8255281 / 33521124)), (6, (1 / 4)), (10, (15625 / 8380281))]

def x7Reduce4D4K1G4C1 : X7Evidence := .floor [(0, (6088347 / 30676052)), (3, (31250 / 4880281)), (4, (14390843 / 58563372)), (6, (1 / 4)), (11, (31250 / 14640843))]

def x7Reduce4D4K1G4C2 : X7Evidence := .floor [(0, (426483 / 2186228)), (3, (31250 / 3130281)), (4, (3067781 / 12521124)), (6, (1 / 4)), (12, (15625 / 6260562))]

def x7Reduce4D4K1G4C3 : X7Evidence := .floor [(0, (36063 / 189508)), (3, (31250 / 2080281)), (4, (2030281 / 8321124)), (6, (1 / 4)), (13, (6250 / 2080281))]

def x7Reduce4D4K1G4C4 : X7Evidence := .floor [(0, (1588347 / 8676052)), (3, (31250 / 1380281)), (4, (4015843 / 16563372)), (6, (1 / 4)), (14, (15625 / 4140843))]

def x7Reduce4D4K1G4C5 : X7Evidence := .floor [(0, (245127 / 1434532)), (3, (31250 / 880281)), (4, (5911967 / 24647868)), (6, (1 / 4)), (15, (31250 / 6161967))]

def x7Reduce4D4K1G4C6 : X7Evidence := .floor [(0, (154449 / 1058684)), (3, (31250 / 505281)), (4, (474031 / 2021124)), (6, (1 / 4)), (16, (15625 / 2021124))]

def x7Reduce4D4K1G4C7 : X7Evidence := .floor [(1, (6927417 / 72191768)), (3, (1603125 / 3281444)), (4, (2747069 / 13125776)), (6, (142993 / 1640722)), (16, (534375 / 26251552))]

def x7Reduce4D4K1G4C8 : X7Evidence := .floor [(1, (6927417 / 72191768)), (3, (1603125 / 3281444)), (4, (2747069 / 13125776)), (6, (142993 / 1640722)), (16, (534375 / 26251552))]

def x7Reduce4D4K1G4C9 : X7Evidence := .floor [(1, (6927417 / 72191768)), (3, (1603125 / 3281444)), (4, (2747069 / 13125776)), (6, (142993 / 1640722)), (16, (534375 / 26251552))]

def x7Reduce4D4K1G4 : ℕ → X7Evidence
  | 0 => x7Reduce4D4K1G4C0
  | 1 => x7Reduce4D4K1G4C0
  | 2 => x7Reduce4D4K1G4C0
  | 3 => x7Reduce4D4K1G4C1
  | 4 => x7Reduce4D4K1G4C2
  | 5 => x7Reduce4D4K1G4C3
  | 6 => x7Reduce4D4K1G4C4
  | 7 => x7Reduce4D4K1G4C5
  | 8 => x7Reduce4D4K1G4C6
  | 9 => x7Reduce4D4K1G4C7
  | 10 => x7Reduce4D4K1G4C8
  | 11 => x7Reduce4D4K1G4C9
  | _ => .floor []

def x7Reduce4D5K1G5C0 : X7Evidence := .floor [(0, (97412 / 171875)), (1, (172529 / 343750)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce4D5K1G5C1 : X7Evidence := .floor [(0, (97412 / 171875)), (1, (172529 / 343750)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce4D5K1G5C2 : X7Evidence := .floor [(0, (97412 / 171875)), (1, (172529 / 343750)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce4D5K1G5C3 : X7Evidence := .floor [(0, (97412 / 171875)), (1, (172529 / 343750)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce4D5K1G5C4 : X7Evidence := .floor [(0, (97412 / 171875)), (1, (172529 / 343750)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce4D5K1G5C5 : X7Evidence := .floor [(0, (97412 / 171875)), (1, (172529 / 343750)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce4D5K1G5C6 : X7Evidence := .floor [(0, (97412 / 171875)), (1, (172529 / 343750)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce4D5K1G5C7 : X7Evidence := .floor [(0, (97412 / 171875)), (1, (172529 / 343750)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce4D5K1G5C8 : X7Evidence := .floor [(0, (97412 / 171875)), (1, (172529 / 343750)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce4D5K1G5C9 : X7Evidence := .floor [(0, (97412 / 171875)), (1, (172529 / 343750)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce4D5K1G5 : ℕ → X7Evidence
  | 0 => x7Reduce4D5K1G5C0
  | 1 => x7Reduce4D5K1G5C0
  | 2 => x7Reduce4D5K1G5C0
  | 3 => x7Reduce4D5K1G5C1
  | 4 => x7Reduce4D5K1G5C2
  | 5 => x7Reduce4D5K1G5C3
  | 6 => x7Reduce4D5K1G5C4
  | 7 => x7Reduce4D5K1G5C5
  | 8 => x7Reduce4D5K1G5C6
  | 9 => x7Reduce4D5K1G5C7
  | 10 => x7Reduce4D5K1G5C8
  | 11 => x7Reduce4D5K1G5C9
  | _ => .floor []

def x7Reduce4D5K1G1C0 : X7Evidence := .floor [(0, (97412 / 171875)), (1, (172529 / 343750)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce4D5K1G1C1 : X7Evidence := .floor [(0, (97412 / 171875)), (1, (172529 / 343750)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce4D5K1G1C2 : X7Evidence := .floor [(0, (97412 / 171875)), (1, (172529 / 343750)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce4D5K1G1 : ℕ → X7Evidence
  | 0 => x7Reduce4D5K1G1C0
  | 1 => x7Reduce4D5K1G1C0
  | 2 => x7Reduce4D5K1G1C0
  | 3 => x7Reduce4D5K1G1C0
  | 4 => x7Reduce4D5K1G1C0
  | 5 => x7Reduce4D5K1G1C0
  | 6 => x7Reduce4D5K1G1C1
  | 7 => x7Reduce4D5K1G1C1
  | 8 => x7Reduce4D5K1G1C1
  | 9 => x7Reduce4D5K1G1C1
  | 10 => x7Reduce4D5K1G1C1
  | 11 => x7Reduce4D5K1G1C2
  | _ => .floor []

def x7Reduce4Cases : X7Type → ℕ → X7Evidence
  | ⟨1, 2, 0⟩ => x7Reduce4D1K2G1
  | ⟨1, 5, 0⟩ => x7Reduce4D1K5G1
  | ⟨2, 1, 0⟩ => x7Reduce4D2K1G2
  | ⟨2, 1, 1⟩ => x7Reduce4D2K1G1
  | ⟨2, 2, 0⟩ => x7Reduce4D2K2G2
  | ⟨2, 2, 1⟩ => x7Reduce4D2K2G1
  | ⟨3, 1, 0⟩ => x7Reduce4D3K1G3
  | ⟨3, 1, 1⟩ => x7Reduce4D3K1G1
  | ⟨3, 1, 2⟩ => x7Reduce4D3K1G1
  | ⟨4, 1, 0⟩ => x7Reduce4D4K1G4
  | ⟨5, 1, 0⟩ => x7Reduce4D5K1G5
  | ⟨5, 1, 1⟩ => x7Reduce4D5K1G1
  | ⟨5, 1, 2⟩ => x7Reduce4D5K1G1
  | ⟨5, 1, 3⟩ => x7Reduce4D5K1G1
  | ⟨5, 1, 4⟩ => x7Reduce4D5K1G1
  | _ => fun _ => .floor []

theorem x7Reduce4Cases_ok : ∀ ty ∈ x7NonSurvivors, ∀ q ≤ 11,
    (x7Reduce4Cases ty q).ok x7Reduce4Cell ty q = true := by
  intro ty hty q hq
  simp only [x7NonSurvivors, List.mem_cons, List.not_mem_nil, or_false] at hty
  rcases hty with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> interval_cases q <;> decide +kernel

def x7Reduce4Strip : X7Strip x7NonSurvivors := ⟨x7Reduce4Cell, x7Reduce4Cases, x7Reduce4Cases_ok⟩

end Erdos361.Certificates.Row24Signed
