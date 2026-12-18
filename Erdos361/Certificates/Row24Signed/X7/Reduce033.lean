module

public import Erdos361.Certificates.Row24Signed.X7Checker
import Mathlib.Tactic.IntervalCases

/-! # Donor cuts for the lower packing reduction -/

@[expose] public section

namespace Erdos361.Certificates.Row24Signed

def x7Reduce33Cell : Cell := ⟨(13429 / 30240), (4 / 9), (-1 / 8), (1 / 2), (-1153541 / 5500000), (4914 / 6875), 0⟩

def x7Reduce33D1K2G1C0 : X7Evidence := .floor [(0, (79380 / 184921)), (2, 1), (4, (14261 / 33622)), (6, (17661 / 33622)), (10, (425 / 16811))]

def x7Reduce33D1K2G1C1 : X7Evidence := .floor [(0, (1890 / 11)), (1, (7551 / 44)), (2, (5 / 6)), (6, (2 / 3)), (11, (1 / 6))]

def x7Reduce33D1K2G1C2 : X7Evidence := .floor [(0, (1400 / 11)), (1, (4196 / 33)), (2, (2 / 3)), (6, (2 / 3)), (12, (1 / 6))]

def x7Reduce33D1K2G1C3 : X7Evidence := .floor [(0, (910 / 11)), (1, (10915 / 132)), (2, (1 / 2)), (6, (2 / 3)), (13, (1 / 6))]

def x7Reduce33D1K2G1C4 : X7Evidence := .floor [(0, (420 / 11)), (1, (841 / 22)), (2, (1 / 3)), (6, (2 / 3)), (14, (1 / 6))]

def x7Reduce33D1K2G1C5 : X7Evidence := .floor [(1, (6 / 11)), (5, (1 / 3)), (6, 1), (15, (1 / 3))]

def x7Reduce33D1K2G1C6 : X7Evidence := .floor [(0, (45878427 / 158111074)), (3, (478125 / 14373734)), (4, (2624834 / 7186867)), (6, (2021003 / 14373734)), (15, (645733 / 14373734))]

def x7Reduce33D1K2G1C7 : X7Evidence := .floor [(0, (45878427 / 158111074)), (3, (478125 / 14373734)), (4, (2624834 / 7186867)), (6, (2021003 / 14373734)), (15, (645733 / 14373734))]

def x7Reduce33D1K2G1 : ℕ → X7Evidence
  | 0 => x7Reduce33D1K2G1C0
  | 1 => x7Reduce33D1K2G1C0
  | 2 => x7Reduce33D1K2G1C0
  | 3 => x7Reduce33D1K2G1C0
  | 4 => x7Reduce33D1K2G1C0
  | 5 => x7Reduce33D1K2G1C1
  | 6 => x7Reduce33D1K2G1C2
  | 7 => x7Reduce33D1K2G1C3
  | 8 => x7Reduce33D1K2G1C4
  | 9 => x7Reduce33D1K2G1C5
  | 10 => x7Reduce33D1K2G1C6
  | 11 => x7Reduce33D1K2G1C7
  | _ => .floor []

def x7Reduce33D1K5G1C0 : X7Evidence := .floor [(0, (299859 / 171875)), (1, (280679 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce33D1K5G1C1 : X7Evidence := .floor [(0, (299859 / 171875)), (1, (280679 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce33D1K5G1 : ℕ → X7Evidence
  | 0 => x7Reduce33D1K5G1C0
  | 1 => x7Reduce33D1K5G1C0
  | 2 => x7Reduce33D1K5G1C0
  | 3 => x7Reduce33D1K5G1C0
  | 4 => x7Reduce33D1K5G1C0
  | 5 => x7Reduce33D1K5G1C0
  | 6 => x7Reduce33D1K5G1C0
  | 7 => x7Reduce33D1K5G1C0
  | 8 => x7Reduce33D1K5G1C0
  | 9 => x7Reduce33D1K5G1C0
  | 10 => x7Reduce33D1K5G1C0
  | 11 => x7Reduce33D1K5G1C1
  | _ => .floor []

def x7Reduce33D2K1G2C0 : X7Evidence := .floor [(0, (5670 / 11)), (1, (2061 / 4)), (2, (1 / 2)), (6, (1 / 2)), (10, (1 / 4))]

def x7Reduce33D2K1G2C1 : X7Evidence := .floor [(0, (4935 / 11)), (1, (39473 / 88)), (2, (1 / 4)), (6, (1 / 2)), (11, (1 / 4))]

def x7Reduce33D2K1G2C2 : X7Evidence := .floor [(0, (4200 / 11)), (1, (8401 / 22)), (6, (1 / 2)), (12, (1 / 4))]

def x7Reduce33D2K1G2C3 : X7Evidence := .floor [(0, (2688 / 11)), (1, (5377 / 22)), (4, (1 / 10)), (6, (1 / 2)), (13, (1 / 5))]

def x7Reduce33D2K1G2C4 : X7Evidence := .floor [(0, (1680 / 11)), (1, (3361 / 22)), (4, (1 / 6)), (6, (1 / 2)), (14, (1 / 6))]

def x7Reduce33D2K1G2C5 : X7Evidence := .floor [(0, (960 / 11)), (1, (1921 / 22)), (4, (3 / 14)), (6, (1 / 2)), (15, (1 / 7))]

def x7Reduce33D2K1G2C6 : X7Evidence := .floor [(0, (420 / 11)), (1, (841 / 22)), (4, (1 / 4)), (6, (1 / 2)), (16, (1 / 8))]

def x7Reduce33D2K1G2C7 : X7Evidence := .floor [(1, (1 / 22)), (4, (5 / 18)), (6, (1 / 2)), (17, (1 / 9))]

def x7Reduce33D2K1G2C8 : X7Evidence := .floor [(0, (5697321 / 20656064)), (3, (59375 / 1877824)), (4, (3579371 / 8450208)), (6, (293179 / 1877824)), (17, (645733 / 16900416))]

def x7Reduce33D2K1G2C9 : X7Evidence := .floor [(0, (5697321 / 20656064)), (3, (59375 / 1877824)), (4, (3579371 / 8450208)), (6, (293179 / 1877824)), (17, (645733 / 16900416))]

def x7Reduce33D2K1G2 : ℕ → X7Evidence
  | 0 => x7Reduce33D2K1G2C0
  | 1 => x7Reduce33D2K1G2C0
  | 2 => x7Reduce33D2K1G2C0
  | 3 => x7Reduce33D2K1G2C1
  | 4 => x7Reduce33D2K1G2C2
  | 5 => x7Reduce33D2K1G2C3
  | 6 => x7Reduce33D2K1G2C4
  | 7 => x7Reduce33D2K1G2C5
  | 8 => x7Reduce33D2K1G2C6
  | 9 => x7Reduce33D2K1G2C7
  | 10 => x7Reduce33D2K1G2C8
  | 11 => x7Reduce33D2K1G2C9
  | _ => .floor []

def x7Reduce33D2K1G1C0 : X7Evidence := .floor [(0, (5670 / 11)), (1, (2061 / 4)), (2, (1 / 2)), (6, (1 / 2)), (10, (1 / 4))]

def x7Reduce33D2K1G1C1 : X7Evidence := .floor [(0, (4200 / 11)), (1, (8401 / 22)), (6, (1 / 2)), (11, (1 / 4))]

def x7Reduce33D2K1G1C2 : X7Evidence := .floor [(0, (1680 / 11)), (1, (3361 / 22)), (4, (1 / 6)), (6, (1 / 2)), (12, (1 / 6))]

def x7Reduce33D2K1G1C3 : X7Evidence := .floor [(0, (420 / 11)), (1, (841 / 22)), (4, (1 / 4)), (6, (1 / 2)), (13, (1 / 8))]

def x7Reduce33D2K1G1C4 : X7Evidence := .shell [(0, (2099013 / 137500)), (1, (2133503 / 137500)), (3, (7 / 4))] [[(1, (337 / 1250)), (3, (1 / 4))], [(0, (18891117 / 6793688)), (3, (196875 / 617608)), (4, (5670401 / 1235216)), (5, (1964753 / 1235216)), (7, (4211327 / 617608))], [(1, (8207 / 2750)), (3, (5 / 4)), (5, 1), (6, 1)], [(1, (9 / 22)), (4, (21 / 4)), (5, (17 / 4)), (7, (3 / 2))]]

def x7Reduce33D2K1G1C5 : X7Evidence := .floor [(0, (112 / 11)), (1, (653 / 66)), (4, (13 / 30)), (6, (1 / 6)), (14, (1 / 30))]

def x7Reduce33D2K1G1 : ℕ → X7Evidence
  | 0 => x7Reduce33D2K1G1C0
  | 1 => x7Reduce33D2K1G1C0
  | 2 => x7Reduce33D2K1G1C0
  | 3 => x7Reduce33D2K1G1C1
  | 4 => x7Reduce33D2K1G1C1
  | 5 => x7Reduce33D2K1G1C2
  | 6 => x7Reduce33D2K1G1C2
  | 7 => x7Reduce33D2K1G1C3
  | 8 => x7Reduce33D2K1G1C3
  | 9 => x7Reduce33D2K1G1C4
  | 10 => x7Reduce33D2K1G1C4
  | 11 => x7Reduce33D2K1G1C5
  | _ => .floor []

def x7Reduce33D2K2G2C0 : X7Evidence := .floor [(0, (37800 / 184921)), (4, (4196 / 16811)), (6, (4205 / 16811)), (10, (9 / 67244))]

def x7Reduce33D2K2G2C1 : X7Evidence := .floor [(0, (380698731 / 1863787376)), (3, (28125 / 169435216)), (4, (42274429 / 169435216)), (6, (42386929 / 169435216)), (11, (28125 / 169435216))]

def x7Reduce33D2K2G2C2 : X7Evidence := .floor [(0, (144448731 / 708031126)), (3, (28125 / 64366466)), (4, (16049429 / 64366466)), (6, (16105679 / 64366466)), (12, (28125 / 128732932))]

def x7Reduce33D2K2G2C3 : X7Evidence := .floor [(0, (197096193 / 968337128)), (3, (84375 / 88030648)), (4, (21923287 / 88030648)), (6, (22035787 / 88030648)), (13, (28125 / 88030648))]

def x7Reduce33D2K2G2C4 : X7Evidence := .floor [(0, (26323731 / 130153001)), (3, (28125 / 11832091)), (4, (2936929 / 11832091)), (6, (2965054 / 11832091)), (14, (28125 / 47328364))]

def x7Reduce33D2K2G2C5 : X7Evidence := .floor [(0, (2698731 / 14577376)), (3, (28125 / 1325216)), (4, (314429 / 1325216)), (6, (336929 / 1325216)), (15, (5625 / 1325216))]

def x7Reduce33D2K2G2C6 : X7Evidence := .floor [(0, (62070813 / 316222148)), (3, (646875 / 28747468)), (4, (1775623 / 7186867)), (6, (6961867 / 28747468)), (15, (28125 / 28747468))]

def x7Reduce33D2K2G2C7 : X7Evidence := .floor [(0, (62070813 / 316222148)), (3, (646875 / 28747468)), (4, (1775623 / 7186867)), (6, (6961867 / 28747468)), (15, (28125 / 28747468))]

def x7Reduce33D2K2G2 : ℕ → X7Evidence
  | 0 => x7Reduce33D2K2G2C0
  | 1 => x7Reduce33D2K2G2C0
  | 2 => x7Reduce33D2K2G2C0
  | 3 => x7Reduce33D2K2G2C0
  | 4 => x7Reduce33D2K2G2C0
  | 5 => x7Reduce33D2K2G2C1
  | 6 => x7Reduce33D2K2G2C2
  | 7 => x7Reduce33D2K2G2C3
  | 8 => x7Reduce33D2K2G2C4
  | 9 => x7Reduce33D2K2G2C5
  | 10 => x7Reduce33D2K2G2C6
  | 11 => x7Reduce33D2K2G2C7
  | _ => .floor []

def x7Reduce33D2K2G1C0 : X7Evidence := .floor [(0, (37800 / 184921)), (4, (4196 / 16811)), (6, (4205 / 16811)), (10, (9 / 67244))]

def x7Reduce33D2K2G1C1 : X7Evidence := .floor [(0, (144448731 / 708031126)), (3, (28125 / 64366466)), (4, (16049429 / 64366466)), (6, (16105679 / 64366466)), (11, (28125 / 128732932))]

def x7Reduce33D2K2G1C2 : X7Evidence := .floor [(0, (26323731 / 130153001)), (3, (28125 / 11832091)), (4, (2936929 / 11832091)), (6, (2965054 / 11832091)), (12, (28125 / 47328364))]

def x7Reduce33D2K2G1C3 : X7Evidence := .shell [(0, (2099013 / 137500)), (1, (2133503 / 137500)), (3, (7 / 4))] [[(1, (337 / 1250)), (3, (1 / 4))], [(0, (18891117 / 6793688)), (3, (196875 / 617608)), (4, (6905617 / 1235216)), (5, (5670401 / 1235216)), (7, (4211327 / 617608))], [(1, (63 / 88)), (5, (5 / 8)), (6, (27 / 8)), (7, (33 / 4))], [(1, (9 / 22)), (4, (9 / 4)), (5, (21 / 4)), (7, (3 / 2))]]

def x7Reduce33D2K2G1C4 : X7Evidence := .floor [(0, (9148167 / 45529682)), (3, (40625 / 4139062)), (4, (515039 / 2069531)), (6, (1020703 / 4139062)), (13, (3125 / 8278124))]

def x7Reduce33D2K2G1 : ℕ → X7Evidence
  | 0 => x7Reduce33D2K2G1C0
  | 1 => x7Reduce33D2K2G1C0
  | 2 => x7Reduce33D2K2G1C0
  | 3 => x7Reduce33D2K2G1C0
  | 4 => x7Reduce33D2K2G1C0
  | 5 => x7Reduce33D2K2G1C1
  | 6 => x7Reduce33D2K2G1C1
  | 7 => x7Reduce33D2K2G1C2
  | 8 => x7Reduce33D2K2G1C2
  | 9 => x7Reduce33D2K2G1C3
  | 10 => x7Reduce33D2K2G1C3
  | 11 => x7Reduce33D2K2G1C4
  | _ => .floor []

def x7Reduce33D3K1G3C0 : X7Evidence := .floor [(0, (3920 / 11)), (1, (11756 / 33)), (6, (1 / 3)), (10, (1 / 6))]

def x7Reduce33D3K1G3C1 : X7Evidence := .floor [(0, (2240 / 11)), (1, (6716 / 33)), (4, (1 / 9)), (6, (1 / 3)), (11, (1 / 9))]

def x7Reduce33D3K1G3C2 : X7Evidence := .floor [(0, (1400 / 11)), (1, (4196 / 33)), (4, (1 / 6)), (6, (1 / 3)), (12, (1 / 12))]

def x7Reduce33D3K1G3C3 : X7Evidence := .floor [(0, (896 / 11)), (1, (244 / 3)), (4, (1 / 5)), (6, (1 / 3)), (13, (1 / 15))]

def x7Reduce33D3K1G3C4 : X7Evidence := .floor [(0, (560 / 11)), (1, (1676 / 33)), (4, (2 / 9)), (6, (1 / 3)), (14, (1 / 18))]

def x7Reduce33D3K1G3C5 : X7Evidence := .floor [(0, (320 / 11)), (1, (956 / 33)), (4, (5 / 21)), (6, (1 / 3)), (15, (1 / 21))]

def x7Reduce33D3K1G3C6 : X7Evidence := .floor [(0, (140 / 11)), (1, (416 / 33)), (4, (1 / 4)), (6, (1 / 3)), (16, (1 / 24))]

def x7Reduce33D3K1G3C7 : X7Evidence := .floor [(0, (57116 / 509817)), (3, (12500 / 973287)), (4, (2246003 / 8759583)), (6, (1 / 3)), (17, (336929 / 8759583))]

def x7Reduce33D3K1G3C8 : X7Evidence := .floor [(0, (2298919 / 10328032)), (3, (71875 / 2816736)), (4, (3888175 / 12675312)), (6, (200661 / 938912)), (17, (336929 / 25350624))]

def x7Reduce33D3K1G3C9 : X7Evidence := .floor [(0, (2298919 / 10328032)), (3, (71875 / 2816736)), (4, (3888175 / 12675312)), (6, (200661 / 938912)), (17, (336929 / 25350624))]

def x7Reduce33D3K1G3 : ℕ → X7Evidence
  | 0 => x7Reduce33D3K1G3C0
  | 1 => x7Reduce33D3K1G3C0
  | 2 => x7Reduce33D3K1G3C0
  | 3 => x7Reduce33D3K1G3C1
  | 4 => x7Reduce33D3K1G3C2
  | 5 => x7Reduce33D3K1G3C3
  | 6 => x7Reduce33D3K1G3C4
  | 7 => x7Reduce33D3K1G3C5
  | 8 => x7Reduce33D3K1G3C6
  | 9 => x7Reduce33D3K1G3C7
  | 10 => x7Reduce33D3K1G3C8
  | 11 => x7Reduce33D3K1G3C9
  | _ => .floor []

def x7Reduce33D3K1G1C0 : X7Evidence := .floor [(0, (2240 / 11)), (1, (6716 / 33)), (4, (1 / 9)), (6, (1 / 3)), (10, (1 / 9))]

def x7Reduce33D3K1G1C1 : X7Evidence := .floor [(0, (560 / 11)), (1, (1676 / 33)), (4, (2 / 9)), (6, (1 / 3)), (11, (1 / 18))]

def x7Reduce33D3K1G1C2 : X7Evidence := .floor [(0, (57116 / 509817)), (3, (12500 / 973287)), (4, (2246003 / 8759583)), (6, (1 / 3)), (12, (336929 / 8759583))]

def x7Reduce33D3K1G1C3 : X7Evidence := .floor [(0, (2298919 / 10328032)), (3, (71875 / 2816736)), (4, (3888175 / 12675312)), (6, (200661 / 938912)), (12, (336929 / 25350624))]

def x7Reduce33D3K1G1 : ℕ → X7Evidence
  | 0 => x7Reduce33D3K1G1C0
  | 1 => x7Reduce33D3K1G1C0
  | 2 => x7Reduce33D3K1G1C0
  | 3 => x7Reduce33D3K1G1C0
  | 4 => x7Reduce33D3K1G1C1
  | 5 => x7Reduce33D3K1G1C1
  | 6 => x7Reduce33D3K1G1C1
  | 7 => x7Reduce33D3K1G1C2
  | 8 => x7Reduce33D3K1G1C2
  | 9 => x7Reduce33D3K1G1C2
  | 10 => x7Reduce33D3K1G1C3
  | 11 => x7Reduce33D3K1G1C3
  | _ => .floor []

def x7Reduce33D4K1G4C0 : X7Evidence := .floor [(0, (53463 / 261548)), (3, (3125 / 16477524)), (4, (1029064 / 4119381)), (6, (1 / 4)), (10, (3125 / 32955048))]

def x7Reduce33D4K1G4C1 : X7Evidence := .floor [(0, (3042837 / 14893252)), (3, (3125 / 9477524)), (4, (7101893 / 28432572)), (6, (1 / 4)), (11, (3125 / 28432572))]

def x7Reduce33D4K1G4C2 : X7Evidence := .floor [(0, (639279 / 3131084)), (3, (3125 / 5977524)), (4, (2985637 / 11955048)), (6, (1 / 4)), (12, (3125 / 23910096))]

def x7Reduce33D4K1G4C3 : X7Evidence := .floor [(0, (46031 / 225676)), (3, (3125 / 3877524)), (4, (968131 / 3877524)), (6, (1 / 4)), (13, (625 / 3877524))]

def x7Reduce33D4K1G4C4 : X7Evidence := .floor [(0, (792837 / 3893252)), (3, (3125 / 2477524)), (4, (927509 / 3716286)), (6, (1 / 4)), (14, (3125 / 14865144))]

def x7Reduce33D4K1G4C5 : X7Evidence := .floor [(0, (1099953 / 5417588)), (3, (3125 / 1477524)), (4, (2579417 / 10342668)), (6, (1 / 4)), (15, (3125 / 10342668))]

def x7Reduce33D4K1G4C6 : X7Evidence := .floor [(0, (25593 / 127028)), (3, (3125 / 727524)), (4, (724399 / 2910096)), (6, (1 / 4)), (16, (3125 / 5820192))]

def x7Reduce33D4K1G4C7 : X7Evidence := .floor [(0, (128511 / 679756)), (3, (9375 / 432572)), (4, (318179 / 1297716)), (6, (1 / 4)), (17, (3125 / 1297716))]

def x7Reduce33D4K1G4C8 : X7Evidence := .floor [(0, (8096193 / 41312128)), (3, (84375 / 3755648)), (4, (466331 / 1877824)), (6, (910787 / 3755648)), (17, (3125 / 3755648))]

def x7Reduce33D4K1G4C9 : X7Evidence := .floor [(0, (8096193 / 41312128)), (3, (84375 / 3755648)), (4, (466331 / 1877824)), (6, (910787 / 3755648)), (17, (3125 / 3755648))]

def x7Reduce33D4K1G4 : ℕ → X7Evidence
  | 0 => x7Reduce33D4K1G4C0
  | 1 => x7Reduce33D4K1G4C0
  | 2 => x7Reduce33D4K1G4C0
  | 3 => x7Reduce33D4K1G4C1
  | 4 => x7Reduce33D4K1G4C2
  | 5 => x7Reduce33D4K1G4C3
  | 6 => x7Reduce33D4K1G4C4
  | 7 => x7Reduce33D4K1G4C5
  | 8 => x7Reduce33D4K1G4C6
  | 9 => x7Reduce33D4K1G4C7
  | 10 => x7Reduce33D4K1G4C8
  | 11 => x7Reduce33D4K1G4C9
  | _ => .floor []

def x7Reduce33D5K1G5C0 : X7Evidence := .floor [(0, (299859 / 171875)), (1, (280679 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce33D5K1G5C1 : X7Evidence := .floor [(0, (299859 / 171875)), (1, (280679 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce33D5K1G5C2 : X7Evidence := .floor [(0, (299859 / 171875)), (1, (280679 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce33D5K1G5C3 : X7Evidence := .floor [(0, (299859 / 171875)), (1, (280679 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce33D5K1G5C4 : X7Evidence := .floor [(0, (299859 / 171875)), (1, (280679 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce33D5K1G5C5 : X7Evidence := .floor [(0, (299859 / 171875)), (1, (280679 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce33D5K1G5C6 : X7Evidence := .floor [(0, (299859 / 171875)), (1, (280679 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce33D5K1G5C7 : X7Evidence := .floor [(0, (299859 / 171875)), (1, (280679 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce33D5K1G5C8 : X7Evidence := .floor [(0, (299859 / 171875)), (1, (280679 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce33D5K1G5C9 : X7Evidence := .floor [(0, (299859 / 171875)), (1, (280679 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce33D5K1G5 : ℕ → X7Evidence
  | 0 => x7Reduce33D5K1G5C0
  | 1 => x7Reduce33D5K1G5C0
  | 2 => x7Reduce33D5K1G5C0
  | 3 => x7Reduce33D5K1G5C1
  | 4 => x7Reduce33D5K1G5C2
  | 5 => x7Reduce33D5K1G5C3
  | 6 => x7Reduce33D5K1G5C4
  | 7 => x7Reduce33D5K1G5C5
  | 8 => x7Reduce33D5K1G5C6
  | 9 => x7Reduce33D5K1G5C7
  | 10 => x7Reduce33D5K1G5C8
  | 11 => x7Reduce33D5K1G5C9
  | _ => .floor []

def x7Reduce33D5K1G1C0 : X7Evidence := .floor [(0, (299859 / 171875)), (1, (280679 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce33D5K1G1C1 : X7Evidence := .floor [(0, (299859 / 171875)), (1, (280679 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce33D5K1G1C2 : X7Evidence := .floor [(0, (299859 / 171875)), (1, (280679 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce33D5K1G1 : ℕ → X7Evidence
  | 0 => x7Reduce33D5K1G1C0
  | 1 => x7Reduce33D5K1G1C0
  | 2 => x7Reduce33D5K1G1C0
  | 3 => x7Reduce33D5K1G1C0
  | 4 => x7Reduce33D5K1G1C0
  | 5 => x7Reduce33D5K1G1C0
  | 6 => x7Reduce33D5K1G1C1
  | 7 => x7Reduce33D5K1G1C1
  | 8 => x7Reduce33D5K1G1C1
  | 9 => x7Reduce33D5K1G1C1
  | 10 => x7Reduce33D5K1G1C1
  | 11 => x7Reduce33D5K1G1C2
  | _ => .floor []

def x7Reduce33Cases : X7Type → ℕ → X7Evidence
  | ⟨1, 2, 0⟩ => x7Reduce33D1K2G1
  | ⟨1, 5, 0⟩ => x7Reduce33D1K5G1
  | ⟨2, 1, 0⟩ => x7Reduce33D2K1G2
  | ⟨2, 1, 1⟩ => x7Reduce33D2K1G1
  | ⟨2, 2, 0⟩ => x7Reduce33D2K2G2
  | ⟨2, 2, 1⟩ => x7Reduce33D2K2G1
  | ⟨3, 1, 0⟩ => x7Reduce33D3K1G3
  | ⟨3, 1, 1⟩ => x7Reduce33D3K1G1
  | ⟨3, 1, 2⟩ => x7Reduce33D3K1G1
  | ⟨4, 1, 0⟩ => x7Reduce33D4K1G4
  | ⟨5, 1, 0⟩ => x7Reduce33D5K1G5
  | ⟨5, 1, 1⟩ => x7Reduce33D5K1G1
  | ⟨5, 1, 2⟩ => x7Reduce33D5K1G1
  | ⟨5, 1, 3⟩ => x7Reduce33D5K1G1
  | ⟨5, 1, 4⟩ => x7Reduce33D5K1G1
  | _ => fun _ => .floor []

theorem x7Reduce33Cases_ok : ∀ ty ∈ x7NonSurvivors, ∀ q ≤ 11,
    (x7Reduce33Cases ty q).ok x7Reduce33Cell ty q = true := by
  intro ty hty q hq
  simp only [x7NonSurvivors, List.mem_cons, List.not_mem_nil, or_false] at hty
  rcases hty with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> interval_cases q <;> decide +kernel

def x7Reduce33Strip : X7Strip x7NonSurvivors := ⟨x7Reduce33Cell, x7Reduce33Cases, x7Reduce33Cases_ok⟩

end Erdos361.Certificates.Row24Signed
