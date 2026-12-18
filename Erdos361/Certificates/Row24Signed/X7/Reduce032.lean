module

public import Erdos361.Certificates.Row24Signed.X7Checker
import Mathlib.Tactic.IntervalCases

/-! # Donor cuts for the lower packing reduction -/

@[expose] public section

namespace Erdos361.Certificates.Row24Signed

def x7Reduce32Cell : Cell := ⟨(6709 / 15120), (13429 / 30240), (-1 / 8), (1 / 2), (-1153541 / 5500000), (4914 / 6875), 0⟩

def x7Reduce32D1K2G1C0 : X7Evidence := .floor [(0, (39690 / 92521)), (2, 1), (4, (7121 / 16822)), (6, (8841 / 16822)), (10, (215 / 8411))]

def x7Reduce32D1K2G1C1 : X7Evidence := .floor [(0, (7551 / 44)), (1, (3771 / 22)), (2, (5 / 6)), (6, (2 / 3)), (11, (1 / 6))]

def x7Reduce32D1K2G1C2 : X7Evidence := .floor [(0, (4196 / 33)), (1, (4192 / 33)), (2, (2 / 3)), (6, (2 / 3)), (12, (1 / 6))]

def x7Reduce32D1K2G1C3 : X7Evidence := .floor [(0, (10915 / 132)), (1, (5455 / 66)), (2, (1 / 2)), (6, (2 / 3)), (13, (1 / 6))]

def x7Reduce32D1K2G1C4 : X7Evidence := .floor [(0, (841 / 22)), (1, (421 / 11)), (2, (1 / 3)), (6, (2 / 3)), (14, (1 / 6))]

def x7Reduce32D1K2G1C5 : X7Evidence := .floor [(1, (1008 / 1969)), (2, (12 / 895)), (5, (823 / 2685)), (6, (871 / 895)), (15, (859 / 2685))]

def x7Reduce32D1K2G1C6 : X7Evidence := .floor [(0, (45878427 / 164493494)), (3, (478125 / 7476977)), (4, (5401733 / 14953954)), (6, (1942993 / 14953954)), (15, (345874 / 7476977))]

def x7Reduce32D1K2G1C7 : X7Evidence := .floor [(0, (45878427 / 164493494)), (3, (478125 / 7476977)), (4, (5401733 / 14953954)), (6, (1942993 / 14953954)), (15, (345874 / 7476977))]

def x7Reduce32D1K2G1 : ℕ → X7Evidence
  | 0 => x7Reduce32D1K2G1C0
  | 1 => x7Reduce32D1K2G1C0
  | 2 => x7Reduce32D1K2G1C0
  | 3 => x7Reduce32D1K2G1C0
  | 4 => x7Reduce32D1K2G1C0
  | 5 => x7Reduce32D1K2G1C1
  | 6 => x7Reduce32D1K2G1C2
  | 7 => x7Reduce32D1K2G1C3
  | 8 => x7Reduce32D1K2G1C4
  | 9 => x7Reduce32D1K2G1C5
  | 10 => x7Reduce32D1K2G1C6
  | 11 => x7Reduce32D1K2G1C7
  | _ => .floor []

def x7Reduce32D1K5G1C0 : X7Evidence := .floor [(0, (280679 / 171875)), (1, (261499 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce32D1K5G1C1 : X7Evidence := .floor [(0, (280679 / 171875)), (1, (261499 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce32D1K5G1 : ℕ → X7Evidence
  | 0 => x7Reduce32D1K5G1C0
  | 1 => x7Reduce32D1K5G1C0
  | 2 => x7Reduce32D1K5G1C0
  | 3 => x7Reduce32D1K5G1C0
  | 4 => x7Reduce32D1K5G1C0
  | 5 => x7Reduce32D1K5G1C0
  | 6 => x7Reduce32D1K5G1C0
  | 7 => x7Reduce32D1K5G1C0
  | 8 => x7Reduce32D1K5G1C0
  | 9 => x7Reduce32D1K5G1C0
  | 10 => x7Reduce32D1K5G1C0
  | 11 => x7Reduce32D1K5G1C1
  | _ => .floor []

def x7Reduce32D2K1G2C0 : X7Evidence := .floor [(0, (2061 / 4)), (1, (11331 / 22)), (2, (1 / 2)), (6, (1 / 2)), (10, (1 / 4))]

def x7Reduce32D2K1G2C1 : X7Evidence := .floor [(0, (39473 / 88)), (1, (19733 / 44)), (2, (1 / 4)), (6, (1 / 2)), (11, (1 / 4))]

def x7Reduce32D2K1G2C2 : X7Evidence := .floor [(0, (8401 / 22)), (1, (4201 / 11)), (6, (1 / 2)), (12, (1 / 4))]

def x7Reduce32D2K1G2C3 : X7Evidence := .floor [(0, (5377 / 22)), (1, (2689 / 11)), (4, (1 / 10)), (6, (1 / 2)), (13, (1 / 5))]

def x7Reduce32D2K1G2C4 : X7Evidence := .floor [(0, (3361 / 22)), (1, (1681 / 11)), (4, (1 / 6)), (6, (1 / 2)), (14, (1 / 6))]

def x7Reduce32D2K1G2C5 : X7Evidence := .floor [(0, (1921 / 22)), (1, (961 / 11)), (4, (3 / 14)), (6, (1 / 2)), (15, (1 / 7))]

def x7Reduce32D2K1G2C6 : X7Evidence := .floor [(0, (841 / 22)), (1, (421 / 11)), (4, (1 / 4)), (6, (1 / 2)), (16, (1 / 8))]

def x7Reduce32D2K1G2C7 : X7Evidence := .floor [(0, (1 / 22)), (1, (1 / 11)), (4, (5 / 18)), (6, (1 / 2)), (17, (1 / 9))]

def x7Reduce32D2K1G2C8 : X7Evidence := .floor [(0, (5697321 / 21521434)), (3, (59375 / 978247)), (4, (7420727 / 17608446)), (6, (286499 / 1956494)), (17, (345874 / 8804223))]

def x7Reduce32D2K1G2C9 : X7Evidence := .floor [(0, (5697321 / 21521434)), (3, (59375 / 978247)), (4, (7420727 / 17608446)), (6, (286499 / 1956494)), (17, (345874 / 8804223))]

def x7Reduce32D2K1G2 : ℕ → X7Evidence
  | 0 => x7Reduce32D2K1G2C0
  | 1 => x7Reduce32D2K1G2C0
  | 2 => x7Reduce32D2K1G2C0
  | 3 => x7Reduce32D2K1G2C1
  | 4 => x7Reduce32D2K1G2C2
  | 5 => x7Reduce32D2K1G2C3
  | 6 => x7Reduce32D2K1G2C4
  | 7 => x7Reduce32D2K1G2C5
  | 8 => x7Reduce32D2K1G2C6
  | 9 => x7Reduce32D2K1G2C7
  | 10 => x7Reduce32D2K1G2C8
  | 11 => x7Reduce32D2K1G2C9
  | _ => .floor []

def x7Reduce32D2K1G1C0 : X7Evidence := .floor [(0, (2061 / 4)), (1, (11331 / 22)), (2, (1 / 2)), (6, (1 / 2)), (10, (1 / 4))]

def x7Reduce32D2K1G1C1 : X7Evidence := .floor [(0, (8401 / 22)), (1, (4201 / 11)), (6, (1 / 2)), (11, (1 / 4))]

def x7Reduce32D2K1G1C2 : X7Evidence := .floor [(0, (3361 / 22)), (1, (1681 / 11)), (4, (1 / 6)), (6, (1 / 2)), (12, (1 / 6))]

def x7Reduce32D2K1G1C3 : X7Evidence := .floor [(0, (841 / 22)), (1, (421 / 11)), (4, (1 / 4)), (6, (1 / 2)), (13, (1 / 8))]

def x7Reduce32D2K1G1C4 : X7Evidence := .shell [(0, (2133503 / 137500)), (1, (2167993 / 137500)), (3, (7 / 4))] [[(1, (337 / 1250)), (3, (1 / 4))], [(0, (18891117 / 6990478)), (3, (196875 / 317749)), (4, (5643481 / 1270996)), (5, (1830493 / 1270996)), (7, (4524487 / 635498))], [(1, (8207 / 2750)), (3, (5 / 4)), (5, 1), (6, 1)], [(1, (3780 / 9251)), (2, (9 / 841)), (4, (17679 / 3364)), (5, (14315 / 3364)), (7, (2505 / 1682))]]

def x7Reduce32D2K1G1C5 : X7Evidence := .floor [(0, (653 / 66)), (1, (317 / 33)), (4, (13 / 30)), (6, (1 / 6)), (14, (1 / 30))]

def x7Reduce32D2K1G1 : ℕ → X7Evidence
  | 0 => x7Reduce32D2K1G1C0
  | 1 => x7Reduce32D2K1G1C0
  | 2 => x7Reduce32D2K1G1C0
  | 3 => x7Reduce32D2K1G1C1
  | 4 => x7Reduce32D2K1G1C1
  | 5 => x7Reduce32D2K1G1C2
  | 6 => x7Reduce32D2K1G1C2
  | 7 => x7Reduce32D2K1G1C3
  | 8 => x7Reduce32D2K1G1C3
  | 9 => x7Reduce32D2K1G1C4
  | 10 => x7Reduce32D2K1G1C4
  | 11 => x7Reduce32D2K1G1C5
  | _ => .floor []

def x7Reduce32D2K2G2C0 : X7Evidence := .floor [(0, (18900 / 92521)), (4, (2096 / 8411)), (6, (2105 / 8411)), (10, (9 / 33644))]

def x7Reduce32D2K2G2C1 : X7Evidence := .floor [(0, (380698731 / 1866380956)), (3, (28125 / 84835498)), (4, (42248999 / 169670996)), (6, (42473999 / 169670996)), (11, (28125 / 84835498))]

def x7Reduce32D2K2G2C2 : X7Evidence := .floor [(0, (144448731 / 709868456)), (3, (28125 / 32266748)), (4, (16048999 / 64533496)), (6, (16161499 / 64533496)), (12, (28125 / 64533496))]

def x7Reduce32D2K2G2C3 : X7Evidence := .floor [(0, (197096193 / 973092868)), (3, (84375 / 44231494)), (4, (21946997 / 88462988)), (6, (22171997 / 88462988)), (13, (28125 / 44231494))]

def x7Reduce32D2K2G2C4 : X7Evidence := .floor [(0, (26323731 / 131612206)), (3, (28125 / 5982373)), (4, (2948999 / 11964746)), (6, (3005249 / 11964746)), (14, (28125 / 23929492))]

def x7Reduce32D2K2G2C5 : X7Evidence := .floor [(0, (2698731 / 15960956)), (3, (28125 / 725498)), (4, (328999 / 1450996)), (6, (373999 / 1450996)), (15, (5625 / 725498))]

def x7Reduce32D2K2G2C6 : X7Evidence := .floor [(0, (62070813 / 328986988)), (3, (646875 / 14953954)), (4, (7308227 / 29907908)), (6, (7026977 / 29907908)), (15, (28125 / 14953954))]

def x7Reduce32D2K2G2C7 : X7Evidence := .floor [(0, (62070813 / 328986988)), (3, (646875 / 14953954)), (4, (7308227 / 29907908)), (6, (7026977 / 29907908)), (15, (28125 / 14953954))]

def x7Reduce32D2K2G2 : ℕ → X7Evidence
  | 0 => x7Reduce32D2K2G2C0
  | 1 => x7Reduce32D2K2G2C0
  | 2 => x7Reduce32D2K2G2C0
  | 3 => x7Reduce32D2K2G2C0
  | 4 => x7Reduce32D2K2G2C0
  | 5 => x7Reduce32D2K2G2C1
  | 6 => x7Reduce32D2K2G2C2
  | 7 => x7Reduce32D2K2G2C3
  | 8 => x7Reduce32D2K2G2C4
  | 9 => x7Reduce32D2K2G2C5
  | 10 => x7Reduce32D2K2G2C6
  | 11 => x7Reduce32D2K2G2C7
  | _ => .floor []

def x7Reduce32D2K2G1C0 : X7Evidence := .floor [(0, (18900 / 92521)), (4, (2096 / 8411)), (6, (2105 / 8411)), (10, (9 / 33644))]

def x7Reduce32D2K2G1C1 : X7Evidence := .floor [(0, (144448731 / 709868456)), (3, (28125 / 32266748)), (4, (16048999 / 64533496)), (6, (16161499 / 64533496)), (11, (28125 / 64533496))]

def x7Reduce32D2K2G1C2 : X7Evidence := .floor [(0, (26323731 / 131612206)), (3, (28125 / 5982373)), (4, (2948999 / 11964746)), (6, (3005249 / 11964746)), (12, (28125 / 23929492))]

def x7Reduce32D2K2G1C3 : X7Evidence := .shell [(0, (2133503 / 137500)), (1, (2167993 / 137500)), (3, (7 / 4))] [[(1, (337 / 1250)), (3, (1 / 4))], [(0, (18891117 / 6990478)), (3, (196875 / 317749)), (4, (6914477 / 1270996)), (5, (5643481 / 1270996)), (7, (4524487 / 635498))], [(1, (6615 / 9152)), (2, (63 / 3328)), (5, (4223 / 6656)), (6, (22401 / 6656)), (7, (27267 / 3328))], [(1, (3780 / 9251)), (2, (9 / 841)), (4, (7587 / 3364)), (5, (17679 / 3364)), (7, (2505 / 1682))]]

def x7Reduce32D2K2G1C4 : X7Evidence := .floor [(0, (9148167 / 46334992)), (3, (40625 / 2106136)), (4, (1043693 / 4212272)), (6, (1024943 / 4212272)), (13, (3125 / 4212272))]

def x7Reduce32D2K2G1 : ℕ → X7Evidence
  | 0 => x7Reduce32D2K2G1C0
  | 1 => x7Reduce32D2K2G1C0
  | 2 => x7Reduce32D2K2G1C0
  | 3 => x7Reduce32D2K2G1C0
  | 4 => x7Reduce32D2K2G1C0
  | 5 => x7Reduce32D2K2G1C1
  | 6 => x7Reduce32D2K2G1C1
  | 7 => x7Reduce32D2K2G1C2
  | 8 => x7Reduce32D2K2G1C2
  | 9 => x7Reduce32D2K2G1C3
  | 10 => x7Reduce32D2K2G1C3
  | 11 => x7Reduce32D2K2G1C4
  | _ => .floor []

def x7Reduce32D3K1G3C0 : X7Evidence := .floor [(0, (11756 / 33)), (1, (11752 / 33)), (6, (1 / 3)), (10, (1 / 6))]

def x7Reduce32D3K1G3C1 : X7Evidence := .floor [(0, (6716 / 33)), (1, (6712 / 33)), (4, (1 / 9)), (6, (1 / 3)), (11, (1 / 9))]

def x7Reduce32D3K1G3C2 : X7Evidence := .floor [(0, (4196 / 33)), (1, (4192 / 33)), (4, (1 / 6)), (6, (1 / 3)), (12, (1 / 12))]

def x7Reduce32D3K1G3C3 : X7Evidence := .floor [(0, (244 / 3)), (1, (2680 / 33)), (4, (1 / 5)), (6, (1 / 3)), (13, (1 / 15))]

def x7Reduce32D3K1G3C4 : X7Evidence := .floor [(0, (1676 / 33)), (1, (152 / 3)), (4, (2 / 9)), (6, (1 / 3)), (14, (1 / 18))]

def x7Reduce32D3K1G3C5 : X7Evidence := .floor [(0, (956 / 33)), (1, (952 / 33)), (4, (5 / 21)), (6, (1 / 3)), (15, (1 / 21))]

def x7Reduce32D3K1G3C6 : X7Evidence := .floor [(0, (416 / 33)), (1, (412 / 33)), (4, (1 / 4)), (6, (1 / 3)), (16, (1 / 24))]

def x7Reduce32D3K1G3C7 : X7Evidence := .floor [(0, (57116 / 548427)), (3, (25000 / 1046997)), (4, (2392993 / 9422973)), (6, (1 / 3)), (17, (373999 / 9422973))]

def x7Reduce32D3K1G3C8 : X7Evidence := .floor [(0, (2298919 / 10760717)), (3, (143750 / 2934741)), (4, (8056225 / 26412669)), (6, (201416 / 978247)), (17, (373999 / 26412669))]

def x7Reduce32D3K1G3C9 : X7Evidence := .floor [(0, (2298919 / 10760717)), (3, (143750 / 2934741)), (4, (8056225 / 26412669)), (6, (201416 / 978247)), (17, (373999 / 26412669))]

def x7Reduce32D3K1G3 : ℕ → X7Evidence
  | 0 => x7Reduce32D3K1G3C0
  | 1 => x7Reduce32D3K1G3C0
  | 2 => x7Reduce32D3K1G3C0
  | 3 => x7Reduce32D3K1G3C1
  | 4 => x7Reduce32D3K1G3C2
  | 5 => x7Reduce32D3K1G3C3
  | 6 => x7Reduce32D3K1G3C4
  | 7 => x7Reduce32D3K1G3C5
  | 8 => x7Reduce32D3K1G3C6
  | 9 => x7Reduce32D3K1G3C7
  | 10 => x7Reduce32D3K1G3C8
  | 11 => x7Reduce32D3K1G3C9
  | _ => .floor []

def x7Reduce32D3K1G1C0 : X7Evidence := .floor [(0, (6716 / 33)), (1, (6712 / 33)), (4, (1 / 9)), (6, (1 / 3)), (10, (1 / 9))]

def x7Reduce32D3K1G1C1 : X7Evidence := .floor [(0, (1676 / 33)), (1, (152 / 3)), (4, (2 / 9)), (6, (1 / 3)), (11, (1 / 18))]

def x7Reduce32D3K1G1C2 : X7Evidence := .floor [(0, (57116 / 548427)), (3, (25000 / 1046997)), (4, (2392993 / 9422973)), (6, (1 / 3)), (12, (373999 / 9422973))]

def x7Reduce32D3K1G1C3 : X7Evidence := .floor [(0, (2298919 / 10760717)), (3, (143750 / 2934741)), (4, (8056225 / 26412669)), (6, (201416 / 978247)), (12, (373999 / 26412669))]

def x7Reduce32D3K1G1 : ℕ → X7Evidence
  | 0 => x7Reduce32D3K1G1C0
  | 1 => x7Reduce32D3K1G1C0
  | 2 => x7Reduce32D3K1G1C0
  | 3 => x7Reduce32D3K1G1C0
  | 4 => x7Reduce32D3K1G1C1
  | 5 => x7Reduce32D3K1G1C1
  | 6 => x7Reduce32D3K1G1C1
  | 7 => x7Reduce32D3K1G1C2
  | 8 => x7Reduce32D3K1G1C2
  | 9 => x7Reduce32D3K1G1C2
  | 10 => x7Reduce32D3K1G1C3
  | 11 => x7Reduce32D3K1G1C3
  | _ => .floor []

def x7Reduce32D4K1G4C0 : X7Evidence := .floor [(0, (160389 / 785164)), (3, (3125 / 8244222)), (4, (4115861 / 16488444)), (6, (1 / 4)), (10, (3125 / 16488444))]

def x7Reduce32D4K1G4C1 : X7Evidence := .floor [(0, (3042837 / 14910412)), (3, (3125 / 4744222)), (4, (7103833 / 28465332)), (6, (1 / 4)), (11, (3125 / 14232666))]

def x7Reduce32D4K1G4C2 : X7Evidence := .floor [(0, (639279 / 3136804)), (3, (3125 / 2994222)), (4, (746993 / 2994222)), (6, (1 / 4)), (12, (3125 / 11976888))]

def x7Reduce32D4K1G4C3 : X7Evidence := .floor [(0, (414279 / 2036804)), (3, (3125 / 1944222)), (4, (969611 / 3888444)), (6, (1 / 4)), (13, (625 / 1944222))]

def x7Reduce32D4K1G4C4 : X7Evidence := .floor [(0, (792837 / 3910412)), (3, (3125 / 1244222)), (4, (1860083 / 7465332)), (6, (1 / 4)), (14, (3125 / 7465332))]

def x7Reduce32D4K1G4C5 : X7Evidence := .floor [(0, (1099953 / 5457628)), (3, (3125 / 744222)), (4, (2592277 / 10419108)), (6, (1 / 4)), (15, (3125 / 5209554))]

def x7Reduce32D4K1G4C6 : X7Evidence := .floor [(0, (76779 / 386804)), (3, (3125 / 369222)), (4, (366097 / 1476888)), (6, (1 / 4)), (16, (3125 / 2953776))]

def x7Reduce32D4K1G4C7 : X7Evidence := .floor [(0, (128511 / 731236)), (3, (9375 / 232666)), (4, (336499 / 1395996)), (6, (1 / 4)), (17, (3125 / 697998))]

def x7Reduce32D4K1G4C8 : X7Evidence := .floor [(0, (8096193 / 43042868)), (3, (84375 / 1956494)), (4, (965747 / 3912988)), (6, (921997 / 3912988)), (17, (3125 / 1956494))]

def x7Reduce32D4K1G4C9 : X7Evidence := .floor [(0, (8096193 / 43042868)), (3, (84375 / 1956494)), (4, (965747 / 3912988)), (6, (921997 / 3912988)), (17, (3125 / 1956494))]

def x7Reduce32D4K1G4 : ℕ → X7Evidence
  | 0 => x7Reduce32D4K1G4C0
  | 1 => x7Reduce32D4K1G4C0
  | 2 => x7Reduce32D4K1G4C0
  | 3 => x7Reduce32D4K1G4C1
  | 4 => x7Reduce32D4K1G4C2
  | 5 => x7Reduce32D4K1G4C3
  | 6 => x7Reduce32D4K1G4C4
  | 7 => x7Reduce32D4K1G4C5
  | 8 => x7Reduce32D4K1G4C6
  | 9 => x7Reduce32D4K1G4C7
  | 10 => x7Reduce32D4K1G4C8
  | 11 => x7Reduce32D4K1G4C9
  | _ => .floor []

def x7Reduce32D5K1G5C0 : X7Evidence := .floor [(0, (280679 / 171875)), (1, (261499 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce32D5K1G5C1 : X7Evidence := .floor [(0, (280679 / 171875)), (1, (261499 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce32D5K1G5C2 : X7Evidence := .floor [(0, (280679 / 171875)), (1, (261499 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce32D5K1G5C3 : X7Evidence := .floor [(0, (280679 / 171875)), (1, (261499 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce32D5K1G5C4 : X7Evidence := .floor [(0, (280679 / 171875)), (1, (261499 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce32D5K1G5C5 : X7Evidence := .floor [(0, (280679 / 171875)), (1, (261499 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce32D5K1G5C6 : X7Evidence := .floor [(0, (280679 / 171875)), (1, (261499 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce32D5K1G5C7 : X7Evidence := .floor [(0, (280679 / 171875)), (1, (261499 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce32D5K1G5C8 : X7Evidence := .floor [(0, (280679 / 171875)), (1, (261499 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce32D5K1G5C9 : X7Evidence := .floor [(0, (280679 / 171875)), (1, (261499 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce32D5K1G5 : ℕ → X7Evidence
  | 0 => x7Reduce32D5K1G5C0
  | 1 => x7Reduce32D5K1G5C0
  | 2 => x7Reduce32D5K1G5C0
  | 3 => x7Reduce32D5K1G5C1
  | 4 => x7Reduce32D5K1G5C2
  | 5 => x7Reduce32D5K1G5C3
  | 6 => x7Reduce32D5K1G5C4
  | 7 => x7Reduce32D5K1G5C5
  | 8 => x7Reduce32D5K1G5C6
  | 9 => x7Reduce32D5K1G5C7
  | 10 => x7Reduce32D5K1G5C8
  | 11 => x7Reduce32D5K1G5C9
  | _ => .floor []

def x7Reduce32D5K1G1C0 : X7Evidence := .floor [(0, (280679 / 171875)), (1, (261499 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce32D5K1G1C1 : X7Evidence := .floor [(0, (280679 / 171875)), (1, (261499 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce32D5K1G1C2 : X7Evidence := .floor [(0, (280679 / 171875)), (1, (261499 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce32D5K1G1 : ℕ → X7Evidence
  | 0 => x7Reduce32D5K1G1C0
  | 1 => x7Reduce32D5K1G1C0
  | 2 => x7Reduce32D5K1G1C0
  | 3 => x7Reduce32D5K1G1C0
  | 4 => x7Reduce32D5K1G1C0
  | 5 => x7Reduce32D5K1G1C0
  | 6 => x7Reduce32D5K1G1C1
  | 7 => x7Reduce32D5K1G1C1
  | 8 => x7Reduce32D5K1G1C1
  | 9 => x7Reduce32D5K1G1C1
  | 10 => x7Reduce32D5K1G1C1
  | 11 => x7Reduce32D5K1G1C2
  | _ => .floor []

def x7Reduce32Cases : X7Type → ℕ → X7Evidence
  | ⟨1, 2, 0⟩ => x7Reduce32D1K2G1
  | ⟨1, 5, 0⟩ => x7Reduce32D1K5G1
  | ⟨2, 1, 0⟩ => x7Reduce32D2K1G2
  | ⟨2, 1, 1⟩ => x7Reduce32D2K1G1
  | ⟨2, 2, 0⟩ => x7Reduce32D2K2G2
  | ⟨2, 2, 1⟩ => x7Reduce32D2K2G1
  | ⟨3, 1, 0⟩ => x7Reduce32D3K1G3
  | ⟨3, 1, 1⟩ => x7Reduce32D3K1G1
  | ⟨3, 1, 2⟩ => x7Reduce32D3K1G1
  | ⟨4, 1, 0⟩ => x7Reduce32D4K1G4
  | ⟨5, 1, 0⟩ => x7Reduce32D5K1G5
  | ⟨5, 1, 1⟩ => x7Reduce32D5K1G1
  | ⟨5, 1, 2⟩ => x7Reduce32D5K1G1
  | ⟨5, 1, 3⟩ => x7Reduce32D5K1G1
  | ⟨5, 1, 4⟩ => x7Reduce32D5K1G1
  | _ => fun _ => .floor []

theorem x7Reduce32Cases_ok : ∀ ty ∈ x7NonSurvivors, ∀ q ≤ 11,
    (x7Reduce32Cases ty q).ok x7Reduce32Cell ty q = true := by
  intro ty hty q hq
  simp only [x7NonSurvivors, List.mem_cons, List.not_mem_nil, or_false] at hty
  rcases hty with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> interval_cases q <;> decide +kernel

def x7Reduce32Strip : X7Strip x7NonSurvivors := ⟨x7Reduce32Cell, x7Reduce32Cases, x7Reduce32Cases_ok⟩

end Erdos361.Certificates.Row24Signed
