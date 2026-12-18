module

public import Erdos361.Certificates.Row24Signed.X7Checker
import Mathlib.Tactic.IntervalCases

/-! # Donor cuts for the lower packing reduction -/

@[expose] public section

namespace Erdos361.Certificates.Row24Signed

def x7Reduce30Cell : Cell := ⟨(3829 / 8640), (4469 / 10080), (-1 / 8), (1 / 2), (-1153541 / 5500000), (4914 / 6875), 0⟩

def x7Reduce30D1K2G1C0 : X7Evidence := .floor [(0, (22680 / 52921)), (2, 1), (4, (4061 / 9622)), (6, (5061 / 9622)), (10, (125 / 4811))]

def x7Reduce30D1K2G1C1 : X7Evidence := .floor [(0, (7533 / 22)), (1, (15057 / 44)), (2, (5 / 6)), (6, (2 / 3)), (11, (1 / 6))]

def x7Reduce30D1K2G1C2 : X7Evidence := .floor [(0, (2792 / 11)), (1, (8372 / 33)), (2, (2 / 3)), (6, (2 / 3)), (12, (1 / 6))]

def x7Reduce30D1K2G1C3 : X7Evidence := .floor [(0, (3635 / 22)), (1, (21805 / 132)), (2, (1 / 2)), (6, (2 / 3)), (13, (1 / 6))]

def x7Reduce30D1K2G1C4 : X7Evidence := .floor [(0, (843 / 11)), (1, (1687 / 22)), (2, (1 / 3)), (6, (2 / 3)), (14, (1 / 6))]

def x7Reduce30D1K2G1C5 : X7Evidence := .floor [(1, (336 / 737)), (2, (12 / 335)), (5, (263 / 1005)), (6, (311 / 335)), (15, (299 / 1005))]

def x7Reduce30D1K2G1C6 : X7Evidence := .floor [(0, (6554061 / 24866732)), (3, (478125 / 4521224)), (4, (1608523 / 4521224)), (6, (130427 / 1130306)), (15, (217363 / 4521224))]

def x7Reduce30D1K2G1C7 : X7Evidence := .floor [(0, (6554061 / 24866732)), (3, (478125 / 4521224)), (4, (1608523 / 4521224)), (6, (130427 / 1130306)), (15, (217363 / 4521224))]

def x7Reduce30D1K2G1 : ℕ → X7Evidence
  | 0 => x7Reduce30D1K2G1C0
  | 1 => x7Reduce30D1K2G1C0
  | 2 => x7Reduce30D1K2G1C0
  | 3 => x7Reduce30D1K2G1C0
  | 4 => x7Reduce30D1K2G1C0
  | 5 => x7Reduce30D1K2G1C1
  | 6 => x7Reduce30D1K2G1C2
  | 7 => x7Reduce30D1K2G1C3
  | 8 => x7Reduce30D1K2G1C4
  | 9 => x7Reduce30D1K2G1C5
  | 10 => x7Reduce30D1K2G1C6
  | 11 => x7Reduce30D1K2G1C7
  | _ => .floor []

def x7Reduce30D1K5G1C0 : X7Evidence := .floor [(0, (44058 / 15625)), (1, (465458 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce30D1K5G1C1 : X7Evidence := .floor [(0, (44058 / 15625)), (1, (465458 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce30D1K5G1 : ℕ → X7Evidence
  | 0 => x7Reduce30D1K5G1C0
  | 1 => x7Reduce30D1K5G1C0
  | 2 => x7Reduce30D1K5G1C0
  | 3 => x7Reduce30D1K5G1C0
  | 4 => x7Reduce30D1K5G1C0
  | 5 => x7Reduce30D1K5G1C0
  | 6 => x7Reduce30D1K5G1C0
  | 7 => x7Reduce30D1K5G1C0
  | 8 => x7Reduce30D1K5G1C0
  | 9 => x7Reduce30D1K5G1C0
  | 10 => x7Reduce30D1K5G1C0
  | 11 => x7Reduce30D1K5G1C1
  | _ => .floor []

def x7Reduce30D2K1G2C0 : X7Evidence := .floor [(0, (22653 / 22)), (1, (45297 / 44)), (2, (1 / 2)), (6, (1 / 2)), (10, (1 / 4))]

def x7Reduce30D2K1G2C1 : X7Evidence := .floor [(0, (39459 / 44)), (1, (78911 / 88)), (2, (1 / 4)), (6, (1 / 2)), (11, (1 / 4))]

def x7Reduce30D2K1G2C2 : X7Evidence := .floor [(0, (8403 / 11)), (1, (16807 / 22)), (6, (1 / 2)), (12, (1 / 4))]

def x7Reduce30D2K1G2C3 : X7Evidence := .floor [(0, 489), (1, (10759 / 22)), (4, (1 / 10)), (6, (1 / 2)), (13, (1 / 5))]

def x7Reduce30D2K1G2C4 : X7Evidence := .floor [(0, (3363 / 11)), (1, (6727 / 22)), (4, (1 / 6)), (6, (1 / 2)), (14, (1 / 6))]

def x7Reduce30D2K1G2C5 : X7Evidence := .floor [(0, (1923 / 11)), (1, (3847 / 22)), (4, (3 / 14)), (6, (1 / 2)), (15, (1 / 7))]

def x7Reduce30D2K1G2C6 : X7Evidence := .floor [(0, (843 / 11)), (1, (1687 / 22)), (4, (1 / 4)), (6, (1 / 2)), (16, (1 / 8))]

def x7Reduce30D2K1G2C7 : X7Evidence := .floor [(0, (3 / 11)), (1, (7 / 22)), (4, (5 / 18)), (6, (1 / 2)), (17, (1 / 9))]

def x7Reduce30D2K1G2C8 : X7Evidence := .floor [(0, (813903 / 3259927)), (3, (59375 / 592714)), (4, (2232487 / 5334426)), (6, (39497 / 296357)), (17, (217363 / 5334426))]

def x7Reduce30D2K1G2C9 : X7Evidence := .floor [(0, (813903 / 3259927)), (3, (59375 / 592714)), (4, (2232487 / 5334426)), (6, (39497 / 296357)), (17, (217363 / 5334426))]

def x7Reduce30D2K1G2 : ℕ → X7Evidence
  | 0 => x7Reduce30D2K1G2C0
  | 1 => x7Reduce30D2K1G2C0
  | 2 => x7Reduce30D2K1G2C0
  | 3 => x7Reduce30D2K1G2C1
  | 4 => x7Reduce30D2K1G2C2
  | 5 => x7Reduce30D2K1G2C3
  | 6 => x7Reduce30D2K1G2C4
  | 7 => x7Reduce30D2K1G2C5
  | 8 => x7Reduce30D2K1G2C6
  | 9 => x7Reduce30D2K1G2C7
  | 10 => x7Reduce30D2K1G2C8
  | 11 => x7Reduce30D2K1G2C9
  | _ => .floor []

def x7Reduce30D2K1G1C0 : X7Evidence := .floor [(0, (22653 / 22)), (1, (45297 / 44)), (2, (1 / 2)), (6, (1 / 2)), (10, (1 / 4))]

def x7Reduce30D2K1G1C1 : X7Evidence := .floor [(0, (8403 / 11)), (1, (16807 / 22)), (6, (1 / 2)), (11, (1 / 4))]

def x7Reduce30D2K1G1C2 : X7Evidence := .floor [(0, (3363 / 11)), (1, (6727 / 22)), (4, (1 / 6)), (6, (1 / 2)), (12, (1 / 6))]

def x7Reduce30D2K1G1C3 : X7Evidence := .floor [(0, (843 / 11)), (1, (1687 / 22)), (4, (1 / 4)), (6, (1 / 2)), (13, (1 / 8))]

def x7Reduce30D2K1G1C4 : X7Evidence := .shell [(0, (2202483 / 68750)), (1, (1109864 / 34375)), (3, (7 / 4))] [[(1, (337 / 1250)), (3, (1 / 4))], [(0, (385533 / 148687)), (3, (28125 / 27034)), (4, (114349 / 27034)), (5, (33247 / 27034)), (7, (101923 / 13517))], [(1, (8207 / 2750)), (3, (5 / 4)), (5, 1), (6, 1)], [(1, (1260 / 3091)), (2, (9 / 281)), (4, (5919 / 1124)), (5, (4795 / 1124)), (7, (825 / 562))]]

def x7Reduce30D2K1G1C5 : X7Evidence := .floor [(0, (205 / 11)), (1, (1211 / 66)), (4, (13 / 30)), (6, (1 / 6)), (14, (1 / 30))]

def x7Reduce30D2K1G1 : ℕ → X7Evidence
  | 0 => x7Reduce30D2K1G1C0
  | 1 => x7Reduce30D2K1G1C0
  | 2 => x7Reduce30D2K1G1C0
  | 3 => x7Reduce30D2K1G1C1
  | 4 => x7Reduce30D2K1G1C1
  | 5 => x7Reduce30D2K1G1C2
  | 6 => x7Reduce30D2K1G1C2
  | 7 => x7Reduce30D2K1G1C3
  | 8 => x7Reduce30D2K1G1C3
  | 9 => x7Reduce30D2K1G1C4
  | 10 => x7Reduce30D2K1G1C4
  | 11 => x7Reduce30D2K1G1C5
  | _ => .floor []

def x7Reduce30D2K2G2C0 : X7Evidence := .floor [(0, (10800 / 52921)), (4, (1196 / 4811)), (6, (1205 / 4811)), (10, (9 / 19244))]

def x7Reduce30D2K2G2C1 : X7Evidence := .floor [(0, (54385533 / 267181618)), (3, (28125 / 48578476)), (4, (3015061 / 12144619)), (6, (3043186 / 12144619)), (11, (28125 / 48578476))]

def x7Reduce30D2K2G2C2 : X7Evidence := .floor [(0, (20635533 / 101803493)), (3, (28125 / 18509726)), (4, (2292622 / 9254863)), (6, (2320747 / 9254863)), (12, (28125 / 37019452))]

def x7Reduce30D2K2G2C3 : X7Evidence := .floor [(0, (28156599 / 140032354)), (3, (84375 / 25460428)), (4, (1570183 / 6365107)), (6, (1598308 / 6365107)), (13, (28125 / 25460428))]

def x7Reduce30D2K2G2C4 : X7Evidence := .floor [(0, (7521066 / 38228861)), (3, (28125 / 3475351)), (4, (847744 / 3475351)), (6, (875869 / 3475351)), (14, (28125 / 13901404))]

def x7Reduce30D2K2G2C5 : X7Evidence := .floor [(0, (385533 / 2576618)), (3, (28125 / 468476)), (4, (25061 / 117119)), (6, (30686 / 117119)), (15, (5625 / 468476))]

def x7Reduce30D2K2G2C6 : X7Evidence := .floor [(0, (8867259 / 49733464)), (3, (646875 / 9042448)), (4, (2176237 / 9042448)), (6, (508903 / 2260612)), (15, (28125 / 9042448))]

def x7Reduce30D2K2G2C7 : X7Evidence := .floor [(0, (8867259 / 49733464)), (3, (646875 / 9042448)), (4, (2176237 / 9042448)), (6, (508903 / 2260612)), (15, (28125 / 9042448))]

def x7Reduce30D2K2G2 : ℕ → X7Evidence
  | 0 => x7Reduce30D2K2G2C0
  | 1 => x7Reduce30D2K2G2C0
  | 2 => x7Reduce30D2K2G2C0
  | 3 => x7Reduce30D2K2G2C0
  | 4 => x7Reduce30D2K2G2C0
  | 5 => x7Reduce30D2K2G2C1
  | 6 => x7Reduce30D2K2G2C2
  | 7 => x7Reduce30D2K2G2C3
  | 8 => x7Reduce30D2K2G2C4
  | 9 => x7Reduce30D2K2G2C5
  | 10 => x7Reduce30D2K2G2C6
  | 11 => x7Reduce30D2K2G2C7
  | _ => .floor []

def x7Reduce30D2K2G1C0 : X7Evidence := .floor [(0, (10800 / 52921)), (4, (1196 / 4811)), (6, (1205 / 4811)), (10, (9 / 19244))]

def x7Reduce30D2K2G1C1 : X7Evidence := .floor [(0, (20635533 / 101803493)), (3, (28125 / 18509726)), (4, (2292622 / 9254863)), (6, (2320747 / 9254863)), (11, (28125 / 37019452))]

def x7Reduce30D2K2G1C2 : X7Evidence := .floor [(0, (7521066 / 38228861)), (3, (28125 / 3475351)), (4, (847744 / 3475351)), (6, (875869 / 3475351)), (12, (28125 / 13901404))]

def x7Reduce30D2K2G1C3 : X7Evidence := .shell [(0, (2202483 / 68750)), (1, (1109864 / 34375)), (3, (7 / 4))] [[(1, (337 / 1250)), (3, (1 / 4))], [(0, (385533 / 148687)), (3, (28125 / 27034)), (4, (141383 / 27034)), (5, (114349 / 27034)), (7, (101923 / 13517))], [(1, (2205 / 2992)), (2, (63 / 1088)), (5, (1423 / 2176)), (6, (7281 / 2176)), (7, (8787 / 1088))], [(1, (1260 / 3091)), (2, (9 / 281)), (4, (2547 / 1124)), (5, (5919 / 1124)), (7, (825 / 562))]]

def x7Reduce30D2K2G1C4 : X7Evidence := .floor [(0, (1306881 / 6791851)), (3, (40625 / 1234882)), (4, (304033 / 1234882)), (6, (147329 / 617441)), (13, (3125 / 2469764))]

def x7Reduce30D2K2G1 : ℕ → X7Evidence
  | 0 => x7Reduce30D2K2G1C0
  | 1 => x7Reduce30D2K2G1C0
  | 2 => x7Reduce30D2K2G1C0
  | 3 => x7Reduce30D2K2G1C0
  | 4 => x7Reduce30D2K2G1C0
  | 5 => x7Reduce30D2K2G1C1
  | 6 => x7Reduce30D2K2G1C1
  | 7 => x7Reduce30D2K2G1C2
  | 8 => x7Reduce30D2K2G1C2
  | 9 => x7Reduce30D2K2G1C3
  | 10 => x7Reduce30D2K2G1C3
  | 11 => x7Reduce30D2K2G1C4
  | _ => .floor []

def x7Reduce30D3K1G3C0 : X7Evidence := .floor [(0, 712), (1, (23492 / 33)), (6, (1 / 3)), (10, (1 / 6))]

def x7Reduce30D3K1G3C1 : X7Evidence := .floor [(0, (4472 / 11)), (1, (13412 / 33)), (4, (1 / 9)), (6, (1 / 3)), (11, (1 / 9))]

def x7Reduce30D3K1G3C2 : X7Evidence := .floor [(0, (2792 / 11)), (1, (8372 / 33)), (4, (1 / 6)), (6, (1 / 3)), (12, (1 / 12))]

def x7Reduce30D3K1G3C3 : X7Evidence := .floor [(0, (1784 / 11)), (1, (5348 / 33)), (4, (1 / 5)), (6, (1 / 3)), (13, (1 / 15))]

def x7Reduce30D3K1G3C4 : X7Evidence := .floor [(0, (1112 / 11)), (1, (3332 / 33)), (4, (2 / 9)), (6, (1 / 3)), (14, (1 / 18))]

def x7Reduce30D3K1G3C5 : X7Evidence := .floor [(0, (632 / 11)), (1, (172 / 3)), (4, (5 / 21)), (6, (1 / 3)), (15, (1 / 21))]

def x7Reduce30D3K1G3C6 : X7Evidence := .floor [(0, (272 / 11)), (1, (812 / 33)), (4, (1 / 4)), (6, (1 / 3)), (16, (1 / 24))]

def x7Reduce30D3K1G3C7 : X7Evidence := .floor [(0, (28558 / 303171)), (3, (3125 / 82683)), (4, (186677 / 744147)), (6, (1 / 3)), (17, (30686 / 744147))]

def x7Reduce30D3K1G3C8 : X7Evidence := .floor [(0, (656834 / 3259927)), (3, (71875 / 889071)), (4, (2421725 / 8001639)), (6, (57871 / 296357)), (17, (122744 / 8001639))]

def x7Reduce30D3K1G3C9 : X7Evidence := .floor [(0, (656834 / 3259927)), (3, (71875 / 889071)), (4, (2421725 / 8001639)), (6, (57871 / 296357)), (17, (122744 / 8001639))]

def x7Reduce30D3K1G3 : ℕ → X7Evidence
  | 0 => x7Reduce30D3K1G3C0
  | 1 => x7Reduce30D3K1G3C0
  | 2 => x7Reduce30D3K1G3C0
  | 3 => x7Reduce30D3K1G3C1
  | 4 => x7Reduce30D3K1G3C2
  | 5 => x7Reduce30D3K1G3C3
  | 6 => x7Reduce30D3K1G3C4
  | 7 => x7Reduce30D3K1G3C5
  | 8 => x7Reduce30D3K1G3C6
  | 9 => x7Reduce30D3K1G3C7
  | 10 => x7Reduce30D3K1G3C8
  | 11 => x7Reduce30D3K1G3C9
  | _ => .floor []

def x7Reduce30D3K1G1C0 : X7Evidence := .floor [(0, (4472 / 11)), (1, (13412 / 33)), (4, (1 / 9)), (6, (1 / 3)), (10, (1 / 9))]

def x7Reduce30D3K1G1C1 : X7Evidence := .floor [(0, (1112 / 11)), (1, (3332 / 33)), (4, (2 / 9)), (6, (1 / 3)), (11, (1 / 18))]

def x7Reduce30D3K1G1C2 : X7Evidence := .floor [(0, (28558 / 303171)), (3, (3125 / 82683)), (4, (186677 / 744147)), (6, (1 / 3)), (12, (30686 / 744147))]

def x7Reduce30D3K1G1C3 : X7Evidence := .floor [(0, (656834 / 3259927)), (3, (71875 / 889071)), (4, (2421725 / 8001639)), (6, (57871 / 296357)), (12, (122744 / 8001639))]

def x7Reduce30D3K1G1 : ℕ → X7Evidence
  | 0 => x7Reduce30D3K1G1C0
  | 1 => x7Reduce30D3K1G1C0
  | 2 => x7Reduce30D3K1G1C0
  | 3 => x7Reduce30D3K1G1C0
  | 4 => x7Reduce30D3K1G1C1
  | 5 => x7Reduce30D3K1G1C1
  | 6 => x7Reduce30D3K1G1C1
  | 7 => x7Reduce30D3K1G1C2
  | 8 => x7Reduce30D3K1G1C2
  | 9 => x7Reduce30D3K1G1C2
  | 10 => x7Reduce30D3K1G1C3
  | 11 => x7Reduce30D3K1G1C3
  | _ => .floor []

def x7Reduce30D4K1G4C0 : X7Evidence := .floor [(0, (160389 / 785944)), (3, (3125 / 4715664)), (4, (1175791 / 4715664)), (6, (1 / 4)), (10, (3125 / 9431328))]

def x7Reduce30D4K1G4C1 : X7Evidence := .floor [(0, (434691 / 2133736)), (3, (3125 / 2715664)), (4, (1015249 / 4073496)), (6, (1 / 4)), (11, (3125 / 8146992))]

def x7Reduce30D4K1G4C2 : X7Evidence := .floor [(0, (639279 / 3145384)), (3, (3125 / 1715664)), (4, (854707 / 3431328)), (6, (1 / 4)), (12, (3125 / 6862656))]

def x7Reduce30D4K1G4C3 : X7Evidence := .floor [(0, (414279 / 2045384)), (3, (3125 / 1115664)), (4, (138833 / 557832)), (6, (1 / 4)), (13, (625 / 1115664))]

def x7Reduce30D4K1G4C4 : X7Evidence := .floor [(0, (792837 / 3936152)), (3, (3125 / 715664)), (4, (533623 / 2146992)), (6, (1 / 4)), (14, (3125 / 4293984))]

def x7Reduce30D4K1G4C5 : X7Evidence := .floor [(0, (1099953 / 5517688)), (3, (21875 / 3009648)), (4, (373081 / 1504824)), (6, (1 / 4)), (15, (3125 / 3009648))]

def x7Reduce30D4K1G4C6 : X7Evidence := .floor [(0, (76779 / 395384)), (3, (3125 / 215664)), (4, (212539 / 862656)), (6, (1 / 4)), (16, (3125 / 1725312))]

def x7Reduce30D4K1G4C7 : X7Evidence := .floor [(0, (128511 / 808456)), (3, (9375 / 146992)), (4, (51997 / 220488)), (6, (1 / 4)), (17, (3125 / 440976))]

def x7Reduce30D4K1G4C8 : X7Evidence := .floor [(0, (1156599 / 6519854)), (3, (84375 / 1185428)), (4, (290107 / 1185428)), (6, (67058 / 296357)), (17, (3125 / 1185428))]

def x7Reduce30D4K1G4C9 : X7Evidence := .floor [(0, (1156599 / 6519854)), (3, (84375 / 1185428)), (4, (290107 / 1185428)), (6, (67058 / 296357)), (17, (3125 / 1185428))]

def x7Reduce30D4K1G4 : ℕ → X7Evidence
  | 0 => x7Reduce30D4K1G4C0
  | 1 => x7Reduce30D4K1G4C0
  | 2 => x7Reduce30D4K1G4C0
  | 3 => x7Reduce30D4K1G4C1
  | 4 => x7Reduce30D4K1G4C2
  | 5 => x7Reduce30D4K1G4C3
  | 6 => x7Reduce30D4K1G4C4
  | 7 => x7Reduce30D4K1G4C5
  | 8 => x7Reduce30D4K1G4C6
  | 9 => x7Reduce30D4K1G4C7
  | 10 => x7Reduce30D4K1G4C8
  | 11 => x7Reduce30D4K1G4C9
  | _ => .floor []

def x7Reduce30D5K1G5C0 : X7Evidence := .floor [(0, (44058 / 15625)), (1, (465458 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce30D5K1G5C1 : X7Evidence := .floor [(0, (44058 / 15625)), (1, (465458 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce30D5K1G5C2 : X7Evidence := .floor [(0, (44058 / 15625)), (1, (465458 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce30D5K1G5C3 : X7Evidence := .floor [(0, (44058 / 15625)), (1, (465458 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce30D5K1G5C4 : X7Evidence := .floor [(0, (44058 / 15625)), (1, (465458 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce30D5K1G5C5 : X7Evidence := .floor [(0, (44058 / 15625)), (1, (465458 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce30D5K1G5C6 : X7Evidence := .floor [(0, (44058 / 15625)), (1, (465458 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce30D5K1G5C7 : X7Evidence := .floor [(0, (44058 / 15625)), (1, (465458 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce30D5K1G5C8 : X7Evidence := .floor [(0, (44058 / 15625)), (1, (465458 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce30D5K1G5C9 : X7Evidence := .floor [(0, (44058 / 15625)), (1, (465458 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce30D5K1G5 : ℕ → X7Evidence
  | 0 => x7Reduce30D5K1G5C0
  | 1 => x7Reduce30D5K1G5C0
  | 2 => x7Reduce30D5K1G5C0
  | 3 => x7Reduce30D5K1G5C1
  | 4 => x7Reduce30D5K1G5C2
  | 5 => x7Reduce30D5K1G5C3
  | 6 => x7Reduce30D5K1G5C4
  | 7 => x7Reduce30D5K1G5C5
  | 8 => x7Reduce30D5K1G5C6
  | 9 => x7Reduce30D5K1G5C7
  | 10 => x7Reduce30D5K1G5C8
  | 11 => x7Reduce30D5K1G5C9
  | _ => .floor []

def x7Reduce30D5K1G1C0 : X7Evidence := .floor [(0, (44058 / 15625)), (1, (465458 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce30D5K1G1C1 : X7Evidence := .floor [(0, (44058 / 15625)), (1, (465458 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce30D5K1G1C2 : X7Evidence := .floor [(0, (44058 / 15625)), (1, (465458 / 171875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce30D5K1G1 : ℕ → X7Evidence
  | 0 => x7Reduce30D5K1G1C0
  | 1 => x7Reduce30D5K1G1C0
  | 2 => x7Reduce30D5K1G1C0
  | 3 => x7Reduce30D5K1G1C0
  | 4 => x7Reduce30D5K1G1C0
  | 5 => x7Reduce30D5K1G1C0
  | 6 => x7Reduce30D5K1G1C1
  | 7 => x7Reduce30D5K1G1C1
  | 8 => x7Reduce30D5K1G1C1
  | 9 => x7Reduce30D5K1G1C1
  | 10 => x7Reduce30D5K1G1C1
  | 11 => x7Reduce30D5K1G1C2
  | _ => .floor []

def x7Reduce30Cases : X7Type → ℕ → X7Evidence
  | ⟨1, 2, 0⟩ => x7Reduce30D1K2G1
  | ⟨1, 5, 0⟩ => x7Reduce30D1K5G1
  | ⟨2, 1, 0⟩ => x7Reduce30D2K1G2
  | ⟨2, 1, 1⟩ => x7Reduce30D2K1G1
  | ⟨2, 2, 0⟩ => x7Reduce30D2K2G2
  | ⟨2, 2, 1⟩ => x7Reduce30D2K2G1
  | ⟨3, 1, 0⟩ => x7Reduce30D3K1G3
  | ⟨3, 1, 1⟩ => x7Reduce30D3K1G1
  | ⟨3, 1, 2⟩ => x7Reduce30D3K1G1
  | ⟨4, 1, 0⟩ => x7Reduce30D4K1G4
  | ⟨5, 1, 0⟩ => x7Reduce30D5K1G5
  | ⟨5, 1, 1⟩ => x7Reduce30D5K1G1
  | ⟨5, 1, 2⟩ => x7Reduce30D5K1G1
  | ⟨5, 1, 3⟩ => x7Reduce30D5K1G1
  | ⟨5, 1, 4⟩ => x7Reduce30D5K1G1
  | _ => fun _ => .floor []

theorem x7Reduce30Cases_ok : ∀ ty ∈ x7NonSurvivors, ∀ q ≤ 11,
    (x7Reduce30Cases ty q).ok x7Reduce30Cell ty q = true := by
  intro ty hty q hq
  simp only [x7NonSurvivors, List.mem_cons, List.not_mem_nil, or_false] at hty
  rcases hty with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> interval_cases q <;> decide +kernel

def x7Reduce30Strip : X7Strip x7NonSurvivors := ⟨x7Reduce30Cell, x7Reduce30Cases, x7Reduce30Cases_ok⟩

end Erdos361.Certificates.Row24Signed
