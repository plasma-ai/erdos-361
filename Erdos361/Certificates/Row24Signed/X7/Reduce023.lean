module

public import Erdos361.Certificates.Row24Signed.X7Checker
import Mathlib.Tactic.IntervalCases

/-! # Donor cuts for the lower packing reduction -/

@[expose] public section

namespace Erdos361.Certificates.Row24Signed

def x7Reduce23Cell : Cell := ⟨(185501 / 420000), (221 / 500), (18 / 77), (-24 / 77), (-5259911 / 13900000), (7623 / 6950), 0⟩

def x7Reduce23D1K2G1C0 : X7Evidence := .floor [(1, (250 / 651)), (2, 1), (4, (13 / 31)), (6, (49 / 93)), (10, (5 / 186))]

def x7Reduce23D1K2G1C1 : X7Evidence := .floor [(0, (26040 / 139)), (1, (6030391 / 32109)), (2, (5 / 6)), (6, (2 / 3)), (11, (1 / 6))]

def x7Reduce23D1K2G1C2 : X7Evidence := .floor [(0, (19320 / 139)), (1, (4476403 / 32109)), (2, (2 / 3)), (6, (2 / 3)), (12, (1 / 6))]

def x7Reduce23D1K2G1C3 : X7Evidence := .floor [(0, (12600 / 139)), (1, (2922415 / 32109)), (2, (1 / 2)), (6, (2 / 3)), (13, (1 / 6))]

def x7Reduce23D1K2G1C4 : X7Evidence := .floor [(0, (5880 / 139)), (1, (1368427 / 32109)), (2, (1 / 3)), (6, (2 / 3)), (14, (1 / 6))]

def x7Reduce23D1K2G1C5 : X7Evidence := .floor [(1, (100 / 231)), (2, (1 / 15)), (5, (1 / 5)), (6, (13 / 15)), (15, (4 / 15))]

def x7Reduce23D1K2G1C6 : X7Evidence := .floor [(0, (455530215 / 3041729911)), (3, (4458675 / 21882949)), (4, (15011221 / 43765898)), (6, (3558341 / 43765898)), (15, (1145288 / 21882949))]

def x7Reduce23D1K2G1C7 : X7Evidence := .floor [(0, (455530215 / 3041729911)), (3, (4458675 / 21882949)), (4, (15011221 / 43765898)), (6, (3558341 / 43765898)), (15, (1145288 / 21882949))]

def x7Reduce23D1K2G1 : ℕ → X7Evidence
  | 0 => x7Reduce23D1K2G1C0
  | 1 => x7Reduce23D1K2G1C0
  | 2 => x7Reduce23D1K2G1C0
  | 3 => x7Reduce23D1K2G1C0
  | 4 => x7Reduce23D1K2G1C0
  | 5 => x7Reduce23D1K2G1C1
  | 6 => x7Reduce23D1K2G1C2
  | 7 => x7Reduce23D1K2G1C3
  | 8 => x7Reduce23D1K2G1C4
  | 9 => x7Reduce23D1K2G1C5
  | 10 => x7Reduce23D1K2G1C6
  | 11 => x7Reduce23D1K2G1C7
  | _ => .floor []

def x7Reduce23D1K5G1C0 : X7Evidence := .floor [(0, (3381 / 3475)), (1, (358463 / 382250)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce23D1K5G1C1 : X7Evidence := .floor [(0, (3381 / 3475)), (1, (358463 / 382250)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce23D1K5G1 : ℕ → X7Evidence
  | 0 => x7Reduce23D1K5G1C0
  | 1 => x7Reduce23D1K5G1C0
  | 2 => x7Reduce23D1K5G1C0
  | 3 => x7Reduce23D1K5G1C0
  | 4 => x7Reduce23D1K5G1C0
  | 5 => x7Reduce23D1K5G1C0
  | 6 => x7Reduce23D1K5G1C0
  | 7 => x7Reduce23D1K5G1C0
  | 8 => x7Reduce23D1K5G1C0
  | 9 => x7Reduce23D1K5G1C0
  | 10 => x7Reduce23D1K5G1C0
  | 11 => x7Reduce23D1K5G1C1
  | _ => .floor []

def x7Reduce23D2K1G2C0 : X7Evidence := .floor [(0, (78540 / 139)), (1, (12099469 / 21406)), (2, (1 / 2)), (6, (1 / 2)), (10, (1 / 4))]

def x7Reduce23D2K1G2C1 : X7Evidence := .floor [(0, (68460 / 139)), (1, (10545481 / 21406)), (2, (1 / 4)), (6, (1 / 2)), (11, (1 / 4))]

def x7Reduce23D2K1G2C2 : X7Evidence := .floor [(0, 420), (1, (9241 / 22)), (6, (1 / 2)), (12, (1 / 4))]

def x7Reduce23D2K1G2C3 : X7Evidence := .floor [(0, (37380 / 139)), (1, (822499 / 3058)), (4, (1 / 10)), (6, (1 / 2)), (13, (1 / 5))]

def x7Reduce23D2K1G2C4 : X7Evidence := .floor [(0, (23380 / 139)), (1, (514499 / 3058)), (4, (1 / 6)), (6, (1 / 2)), (14, (1 / 6))]

def x7Reduce23D2K1G2C5 : X7Evidence := .floor [(0, (13380 / 139)), (1, (294499 / 3058)), (4, (3 / 14)), (6, (1 / 2)), (15, (1 / 7))]

def x7Reduce23D2K1G2C6 : X7Evidence := .floor [(0, (5880 / 139)), (1, (129499 / 3058)), (4, (1 / 4)), (6, (1 / 2)), (16, (1 / 8))]

def x7Reduce23D2K1G2C7 : X7Evidence := .floor [(0, (140 / 417)), (1, (3497 / 9174)), (4, (5 / 18)), (6, (1 / 2)), (17, (1 / 9))]

def x7Reduce23D2K1G2C8 : X7Evidence := .floor [(0, (169707335 / 1201865863)), (3, (1661075 / 8646517)), (4, (21358399 / 51879102)), (6, (1774789 / 17293034)), (17, (1145288 / 25939551))]

def x7Reduce23D2K1G2C9 : X7Evidence := .floor [(0, (169707335 / 1201865863)), (3, (1661075 / 8646517)), (4, (21358399 / 51879102)), (6, (1774789 / 17293034)), (17, (1145288 / 25939551))]

def x7Reduce23D2K1G2 : ℕ → X7Evidence
  | 0 => x7Reduce23D2K1G2C0
  | 1 => x7Reduce23D2K1G2C0
  | 2 => x7Reduce23D2K1G2C0
  | 3 => x7Reduce23D2K1G2C1
  | 4 => x7Reduce23D2K1G2C2
  | 5 => x7Reduce23D2K1G2C3
  | 6 => x7Reduce23D2K1G2C4
  | 7 => x7Reduce23D2K1G2C5
  | 8 => x7Reduce23D2K1G2C6
  | 9 => x7Reduce23D2K1G2C7
  | 10 => x7Reduce23D2K1G2C8
  | 11 => x7Reduce23D2K1G2C9
  | _ => .floor []

def x7Reduce23D2K1G1C0 : X7Evidence := .floor [(0, (78540 / 139)), (1, (12099469 / 21406)), (2, (1 / 2)), (6, (1 / 2)), (10, (1 / 4))]

def x7Reduce23D2K1G1C1 : X7Evidence := .floor [(0, 420), (1, (9241 / 22)), (6, (1 / 2)), (11, (1 / 4))]

def x7Reduce23D2K1G1C2 : X7Evidence := .floor [(0, (23380 / 139)), (1, (514499 / 3058)), (4, (1 / 6)), (6, (1 / 2)), (12, (1 / 6))]

def x7Reduce23D2K1G1C3 : X7Evidence := .floor [(0, (5880 / 139)), (1, (129499 / 3058)), (4, (1 / 4)), (6, (1 / 2)), (13, (1 / 8))]

def x7Reduce23D2K1G1C4 : X7Evidence := .shell [(0, (48867 / 2780)), (1, (514231 / 27800)), (3, (7 / 4))] [[(1, (111653 / 305800)), (3, (1 / 4))], [(0, (187571265 / 122738807)), (3, (1835925 / 883013)), (4, (13105397 / 3532052)), (5, (2509241 / 3532052)), (7, (15151019 / 1766026))], [(1, (211733 / 61160)), (3, (5 / 4)), (5, 1), (6, 1)], [(1, (250 / 539)), (2, (1 / 14)), (4, (37 / 7)), (5, (30 / 7)), (7, (10 / 7))]]

def x7Reduce23D2K1G1C5 : X7Evidence := .floor [(0, (1260 / 139)), (1, (80519 / 9174)), (4, (13 / 30)), (6, (1 / 6)), (14, (1 / 30))]

def x7Reduce23D2K1G1 : ℕ → X7Evidence
  | 0 => x7Reduce23D2K1G1C0
  | 1 => x7Reduce23D2K1G1C0
  | 2 => x7Reduce23D2K1G1C0
  | 3 => x7Reduce23D2K1G1C1
  | 4 => x7Reduce23D2K1G1C1
  | 5 => x7Reduce23D2K1G1C2
  | 6 => x7Reduce23D2K1G1C2
  | 7 => x7Reduce23D2K1G1C3
  | 8 => x7Reduce23D2K1G1C3
  | 9 => x7Reduce23D2K1G1C4
  | 10 => x7Reduce23D2K1G1C4
  | 11 => x7Reduce23D2K1G1C5
  | _ => .floor []

def x7Reduce23D2K2G2C0 : X7Evidence := .floor [(0, (525000 / 2579489)), (4, (637004 / 2579489)), (6, (647495 / 2579489)), (10, (10491 / 10317956))]

def x7Reduce23D2K2G2C1 : X7Evidence := .floor [(0, (5864795895 / 29046055214)), (3, (262275 / 208964426)), (4, (102908563 / 417928852)), (6, (105006763 / 417928852)), (11, (262275 / 208964426))]

def x7Reduce23D2K2G2C2 : X7Evidence := .floor [(0, (2216045895 / 11118606664)), (3, (262275 / 79989976)), (4, (39208163 / 159979952)), (6, (40257263 / 159979952)), (12, (262275 / 159979952))]

def x7Reduce23D2K2G2C3 : X7Evidence := .floor [(0, (2999387685 / 15428371442)), (3, (786825 / 110995478)), (4, (53924089 / 221990956)), (6, (56022289 / 221990956)), (13, (262275 / 110995478))]

def x7Reduce23D2K2G2C4 : X7Evidence := .floor [(0, (35606445 / 195898399)), (3, (262275 / 15502751)), (4, (7357963 / 31005502)), (6, (7882513 / 31005502)), (14, (262275 / 62011004))]

def x7Reduce23D2K2G2C5 : X7Evidence := .floor [(0, (26795895 / 362137534)), (3, (262275 / 2605306)), (4, (987923 / 5210612)), (6, (1407563 / 5210612)), (15, (52455 / 2605306))]

def x7Reduce23D2K2G2C6 : X7Evidence := .floor [(0, (616305585 / 6083459822)), (3, (6032325 / 43765898)), (4, (20309299 / 87531796)), (6, (17686549 / 87531796)), (15, (262275 / 43765898))]

def x7Reduce23D2K2G2C7 : X7Evidence := .floor [(0, (616305585 / 6083459822)), (3, (6032325 / 43765898)), (4, (20309299 / 87531796)), (6, (17686549 / 87531796)), (15, (262275 / 43765898))]

def x7Reduce23D2K2G2 : ℕ → X7Evidence
  | 0 => x7Reduce23D2K2G2C0
  | 1 => x7Reduce23D2K2G2C0
  | 2 => x7Reduce23D2K2G2C0
  | 3 => x7Reduce23D2K2G2C0
  | 4 => x7Reduce23D2K2G2C0
  | 5 => x7Reduce23D2K2G2C1
  | 6 => x7Reduce23D2K2G2C2
  | 7 => x7Reduce23D2K2G2C3
  | 8 => x7Reduce23D2K2G2C4
  | 9 => x7Reduce23D2K2G2C5
  | 10 => x7Reduce23D2K2G2C6
  | 11 => x7Reduce23D2K2G2C7
  | _ => .floor []

def x7Reduce23D2K2G1C0 : X7Evidence := .floor [(0, (525000 / 2579489)), (4, (637004 / 2579489)), (6, (647495 / 2579489)), (10, (10491 / 10317956))]

def x7Reduce23D2K2G1C1 : X7Evidence := .floor [(0, (2216045895 / 11118606664)), (3, (262275 / 79989976)), (4, (39208163 / 159979952)), (6, (40257263 / 159979952)), (11, (262275 / 159979952))]

def x7Reduce23D2K2G1C2 : X7Evidence := .floor [(0, (35606445 / 195898399)), (3, (262275 / 15502751)), (4, (7357963 / 31005502)), (6, (7882513 / 31005502)), (12, (262275 / 62011004))]

def x7Reduce23D2K2G1C3 : X7Evidence := .shell [(0, (48867 / 2780)), (1, (514231 / 27800)), (3, (7 / 4))] [[(1, (111653 / 305800)), (3, (1 / 4))], [(0, (187571265 / 122738807)), (3, (1835925 / 883013)), (4, (16637449 / 3532052)), (5, (13105397 / 3532052)), (7, (15151019 / 1766026))], [(1, (125 / 143)), (2, (7 / 52)), (5, (9 / 13)), (6, (43 / 13)), (7, (102 / 13))], [(1, (250 / 539)), (2, (1 / 14)), (4, (16 / 7)), (5, (37 / 7)), (7, (10 / 7))]]

def x7Reduce23D2K2G1C4 : X7Evidence := .floor [(0, (3629955 / 23602756)), (3, (1136525 / 16810596)), (4, (2714341 / 11207064)), (6, (846497 / 3735688)), (13, (87425 / 33621192))]

def x7Reduce23D2K2G1 : ℕ → X7Evidence
  | 0 => x7Reduce23D2K2G1C0
  | 1 => x7Reduce23D2K2G1C0
  | 2 => x7Reduce23D2K2G1C0
  | 3 => x7Reduce23D2K2G1C0
  | 4 => x7Reduce23D2K2G1C0
  | 5 => x7Reduce23D2K2G1C1
  | 6 => x7Reduce23D2K2G1C1
  | 7 => x7Reduce23D2K2G1C2
  | 8 => x7Reduce23D2K2G1C2
  | 9 => x7Reduce23D2K2G1C3
  | 10 => x7Reduce23D2K2G1C3
  | 11 => x7Reduce23D2K2G1C4
  | _ => .floor []

def x7Reduce23D3K1G3C0 : X7Evidence := .floor [(0, (54320 / 139)), (1, (1792004 / 4587)), (6, (1 / 3)), (10, (1 / 6))]

def x7Reduce23D3K1G3C1 : X7Evidence := .floor [(0, (92960 / 417)), (1, (340668 / 1529)), (4, (1 / 9)), (6, (1 / 3)), (11, (1 / 9))]

def x7Reduce23D3K1G3C2 : X7Evidence := .floor [(0, (19320 / 139)), (1, (637004 / 4587)), (4, (1 / 6)), (6, (1 / 3)), (12, (1 / 12))]

def x7Reduce23D3K1G3C3 : X7Evidence := .floor [(0, (12320 / 139)), (1, (406004 / 4587)), (4, (1 / 5)), (6, (1 / 3)), (13, (1 / 15))]

def x7Reduce23D3K1G3C4 : X7Evidence := .floor [(0, (22960 / 417)), (1, (252004 / 4587)), (4, (2 / 9)), (6, (1 / 3)), (14, (1 / 18))]

def x7Reduce23D3K1G3C5 : X7Evidence := .floor [(0, (4320 / 139)), (1, (142004 / 4587)), (4, (5 / 21)), (6, (1 / 3)), (15, (1 / 21))]

def x7Reduce23D3K1G3C6 : X7Evidence := .floor [(0, (1820 / 139)), (1, (59504 / 4587)), (4, (1 / 4)), (6, (1 / 3)), (16, (1 / 24))]

def x7Reduce23D3K1G3C7 : X7Evidence := .floor [(0, (10207960 / 209887359)), (3, (699400 / 10569867)), (4, (7754741 / 31709601)), (6, (1 / 3)), (17, (1407563 / 31709601))]

def x7Reduce23D3K1G3C8 : X7Evidence := .floor [(0, (410870390 / 3605597589)), (3, (4021550 / 25939551)), (4, (23124425 / 77818653)), (6, (4423828 / 25939551)), (17, (1407563 / 77818653))]

def x7Reduce23D3K1G3C9 : X7Evidence := .floor [(0, (410870390 / 3605597589)), (3, (4021550 / 25939551)), (4, (23124425 / 77818653)), (6, (4423828 / 25939551)), (17, (1407563 / 77818653))]

def x7Reduce23D3K1G3 : ℕ → X7Evidence
  | 0 => x7Reduce23D3K1G3C0
  | 1 => x7Reduce23D3K1G3C0
  | 2 => x7Reduce23D3K1G3C0
  | 3 => x7Reduce23D3K1G3C1
  | 4 => x7Reduce23D3K1G3C2
  | 5 => x7Reduce23D3K1G3C3
  | 6 => x7Reduce23D3K1G3C4
  | 7 => x7Reduce23D3K1G3C5
  | 8 => x7Reduce23D3K1G3C6
  | 9 => x7Reduce23D3K1G3C7
  | 10 => x7Reduce23D3K1G3C8
  | 11 => x7Reduce23D3K1G3C9
  | _ => .floor []

def x7Reduce23D3K1G1C0 : X7Evidence := .floor [(0, (92960 / 417)), (1, (340668 / 1529)), (4, (1 / 9)), (6, (1 / 3)), (10, (1 / 9))]

def x7Reduce23D3K1G1C1 : X7Evidence := .floor [(0, (22960 / 417)), (1, (252004 / 4587)), (4, (2 / 9)), (6, (1 / 3)), (11, (1 / 18))]

def x7Reduce23D3K1G1C2 : X7Evidence := .floor [(0, (10207960 / 209887359)), (3, (699400 / 10569867)), (4, (7754741 / 31709601)), (6, (1 / 3)), (12, (1407563 / 31709601))]

def x7Reduce23D3K1G1C3 : X7Evidence := .floor [(0, (410870390 / 3605597589)), (3, (4021550 / 25939551)), (4, (23124425 / 77818653)), (6, (4423828 / 25939551)), (12, (1407563 / 77818653))]

def x7Reduce23D3K1G1 : ℕ → X7Evidence
  | 0 => x7Reduce23D3K1G1C0
  | 1 => x7Reduce23D3K1G1C0
  | 2 => x7Reduce23D3K1G1C0
  | 3 => x7Reduce23D3K1G1C0
  | 4 => x7Reduce23D3K1G1C1
  | 5 => x7Reduce23D3K1G1C1
  | 6 => x7Reduce23D3K1G1C1
  | 7 => x7Reduce23D3K1G1C2
  | 8 => x7Reduce23D3K1G1C2
  | 9 => x7Reduce23D3K1G1C2
  | 10 => x7Reduce23D3K1G1C3
  | 11 => x7Reduce23D3K1G1C3
  | _ => .floor []

def x7Reduce23D4K1G4C0 : X7Evidence := .floor [(0, (244525995 / 1204769434)), (3, (87425 / 60671842)), (4, (30161071 / 121343684)), (6, (1 / 4)), (10, (87425 / 121343684))]

def x7Reduce23D4K1G4C1 : X7Evidence := .floor [(0, (420827985 / 2085308302)), (3, (262275 / 105015526)), (4, (52158063 / 210031052)), (6, (1 / 4)), (11, (87425 / 105015526))]

def x7Reduce23D4K1G4C2 : X7Evidence := .floor [(0, (9794555 / 48918826)), (3, (87425 / 22171842)), (4, (2749624 / 11085921)), (6, (1 / 4)), (12, (87425 / 88687368))]

def x7Reduce23D4K1G4C3 : X7Evidence := .floor [(0, (5170545 / 26124494)), (3, (87425 / 14471842)), (4, (7165981 / 28943684)), (6, (1 / 4)), (13, (17485 / 14471842))]

def x7Reduce23D4K1G4C4 : X7Evidence := .floor [(0, (108077985 / 556308302)), (3, (262275 / 28015526)), (4, (13832913 / 56031052)), (6, (1 / 4)), (14, (87425 / 56031052))]

def x7Reduce23D4K1G4C5 : X7Evidence := .floor [(0, (49310655 / 262795346)), (3, (87425 / 5671842)), (4, (19501747 / 79405788)), (6, (1 / 4)), (15, (87425 / 39702894))]

def x7Reduce23D4K1G4C6 : X7Evidence := .floor [(0, (9963495 / 58019434)), (3, (87425 / 2921842)), (4, (2834417 / 11687368)), (6, (1 / 4)), (16, (87425 / 23374736))]

def x7Reduce23D4K1G4C7 : X7Evidence := .floor [(0, (11483955 / 139924906)), (3, (786825 / 7046578)), (4, (3173589 / 14093156)), (6, (1 / 4)), (17, (87425 / 7046578))]

def x7Reduce23D4K1G4C8 : X7Evidence := .floor [(0, (241163055 / 2403731726)), (3, (2360475 / 17293034)), (4, (8296817 / 34586068)), (6, (7072867 / 34586068)), (17, (87425 / 17293034))]

def x7Reduce23D4K1G4C9 : X7Evidence := .floor [(0, (241163055 / 2403731726)), (3, (2360475 / 17293034)), (4, (8296817 / 34586068)), (6, (7072867 / 34586068)), (17, (87425 / 17293034))]

def x7Reduce23D4K1G4 : ℕ → X7Evidence
  | 0 => x7Reduce23D4K1G4C0
  | 1 => x7Reduce23D4K1G4C0
  | 2 => x7Reduce23D4K1G4C0
  | 3 => x7Reduce23D4K1G4C1
  | 4 => x7Reduce23D4K1G4C2
  | 5 => x7Reduce23D4K1G4C3
  | 6 => x7Reduce23D4K1G4C4
  | 7 => x7Reduce23D4K1G4C5
  | 8 => x7Reduce23D4K1G4C6
  | 9 => x7Reduce23D4K1G4C7
  | 10 => x7Reduce23D4K1G4C8
  | 11 => x7Reduce23D4K1G4C9
  | _ => .floor []

def x7Reduce23D5K1G5C0 : X7Evidence := .floor [(0, (3381 / 3475)), (1, (358463 / 382250)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce23D5K1G5C1 : X7Evidence := .floor [(0, (3381 / 3475)), (1, (358463 / 382250)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce23D5K1G5C2 : X7Evidence := .floor [(0, (3381 / 3475)), (1, (358463 / 382250)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce23D5K1G5C3 : X7Evidence := .floor [(0, (3381 / 3475)), (1, (358463 / 382250)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce23D5K1G5C4 : X7Evidence := .floor [(0, (3381 / 3475)), (1, (358463 / 382250)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce23D5K1G5C5 : X7Evidence := .floor [(0, (3381 / 3475)), (1, (358463 / 382250)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce23D5K1G5C6 : X7Evidence := .floor [(0, (3381 / 3475)), (1, (358463 / 382250)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce23D5K1G5C7 : X7Evidence := .floor [(0, (3381 / 3475)), (1, (358463 / 382250)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce23D5K1G5C8 : X7Evidence := .floor [(0, (3381 / 3475)), (1, (358463 / 382250)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce23D5K1G5C9 : X7Evidence := .floor [(0, (3381 / 3475)), (1, (358463 / 382250)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce23D5K1G5 : ℕ → X7Evidence
  | 0 => x7Reduce23D5K1G5C0
  | 1 => x7Reduce23D5K1G5C0
  | 2 => x7Reduce23D5K1G5C0
  | 3 => x7Reduce23D5K1G5C1
  | 4 => x7Reduce23D5K1G5C2
  | 5 => x7Reduce23D5K1G5C3
  | 6 => x7Reduce23D5K1G5C4
  | 7 => x7Reduce23D5K1G5C5
  | 8 => x7Reduce23D5K1G5C6
  | 9 => x7Reduce23D5K1G5C7
  | 10 => x7Reduce23D5K1G5C8
  | 11 => x7Reduce23D5K1G5C9
  | _ => .floor []

def x7Reduce23D5K1G1C0 : X7Evidence := .floor [(0, (3381 / 3475)), (1, (358463 / 382250)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce23D5K1G1C1 : X7Evidence := .floor [(0, (3381 / 3475)), (1, (358463 / 382250)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce23D5K1G1C2 : X7Evidence := .floor [(0, (3381 / 3475)), (1, (358463 / 382250)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce23D5K1G1 : ℕ → X7Evidence
  | 0 => x7Reduce23D5K1G1C0
  | 1 => x7Reduce23D5K1G1C0
  | 2 => x7Reduce23D5K1G1C0
  | 3 => x7Reduce23D5K1G1C0
  | 4 => x7Reduce23D5K1G1C0
  | 5 => x7Reduce23D5K1G1C0
  | 6 => x7Reduce23D5K1G1C1
  | 7 => x7Reduce23D5K1G1C1
  | 8 => x7Reduce23D5K1G1C1
  | 9 => x7Reduce23D5K1G1C1
  | 10 => x7Reduce23D5K1G1C1
  | 11 => x7Reduce23D5K1G1C2
  | _ => .floor []

def x7Reduce23Cases : X7Type → ℕ → X7Evidence
  | ⟨1, 2, 0⟩ => x7Reduce23D1K2G1
  | ⟨1, 5, 0⟩ => x7Reduce23D1K5G1
  | ⟨2, 1, 0⟩ => x7Reduce23D2K1G2
  | ⟨2, 1, 1⟩ => x7Reduce23D2K1G1
  | ⟨2, 2, 0⟩ => x7Reduce23D2K2G2
  | ⟨2, 2, 1⟩ => x7Reduce23D2K2G1
  | ⟨3, 1, 0⟩ => x7Reduce23D3K1G3
  | ⟨3, 1, 1⟩ => x7Reduce23D3K1G1
  | ⟨3, 1, 2⟩ => x7Reduce23D3K1G1
  | ⟨4, 1, 0⟩ => x7Reduce23D4K1G4
  | ⟨5, 1, 0⟩ => x7Reduce23D5K1G5
  | ⟨5, 1, 1⟩ => x7Reduce23D5K1G1
  | ⟨5, 1, 2⟩ => x7Reduce23D5K1G1
  | ⟨5, 1, 3⟩ => x7Reduce23D5K1G1
  | ⟨5, 1, 4⟩ => x7Reduce23D5K1G1
  | _ => fun _ => .floor []

theorem x7Reduce23Cases_ok : ∀ ty ∈ x7NonSurvivors, ∀ q ≤ 11,
    (x7Reduce23Cases ty q).ok x7Reduce23Cell ty q = true := by
  intro ty hty q hq
  simp only [x7NonSurvivors, List.mem_cons, List.not_mem_nil, or_false] at hty
  rcases hty with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> interval_cases q <;> decide +kernel

def x7Reduce23Strip : X7Strip x7NonSurvivors := ⟨x7Reduce23Cell, x7Reduce23Cases, x7Reduce23Cases_ok⟩

end Erdos361.Certificates.Row24Signed
