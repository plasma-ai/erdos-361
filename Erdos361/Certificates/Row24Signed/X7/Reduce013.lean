module

public import Erdos361.Certificates.Row24Signed.X7Checker
import Mathlib.Tactic.IntervalCases

/-! # Donor cuts for the lower packing reduction -/

@[expose] public section

namespace Erdos361.Certificates.Row24Signed

def x7Reduce13Cell : Cell := ⟨(11 / 25), (30801 / 70000), (18 / 77), (-24 / 77), (-13103 / 40000), (49 / 50), 0⟩

def x7Reduce13D1K2G1C0 : X7Evidence := .floor [(1, (15000 / 39199)), (2, 1), (4, (116189 / 274393)), (6, (144199 / 274393)), (10, (14005 / 548786))]

def x7Reduce13D1K2G1C1 : X7Evidence := .floor [(0, (1017691 / 231)), (1, (145400 / 33)), (2, (5 / 6)), (6, (2 / 3)), (11, (1 / 6))]

def x7Reduce13D1K2G1C2 : X7Evidence := .floor [(0, (757303 / 231)), (1, (108200 / 33)), (2, (2 / 3)), (6, (2 / 3)), (12, (1 / 6))]

def x7Reduce13D1K2G1C3 : X7Evidence := .floor [(0, (496915 / 231)), (1, (71000 / 33)), (2, (1 / 2)), (6, (2 / 3)), (13, (1 / 6))]

def x7Reduce13D1K2G1C4 : X7Evidence := .floor [(0, (236527 / 231)), (1, (33800 / 33)), (2, (1 / 3)), (6, (2 / 3)), (14, (1 / 6))]

def x7Reduce13D1K2G1C5 : X7Evidence := .floor [(1, (2571125 / 1018347)), (3, (21671500 / 7128429)), (5, (5873278 / 7128429)), (14, (2656391 / 14256858)), (15, (2796515 / 7128429))]

def x7Reduce13D1K2G1C6 : X7Evidence := .floor [(0, (2143 / 78881)), (3, (34400 / 78881)), (4, (24319 / 78881)), (14, (1767 / 157762)), (15, (4157 / 78881))]

def x7Reduce13D1K2G1C7 : X7Evidence := .floor [(0, (2143 / 78881)), (3, (34400 / 78881)), (4, (24319 / 78881)), (14, (1767 / 157762)), (15, (4157 / 78881))]

def x7Reduce13D1K2G1 : ℕ → X7Evidence
  | 0 => x7Reduce13D1K2G1C0
  | 1 => x7Reduce13D1K2G1C0
  | 2 => x7Reduce13D1K2G1C0
  | 3 => x7Reduce13D1K2G1C0
  | 4 => x7Reduce13D1K2G1C0
  | 5 => x7Reduce13D1K2G1C1
  | 6 => x7Reduce13D1K2G1C2
  | 7 => x7Reduce13D1K2G1C3
  | 8 => x7Reduce13D1K2G1C4
  | 9 => x7Reduce13D1K2G1C5
  | 10 => x7Reduce13D1K2G1C6
  | 11 => x7Reduce13D1K2G1C7
  | _ => .floor []

def x7Reduce13D1K5G1C0 : X7Evidence := .floor [(0, (141197 / 5500)), (1, (1127 / 44)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce13D1K5G1C1 : X7Evidence := .floor [(0, (141197 / 5500)), (1, (1127 / 44)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce13D1K5G1 : ℕ → X7Evidence
  | 0 => x7Reduce13D1K5G1C0
  | 1 => x7Reduce13D1K5G1C0
  | 2 => x7Reduce13D1K5G1C0
  | 3 => x7Reduce13D1K5G1C0
  | 4 => x7Reduce13D1K5G1C0
  | 5 => x7Reduce13D1K5G1C0
  | 6 => x7Reduce13D1K5G1C0
  | 7 => x7Reduce13D1K5G1C0
  | 8 => x7Reduce13D1K5G1C0
  | 9 => x7Reduce13D1K5G1C0
  | 10 => x7Reduce13D1K5G1C0
  | 11 => x7Reduce13D1K5G1C1
  | _ => .floor []

def x7Reduce13D2K1G2C0 : X7Evidence := .floor [(0, (2020169 / 154)), (1, (144300 / 11)), (2, (1 / 2)), (6, (1 / 2)), (10, (1 / 4))]

def x7Reduce13D2K1G2C1 : X7Evidence := .floor [(0, (1759781 / 154)), (1, (125700 / 11)), (2, (1 / 4)), (6, (1 / 2)), (11, (1 / 4))]

def x7Reduce13D2K1G2C2 : X7Evidence := .floor [(0, (214199 / 22)), (1, (107100 / 11)), (6, (1 / 2)), (12, (1 / 4))]

def x7Reduce13D2K1G2C3 : X7Evidence := .floor [(0, (137199 / 22)), (1, (68600 / 11)), (4, (1 / 10)), (6, (1 / 2)), (13, (1 / 5))]

def x7Reduce13D2K1G2C4 : X7Evidence := .floor [(0, (257597 / 66)), (1, (128800 / 33)), (4, (1 / 6)), (6, (1 / 2)), (14, (1 / 6))]

def x7Reduce13D2K1G2C5 : X7Evidence := .floor [(0, (49199 / 22)), (1, (24600 / 11)), (4, (3 / 14)), (6, (1 / 2)), (15, (1 / 7))]

def x7Reduce13D2K1G2C6 : X7Evidence := .floor [(0, (21699 / 22)), (1, (10850 / 11)), (4, (1 / 4)), (6, (1 / 2)), (16, (1 / 8))]

def x7Reduce13D2K1G2C7 : X7Evidence := .floor [(1, (76125 / 105677)), (3, (6208000 / 5178173)), (4, (9100895 / 41425384)), (16, (1 / 16)), (17, (804203 / 10356346))]

def x7Reduce13D2K1G2C8 : X7Evidence := .floor [(1, (39 / 1100)), (3, (1 / 2)), (4, (29679203 / 77000000)), (16, (2387173 / 154000000)), (17, (804203 / 19250000))]

def x7Reduce13D2K1G2C9 : X7Evidence := .floor [(1, (39 / 1100)), (3, (1 / 2)), (4, (29679203 / 77000000)), (16, (2387173 / 154000000)), (17, (804203 / 19250000))]

def x7Reduce13D2K1G2 : ℕ → X7Evidence
  | 0 => x7Reduce13D2K1G2C0
  | 1 => x7Reduce13D2K1G2C0
  | 2 => x7Reduce13D2K1G2C0
  | 3 => x7Reduce13D2K1G2C1
  | 4 => x7Reduce13D2K1G2C2
  | 5 => x7Reduce13D2K1G2C3
  | 6 => x7Reduce13D2K1G2C4
  | 7 => x7Reduce13D2K1G2C5
  | 8 => x7Reduce13D2K1G2C6
  | 9 => x7Reduce13D2K1G2C7
  | 10 => x7Reduce13D2K1G2C8
  | 11 => x7Reduce13D2K1G2C9
  | _ => .floor []

def x7Reduce13D2K1G1C0 : X7Evidence := .floor [(0, (2020169 / 154)), (1, (144300 / 11)), (2, (1 / 2)), (6, (1 / 2)), (10, (1 / 4))]

def x7Reduce13D2K1G1C1 : X7Evidence := .floor [(0, (214199 / 22)), (1, (107100 / 11)), (6, (1 / 2)), (11, (1 / 4))]

def x7Reduce13D2K1G1C2 : X7Evidence := .floor [(0, (257597 / 66)), (1, (128800 / 33)), (4, (1 / 6)), (6, (1 / 2)), (12, (1 / 6))]

def x7Reduce13D2K1G1C3 : X7Evidence := .floor [(0, (21699 / 22)), (1, (10850 / 11)), (4, (1 / 4)), (6, (1 / 2)), (13, (1 / 8))]

def x7Reduce13D2K1G1C4 : X7Evidence := .shell [(0, (242089 / 400)), (1, (9695 / 16)), (3, (7 / 4))] [[(1, (739 / 2200)), (3, (1 / 4))], [(0, (7889 / 4810)), (3, (1120 / 481)), (4, (6899 / 1924)), (5, (1127 / 1924)), (7, (8493 / 962))], [(1, (1459 / 440)), (3, (5 / 4)), (5, 1), (6, 1)], [(1, (35000 / 67259)), (2, (19537 / 134518)), (4, (357994 / 67259)), (5, (290735 / 67259)), (7, (91120 / 67259))]]

def x7Reduce13D2K1G1C5 : X7Evidence := .floor [(1, (39 / 1100)), (3, (1 / 2)), (4, (29679203 / 77000000)), (13, (1120797 / 30800000)), (14, (804203 / 38500000))]

def x7Reduce13D2K1G1 : ℕ → X7Evidence
  | 0 => x7Reduce13D2K1G1C0
  | 1 => x7Reduce13D2K1G1C0
  | 2 => x7Reduce13D2K1G1C0
  | 3 => x7Reduce13D2K1G1C1
  | 4 => x7Reduce13D2K1G1C1
  | 5 => x7Reduce13D2K1G1C2
  | 6 => x7Reduce13D2K1G1C2
  | 7 => x7Reduce13D2K1G1C3
  | 8 => x7Reduce13D2K1G1C3
  | 9 => x7Reduce13D2K1G1C4
  | 10 => x7Reduce13D2K1G1C4
  | 11 => x7Reduce13D2K1G1C5
  | _ => .floor []

def x7Reduce13D2K2G2C0 : X7Evidence := .floor [(0, (125 / 616)), (4, (151 / 616)), (6, (155 / 616)), (10, (1 / 616))]

def x7Reduce13D2K2G2C1 : X7Evidence := .floor [(0, (53709 / 267740)), (3, (80 / 40161)), (4, (13067 / 53548)), (6, (40481 / 160644)), (11, (80 / 40161))]

def x7Reduce13D2K2G2C2 : X7Evidence := .floor [(0, (5557 / 28220)), (3, (80 / 15521)), (4, (15041 / 62084)), (6, (15681 / 62084)), (12, (40 / 15521))]

def x7Reduce13D2K2G2C3 : X7Evidence := .floor [(0, (83381 / 438460)), (3, (240 / 21923)), (4, (20963 / 87692)), (6, (22243 / 87692)), (13, (80 / 21923))]

def x7Reduce13D2K2G2C4 : X7Evidence := .floor [(0, (3709 / 21340)), (3, (80 / 3201)), (4, (987 / 4268)), (6, (3281 / 12804)), (14, (20 / 3201))]

def x7Reduce13D2K2G2C5 : X7Evidence := .floor [(1, (238375 / 659681)), (3, (349500 / 419797)), (4, (421385 / 4617767)), (14, (699397 / 18471068)), (15, (9929 / 659681))]

def x7Reduce13D2K2G2C6 : X7Evidence := .floor [(1, (2427125 / 9859971)), (3, (49349500 / 69019797)), (4, (3336302 / 23006599)), (14, (8271331 / 276079188)), (15, (49645 / 9859971))]

def x7Reduce13D2K2G2C7 : X7Evidence := .floor [(1, (2427125 / 9859971)), (3, (49349500 / 69019797)), (4, (3336302 / 23006599)), (14, (8271331 / 276079188)), (15, (49645 / 9859971))]

def x7Reduce13D2K2G2 : ℕ → X7Evidence
  | 0 => x7Reduce13D2K2G2C0
  | 1 => x7Reduce13D2K2G2C0
  | 2 => x7Reduce13D2K2G2C0
  | 3 => x7Reduce13D2K2G2C0
  | 4 => x7Reduce13D2K2G2C0
  | 5 => x7Reduce13D2K2G2C1
  | 6 => x7Reduce13D2K2G2C2
  | 7 => x7Reduce13D2K2G2C3
  | 8 => x7Reduce13D2K2G2C4
  | 9 => x7Reduce13D2K2G2C5
  | 10 => x7Reduce13D2K2G2C6
  | 11 => x7Reduce13D2K2G2C7
  | _ => .floor []

def x7Reduce13D2K2G1C0 : X7Evidence := .floor [(0, (125 / 616)), (4, (151 / 616)), (6, (155 / 616)), (10, (1 / 616))]

def x7Reduce13D2K2G1C1 : X7Evidence := .floor [(0, (5557 / 28220)), (3, (80 / 15521)), (4, (15041 / 62084)), (6, (15681 / 62084)), (11, (40 / 15521))]

def x7Reduce13D2K2G1C2 : X7Evidence := .floor [(0, (3709 / 21340)), (3, (80 / 3201)), (4, (987 / 4268)), (6, (3281 / 12804)), (12, (20 / 3201))]

def x7Reduce13D2K2G1C3 : X7Evidence := .shell [(0, (242089 / 400)), (1, (9695 / 16)), (3, (7 / 4))] [[(1, (739 / 2200)), (3, (1 / 4))], [(0, (7889 / 4810)), (3, (1120 / 481)), (4, (8823 / 1924)), (5, (6899 / 1924)), (7, (8493 / 962))], [(1, (122500 / 114981)), (2, (136759 / 459924)), (5, (88958 / 114981)), (6, (370966 / 114981)), (7, (282008 / 38327))], [(1, (35000 / 67259)), (2, (19537 / 134518)), (4, (156217 / 67259)), (5, (357994 / 67259)), (7, (91120 / 67259))]]

def x7Reduce13D2K2G1C4 : X7Evidence := .floor [(1, (2427125 / 9859971)), (3, (49349500 / 69019797)), (4, (3336302 / 23006599)), (12, (2988787 / 92026396)), (13, (49645 / 19719942))]

def x7Reduce13D2K2G1 : ℕ → X7Evidence
  | 0 => x7Reduce13D2K2G1C0
  | 1 => x7Reduce13D2K2G1C0
  | 2 => x7Reduce13D2K2G1C0
  | 3 => x7Reduce13D2K2G1C0
  | 4 => x7Reduce13D2K2G1C0
  | 5 => x7Reduce13D2K2G1C1
  | 6 => x7Reduce13D2K2G1C1
  | 7 => x7Reduce13D2K2G1C2
  | 8 => x7Reduce13D2K2G1C2
  | 9 => x7Reduce13D2K2G1C3
  | 10 => x7Reduce13D2K2G1C3
  | 11 => x7Reduce13D2K2G1C4
  | _ => .floor []

def x7Reduce13D3K1G3C0 : X7Evidence := .floor [(0, (298204 / 33)), (1, (99400 / 11)), (6, (1 / 3)), (10, (1 / 6))]

def x7Reduce13D3K1G3C1 : X7Evidence := .floor [(0, (509612 / 99)), (1, (509600 / 99)), (4, (1 / 9)), (6, (1 / 3)), (11, (1 / 9))]

def x7Reduce13D3K1G3C2 : X7Evidence := .floor [(0, (105704 / 33)), (1, (105700 / 33)), (4, (1 / 6)), (6, (1 / 3)), (12, (1 / 12))]

def x7Reduce13D3K1G3C3 : X7Evidence := .floor [(0, (67204 / 33)), (1, (22400 / 11)), (4, (1 / 5)), (6, (1 / 3)), (13, (1 / 15))]

def x7Reduce13D3K1G3C4 : X7Evidence := .floor [(0, (124612 / 99)), (1, (124600 / 99)), (4, (2 / 9)), (6, (1 / 3)), (14, (1 / 18))]

def x7Reduce13D3K1G3C5 : X7Evidence := .floor [(0, (23204 / 33)), (1, (23200 / 33)), (4, (5 / 21)), (6, (1 / 3)), (15, (1 / 21))]

def x7Reduce13D3K1G3C6 : X7Evidence := .floor [(0, (9454 / 33)), (1, (3150 / 11)), (4, (1 / 4)), (6, (1 / 3)), (16, (1 / 24))]

def x7Reduce13D3K1G3C7 : X7Evidence := .floor [(1, (132125 / 317031)), (3, (13811500 / 15534519)), (4, (12463271 / 62138076)), (16, (1 / 24)), (17, (383906 / 15534519))]

def x7Reduce13D3K1G3C8 : X7Evidence := .floor [(1, (164 / 825)), (3, (2 / 3)), (4, (14629453 / 57750000)), (16, (3084923 / 115500000)), (17, (191953 / 14437500))]

def x7Reduce13D3K1G3C9 : X7Evidence := .floor [(1, (164 / 825)), (3, (2 / 3)), (4, (14629453 / 57750000)), (16, (3084923 / 115500000)), (17, (191953 / 14437500))]

def x7Reduce13D3K1G3 : ℕ → X7Evidence
  | 0 => x7Reduce13D3K1G3C0
  | 1 => x7Reduce13D3K1G3C0
  | 2 => x7Reduce13D3K1G3C0
  | 3 => x7Reduce13D3K1G3C1
  | 4 => x7Reduce13D3K1G3C2
  | 5 => x7Reduce13D3K1G3C3
  | 6 => x7Reduce13D3K1G3C4
  | 7 => x7Reduce13D3K1G3C5
  | 8 => x7Reduce13D3K1G3C6
  | 9 => x7Reduce13D3K1G3C7
  | 10 => x7Reduce13D3K1G3C8
  | 11 => x7Reduce13D3K1G3C9
  | _ => .floor []

def x7Reduce13D3K1G1C0 : X7Evidence := .floor [(0, (509612 / 99)), (1, (509600 / 99)), (4, (1 / 9)), (6, (1 / 3)), (10, (1 / 9))]

def x7Reduce13D3K1G1C1 : X7Evidence := .floor [(0, (124612 / 99)), (1, (124600 / 99)), (4, (2 / 9)), (6, (1 / 3)), (11, (1 / 18))]

def x7Reduce13D3K1G1C2 : X7Evidence := .floor [(0, (92 / 1815)), (3, (1280 / 17787)), (4, (4327 / 17787)), (6, (1 / 3)), (12, (267 / 5929))]

def x7Reduce13D3K1G1C3 : X7Evidence := .floor [(0, (25921 / 214005)), (3, (7360 / 42801)), (4, (12665 / 42801)), (6, (7058 / 42801)), (12, (267 / 14267))]

def x7Reduce13D3K1G1 : ℕ → X7Evidence
  | 0 => x7Reduce13D3K1G1C0
  | 1 => x7Reduce13D3K1G1C0
  | 2 => x7Reduce13D3K1G1C0
  | 3 => x7Reduce13D3K1G1C0
  | 4 => x7Reduce13D3K1G1C1
  | 5 => x7Reduce13D3K1G1C1
  | 6 => x7Reduce13D3K1G1C1
  | 7 => x7Reduce13D3K1G1C2
  | 8 => x7Reduce13D3K1G1C2
  | 9 => x7Reduce13D3K1G1C2
  | 10 => x7Reduce13D3K1G1C3
  | 11 => x7Reduce13D3K1G1C3
  | _ => .floor []

def x7Reduce13D4K1G4C0 : X7Evidence := .floor [(0, (20161 / 99660)), (3, (80 / 34881)), (4, (34561 / 139524)), (6, (1 / 4)), (10, (40 / 34881))]

def x7Reduce13D4K1G4C1 : X7Evidence := .floor [(0, (243381 / 1212860)), (3, (240 / 60643)), (4, (60003 / 242572)), (6, (1 / 4)), (11, (80 / 60643))]

def x7Reduce13D4K1G4C2 : X7Evidence := .floor [(0, (51127 / 257620)), (3, (80 / 12881)), (4, (12721 / 51524)), (6, (1 / 4)), (12, (20 / 12881))]

def x7Reduce13D4K1G4C3 : X7Evidence := .floor [(0, (33127 / 169620)), (3, (80 / 8481)), (4, (8353 / 33924)), (6, (1 / 4)), (13, (16 / 8481))]

def x7Reduce13D4K1G4C4 : X7Evidence := .floor [(0, (63381 / 332860)), (3, (240 / 16643)), (4, (16323 / 66572)), (6, (1 / 4)), (14, (40 / 16643))]

def x7Reduce13D4K1G4C5 : X7Evidence := .floor [(0, (87889 / 483340)), (3, (560 / 24167)), (4, (23527 / 96668)), (6, (1 / 4)), (15, (80 / 24167))]

def x7Reduce13D4K1G4C6 : X7Evidence := .floor [(0, (557 / 3420)), (3, (80 / 1881)), (4, (1801 / 7524)), (6, (1 / 4)), (16, (10 / 1881))]

def x7Reduce13D4K1G4C7 : X7Evidence := .floor [(1, (283325 / 1261964)), (3, (209325 / 315491)), (4, (61429 / 315491)), (6, (36391 / 1261964)), (16, (69775 / 2523928))]

def x7Reduce13D4K1G4C8 : X7Evidence := .floor [(1, (283325 / 1261964)), (3, (209325 / 315491)), (4, (61429 / 315491)), (6, (36391 / 1261964)), (16, (69775 / 2523928))]

def x7Reduce13D4K1G4C9 : X7Evidence := .floor [(1, (283325 / 1261964)), (3, (209325 / 315491)), (4, (61429 / 315491)), (6, (36391 / 1261964)), (16, (69775 / 2523928))]

def x7Reduce13D4K1G4 : ℕ → X7Evidence
  | 0 => x7Reduce13D4K1G4C0
  | 1 => x7Reduce13D4K1G4C0
  | 2 => x7Reduce13D4K1G4C0
  | 3 => x7Reduce13D4K1G4C1
  | 4 => x7Reduce13D4K1G4C2
  | 5 => x7Reduce13D4K1G4C3
  | 6 => x7Reduce13D4K1G4C4
  | 7 => x7Reduce13D4K1G4C5
  | 8 => x7Reduce13D4K1G4C6
  | 9 => x7Reduce13D4K1G4C7
  | 10 => x7Reduce13D4K1G4C8
  | 11 => x7Reduce13D4K1G4C9
  | _ => .floor []

def x7Reduce13D5K1G5C0 : X7Evidence := .floor [(0, (141197 / 5500)), (1, (1127 / 44)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce13D5K1G5C1 : X7Evidence := .floor [(0, (141197 / 5500)), (1, (1127 / 44)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce13D5K1G5C2 : X7Evidence := .floor [(0, (141197 / 5500)), (1, (1127 / 44)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce13D5K1G5C3 : X7Evidence := .floor [(0, (141197 / 5500)), (1, (1127 / 44)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce13D5K1G5C4 : X7Evidence := .floor [(0, (141197 / 5500)), (1, (1127 / 44)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce13D5K1G5C5 : X7Evidence := .floor [(0, (141197 / 5500)), (1, (1127 / 44)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce13D5K1G5C6 : X7Evidence := .floor [(0, (141197 / 5500)), (1, (1127 / 44)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce13D5K1G5C7 : X7Evidence := .floor [(0, (141197 / 5500)), (1, (1127 / 44)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce13D5K1G5C8 : X7Evidence := .floor [(0, (141197 / 5500)), (1, (1127 / 44)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce13D5K1G5C9 : X7Evidence := .floor [(0, (141197 / 5500)), (1, (1127 / 44)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce13D5K1G5 : ℕ → X7Evidence
  | 0 => x7Reduce13D5K1G5C0
  | 1 => x7Reduce13D5K1G5C0
  | 2 => x7Reduce13D5K1G5C0
  | 3 => x7Reduce13D5K1G5C1
  | 4 => x7Reduce13D5K1G5C2
  | 5 => x7Reduce13D5K1G5C3
  | 6 => x7Reduce13D5K1G5C4
  | 7 => x7Reduce13D5K1G5C5
  | 8 => x7Reduce13D5K1G5C6
  | 9 => x7Reduce13D5K1G5C7
  | 10 => x7Reduce13D5K1G5C8
  | 11 => x7Reduce13D5K1G5C9
  | _ => .floor []

def x7Reduce13D5K1G1C0 : X7Evidence := .floor [(0, (141197 / 5500)), (1, (1127 / 44)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce13D5K1G1C1 : X7Evidence := .floor [(0, (141197 / 5500)), (1, (1127 / 44)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce13D5K1G1C2 : X7Evidence := .floor [(0, (141197 / 5500)), (1, (1127 / 44)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce13D5K1G1 : ℕ → X7Evidence
  | 0 => x7Reduce13D5K1G1C0
  | 1 => x7Reduce13D5K1G1C0
  | 2 => x7Reduce13D5K1G1C0
  | 3 => x7Reduce13D5K1G1C0
  | 4 => x7Reduce13D5K1G1C0
  | 5 => x7Reduce13D5K1G1C0
  | 6 => x7Reduce13D5K1G1C1
  | 7 => x7Reduce13D5K1G1C1
  | 8 => x7Reduce13D5K1G1C1
  | 9 => x7Reduce13D5K1G1C1
  | 10 => x7Reduce13D5K1G1C1
  | 11 => x7Reduce13D5K1G1C2
  | _ => .floor []

def x7Reduce13Cases : X7Type → ℕ → X7Evidence
  | ⟨1, 2, 0⟩ => x7Reduce13D1K2G1
  | ⟨1, 5, 0⟩ => x7Reduce13D1K5G1
  | ⟨2, 1, 0⟩ => x7Reduce13D2K1G2
  | ⟨2, 1, 1⟩ => x7Reduce13D2K1G1
  | ⟨2, 2, 0⟩ => x7Reduce13D2K2G2
  | ⟨2, 2, 1⟩ => x7Reduce13D2K2G1
  | ⟨3, 1, 0⟩ => x7Reduce13D3K1G3
  | ⟨3, 1, 1⟩ => x7Reduce13D3K1G1
  | ⟨3, 1, 2⟩ => x7Reduce13D3K1G1
  | ⟨4, 1, 0⟩ => x7Reduce13D4K1G4
  | ⟨5, 1, 0⟩ => x7Reduce13D5K1G5
  | ⟨5, 1, 1⟩ => x7Reduce13D5K1G1
  | ⟨5, 1, 2⟩ => x7Reduce13D5K1G1
  | ⟨5, 1, 3⟩ => x7Reduce13D5K1G1
  | ⟨5, 1, 4⟩ => x7Reduce13D5K1G1
  | _ => fun _ => .floor []

theorem x7Reduce13Cases_ok : ∀ ty ∈ x7NonSurvivors, ∀ q ≤ 11,
    (x7Reduce13Cases ty q).ok x7Reduce13Cell ty q = true := by
  intro ty hty q hq
  simp only [x7NonSurvivors, List.mem_cons, List.not_mem_nil, or_false] at hty
  rcases hty with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> interval_cases q <;> decide +kernel

def x7Reduce13Strip : X7Strip x7NonSurvivors := ⟨x7Reduce13Cell, x7Reduce13Cases, x7Reduce13Cases_ok⟩

end Erdos361.Certificates.Row24Signed
