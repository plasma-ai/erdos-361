module

public import Erdos361.Certificates.Row24Signed.X7Checker
import Mathlib.Tactic.IntervalCases

/-! # Donor cuts for the lower packing reduction -/

@[expose] public section

namespace Erdos361.Certificates.Row24Signed

def x7Reduce22Cell : Cell := ⟨(92681 / 210000), (185501 / 420000), (18 / 77), (-24 / 77), (-38092699 / 69500000), (1029 / 695), 0⟩

def x7Reduce22D1K2G1C0 : X7Evidence := .floor [(1, (90000 / 234499)), (2, 1), (4, (689489 / 1641493)), (6, (864499 / 1641493)), (10, (87505 / 3282986))]

def x7Reduce22D1K2G1C1 : X7Evidence := .floor [(0, (6030391 / 32109)), (1, (6045542 / 32109)), (2, (5 / 6)), (6, (2 / 3)), (11, (1 / 6))]

def x7Reduce22D1K2G1C2 : X7Evidence := .floor [(0, (4476403 / 32109)), (1, (4489886 / 32109)), (2, (2 / 3)), (6, (2 / 3)), (12, (1 / 6))]

def x7Reduce22D1K2G1C3 : X7Evidence := .floor [(0, (2922415 / 32109)), (1, (2934230 / 32109)), (2, (1 / 2)), (6, (2 / 3)), (13, (1 / 6))]

def x7Reduce22D1K2G1C4 : X7Evidence := .floor [(0, (1368427 / 32109)), (1, (1378574 / 32109)), (2, (1 / 3)), (6, (2 / 3)), (14, (1 / 6))]

def x7Reduce22D1K2G1C5 : X7Evidence := .floor [(1, (28000 / 66487)), (2, (24479 / 332435)), (5, (185561 / 997305)), (6, (283477 / 332435)), (15, (258998 / 997305))]

def x7Reduce22D1K2G1C6 : X7Evidence := .floor [(0, (262141887 / 3465548834)), (3, (2495175 / 12466003)), (4, (8563087 / 24932006)), (6, (2058227 / 24932006)), (15, (650486 / 12466003))]

def x7Reduce22D1K2G1C7 : X7Evidence := .floor [(0, (262141887 / 3465548834)), (3, (2495175 / 12466003)), (4, (8563087 / 24932006)), (6, (2058227 / 24932006)), (15, (650486 / 12466003))]

def x7Reduce22D1K2G1 : ℕ → X7Evidence
  | 0 => x7Reduce22D1K2G1C0
  | 1 => x7Reduce22D1K2G1C0
  | 2 => x7Reduce22D1K2G1C0
  | 3 => x7Reduce22D1K2G1C0
  | 4 => x7Reduce22D1K2G1C0
  | 5 => x7Reduce22D1K2G1C1
  | 6 => x7Reduce22D1K2G1C2
  | 7 => x7Reduce22D1K2G1C3
  | 8 => x7Reduce22D1K2G1C4
  | 9 => x7Reduce22D1K2G1C5
  | 10 => x7Reduce22D1K2G1C6
  | 11 => x7Reduce22D1K2G1C7
  | _ => .floor []

def x7Reduce22D1K5G1C0 : X7Evidence := .floor [(0, (202216 / 191125)), (1, (210161 / 191125)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce22D1K5G1C1 : X7Evidence := .floor [(0, (202216 / 191125)), (1, (210161 / 191125)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce22D1K5G1 : ℕ → X7Evidence
  | 0 => x7Reduce22D1K5G1C0
  | 1 => x7Reduce22D1K5G1C0
  | 2 => x7Reduce22D1K5G1C0
  | 3 => x7Reduce22D1K5G1C0
  | 4 => x7Reduce22D1K5G1C0
  | 5 => x7Reduce22D1K5G1C0
  | 6 => x7Reduce22D1K5G1C0
  | 7 => x7Reduce22D1K5G1C0
  | 8 => x7Reduce22D1K5G1C0
  | 9 => x7Reduce22D1K5G1C0
  | 10 => x7Reduce22D1K5G1C0
  | 11 => x7Reduce22D1K5G1C1
  | _ => .floor []

def x7Reduce22D2K1G2C0 : X7Evidence := .floor [(0, (12099469 / 21406)), (1, (6051889 / 10703)), (2, (1 / 2)), (6, (1 / 2)), (10, (1 / 4))]

def x7Reduce22D2K1G2C1 : X7Evidence := .floor [(0, (10545481 / 21406)), (1, (5274061 / 10703)), (2, (1 / 4)), (6, (1 / 2)), (11, (1 / 4))]

def x7Reduce22D2K1G2C2 : X7Evidence := .floor [(0, (9241 / 22)), (1, (4621 / 11)), (6, (1 / 2)), (12, (1 / 4))]

def x7Reduce22D2K1G2C3 : X7Evidence := .floor [(0, (822499 / 3058)), (1, (411319 / 1529)), (4, (1 / 10)), (6, (1 / 2)), (13, (1 / 5))]

def x7Reduce22D2K1G2C4 : X7Evidence := .floor [(0, (514499 / 3058)), (1, (257319 / 1529)), (4, (1 / 6)), (6, (1 / 2)), (14, (1 / 6))]

def x7Reduce22D2K1G2C5 : X7Evidence := .floor [(0, (294499 / 3058)), (1, (147319 / 1529)), (4, (3 / 14)), (6, (1 / 2)), (15, (1 / 7))]

def x7Reduce22D2K1G2C6 : X7Evidence := .floor [(0, (129499 / 3058)), (1, (64819 / 1529)), (4, (1 / 4)), (6, (1 / 2)), (16, (1 / 8))]

def x7Reduce22D2K1G2C7 : X7Evidence := .floor [(1, (8750 / 230967)), (4, (1557265 / 5543208)), (6, (113735 / 230967)), (16, (3497 / 3695472)), (17, (150481 / 1385802))]

def x7Reduce22D2K1G2C8 : X7Evidence := .floor [(3, (13205 / 52624)), (4, (97294429 / 239200000)), (6, (4369 / 52624)), (16, (13951529 / 5262400000)), (17, (28926219 / 657800000))]

def x7Reduce22D2K1G2C9 : X7Evidence := .floor [(3, (13205 / 52624)), (4, (97294429 / 239200000)), (6, (4369 / 52624)), (16, (13951529 / 5262400000)), (17, (28926219 / 657800000))]

def x7Reduce22D2K1G2 : ℕ → X7Evidence
  | 0 => x7Reduce22D2K1G2C0
  | 1 => x7Reduce22D2K1G2C0
  | 2 => x7Reduce22D2K1G2C0
  | 3 => x7Reduce22D2K1G2C1
  | 4 => x7Reduce22D2K1G2C2
  | 5 => x7Reduce22D2K1G2C3
  | 6 => x7Reduce22D2K1G2C4
  | 7 => x7Reduce22D2K1G2C5
  | 8 => x7Reduce22D2K1G2C6
  | 9 => x7Reduce22D2K1G2C7
  | 10 => x7Reduce22D2K1G2C8
  | 11 => x7Reduce22D2K1G2C9
  | _ => .floor []

def x7Reduce22D2K1G1C0 : X7Evidence := .floor [(0, (12099469 / 21406)), (1, (6051889 / 10703)), (2, (1 / 2)), (6, (1 / 2)), (10, (1 / 4))]

def x7Reduce22D2K1G1C1 : X7Evidence := .floor [(0, (9241 / 22)), (1, (4621 / 11)), (6, (1 / 2)), (11, (1 / 4))]

def x7Reduce22D2K1G1C2 : X7Evidence := .floor [(0, (514499 / 3058)), (1, (257319 / 1529)), (4, (1 / 6)), (6, (1 / 2)), (12, (1 / 6))]

def x7Reduce22D2K1G1C3 : X7Evidence := .floor [(0, (129499 / 3058)), (1, (64819 / 1529)), (4, (1 / 4)), (6, (1 / 2)), (13, (1 / 8))]

def x7Reduce22D2K1G1C4 : X7Evidence := .shell [(0, (135871 / 6950)), (1, (293857 / 13900)), (3, (7 / 4))] [[(1, (14099 / 30580)), (3, (1 / 4))], [(0, (107940777 / 140031658)), (3, (1027425 / 503711)), (4, (7515659 / 2014844)), (5, (1471127 / 2014844)), (7, (8603093 / 1007422))], [(1, (24107 / 6116)), (3, (5 / 4)), (5, 1), (6, 1)], [(1, (210000 / 444559)), (2, (73437 / 889118)), (4, (2352294 / 444559)), (5, (1907735 / 444559)), (7, (630120 / 444559))]]

def x7Reduce22D2K1G1C5 : X7Evidence := .floor [(3, (13205 / 52624)), (4, (97294429 / 239200000)), (6, (4369 / 52624)), (13, (1127447 / 45760000)), (14, (28926219 / 1315600000))]

def x7Reduce22D2K1G1 : ℕ → X7Evidence
  | 0 => x7Reduce22D2K1G1C0
  | 1 => x7Reduce22D2K1G1C0
  | 2 => x7Reduce22D2K1G1C0
  | 3 => x7Reduce22D2K1G1C1
  | 4 => x7Reduce22D2K1G1C1
  | 5 => x7Reduce22D2K1G1C2
  | 6 => x7Reduce22D2K1G1C2
  | 7 => x7Reduce22D2K1G1C3
  | 8 => x7Reduce22D2K1G1C3
  | 9 => x7Reduce22D2K1G1C4
  | 10 => x7Reduce22D2K1G1C4
  | 11 => x7Reduce22D2K1G1C5
  | _ => .floor []

def x7Reduce22D2K2G2C0 : X7Evidence := .floor [(0, (262500 / 1290509)), (4, (318224 / 1290509)), (6, (324095 / 1290509)), (10, (5871 / 5162036))]

def x7Reduce22D2K2G2C1 : X7Evidence := .floor [(0, (532129101 / 2646504956)), (3, (146775 / 104717822)), (4, (51478261 / 209435644)), (6, (52652461 / 209435644)), (11, (146775 / 104717822))]

def x7Reduce22D2K2G2C2 : X7Evidence := .floor [(0, (116035269 / 588077864)), (3, (7725 / 2115388)), (4, (1034519 / 4230776)), (6, (1065419 / 4230776)), (12, (7725 / 4230776))]

def x7Reduce22D2K2G2C3 : X7Evidence := .floor [(0, (2965260333 / 15582363148)), (3, (440325 / 56051666)), (4, (27145183 / 112103332)), (6, (28319383 / 112103332)), (13, (146775 / 56051666))]

def x7Reduce22D2K2G2C4 : X7Evidence := .floor [(0, (380295111 / 2204441866)), (3, (146775 / 7929647)), (4, (3744661 / 15859294)), (6, (4038211 / 15859294)), (14, (146775 / 31718588))]

def x7Reduce22D2K2G2C5 : X7Evidence := .floor [(0, (15420111 / 410634356)), (3, (146775 / 1477102)), (4, (562421 / 2954204)), (6, (797261 / 2954204)), (15, (29355 / 1477102))]

def x7Reduce22D2K2G2C6 : X7Evidence := .floor [(0, (354662553 / 6931097668)), (3, (3375825 / 24932006)), (4, (11585353 / 49864012)), (6, (10117603 / 49864012)), (15, (146775 / 24932006))]

def x7Reduce22D2K2G2C7 : X7Evidence := .floor [(0, (354662553 / 6931097668)), (3, (3375825 / 24932006)), (4, (11585353 / 49864012)), (6, (10117603 / 49864012)), (15, (146775 / 24932006))]

def x7Reduce22D2K2G2 : ℕ → X7Evidence
  | 0 => x7Reduce22D2K2G2C0
  | 1 => x7Reduce22D2K2G2C0
  | 2 => x7Reduce22D2K2G2C0
  | 3 => x7Reduce22D2K2G2C0
  | 4 => x7Reduce22D2K2G2C0
  | 5 => x7Reduce22D2K2G2C1
  | 6 => x7Reduce22D2K2G2C2
  | 7 => x7Reduce22D2K2G2C3
  | 8 => x7Reduce22D2K2G2C4
  | 9 => x7Reduce22D2K2G2C5
  | 10 => x7Reduce22D2K2G2C6
  | 11 => x7Reduce22D2K2G2C7
  | _ => .floor []

def x7Reduce22D2K2G1C0 : X7Evidence := .floor [(0, (262500 / 1290509)), (4, (318224 / 1290509)), (6, (324095 / 1290509)), (10, (5871 / 5162036))]

def x7Reduce22D2K2G1C1 : X7Evidence := .floor [(0, (116035269 / 588077864)), (3, (7725 / 2115388)), (4, (1034519 / 4230776)), (6, (1065419 / 4230776)), (11, (7725 / 4230776))]

def x7Reduce22D2K2G1C2 : X7Evidence := .floor [(0, (380295111 / 2204441866)), (3, (146775 / 7929647)), (4, (3744661 / 15859294)), (6, (4038211 / 15859294)), (12, (146775 / 31718588))]

def x7Reduce22D2K2G1C3 : X7Evidence := .shell [(0, (135871 / 6950)), (1, (293857 / 13900)), (3, (7 / 4))] [[(1, (14099 / 30580)), (3, (1 / 4))], [(0, (107940777 / 140031658)), (3, (1027425 / 503711)), (4, (9530503 / 2014844)), (5, (7515659 / 2014844)), (7, (8603093 / 1007422))], [(1, (735000 / 815681)), (2, (514059 / 3262724)), (5, (574058 / 815681)), (6, (2688666 / 815681)), (7, (6343824 / 815681))], [(1, (210000 / 444559)), (2, (73437 / 889118)), (4, (1018617 / 444559)), (5, (2352294 / 444559)), (7, (630120 / 444559))]]

def x7Reduce22D2K2G1C4 : X7Evidence := .floor [(0, (16319499 / 131396144)), (3, (33475 / 472648)), (4, (228599 / 945296)), (6, (213149 / 945296)), (13, (2575 / 945296))]

def x7Reduce22D2K2G1 : ℕ → X7Evidence
  | 0 => x7Reduce22D2K2G1C0
  | 1 => x7Reduce22D2K2G1C0
  | 2 => x7Reduce22D2K2G1C0
  | 3 => x7Reduce22D2K2G1C0
  | 4 => x7Reduce22D2K2G1C0
  | 5 => x7Reduce22D2K2G1C1
  | 6 => x7Reduce22D2K2G1C1
  | 7 => x7Reduce22D2K2G1C2
  | 8 => x7Reduce22D2K2G1C2
  | 9 => x7Reduce22D2K2G1C3
  | 10 => x7Reduce22D2K2G1C3
  | 11 => x7Reduce22D2K2G1C4
  | _ => .floor []

def x7Reduce22D3K1G3C0 : X7Evidence := .floor [(0, (1792004 / 4587)), (1, (1791448 / 4587)), (6, (1 / 3)), (10, (1 / 6))]

def x7Reduce22D3K1G3C1 : X7Evidence := .floor [(0, (340668 / 1529)), (1, (1021448 / 4587)), (4, (1 / 9)), (6, (1 / 3)), (11, (1 / 9))]

def x7Reduce22D3K1G3C2 : X7Evidence := .floor [(0, (637004 / 4587)), (1, (636448 / 4587)), (4, (1 / 6)), (6, (1 / 3)), (12, (1 / 12))]

def x7Reduce22D3K1G3C3 : X7Evidence := .floor [(0, (406004 / 4587)), (1, (405448 / 4587)), (4, (1 / 5)), (6, (1 / 3)), (13, (1 / 15))]

def x7Reduce22D3K1G3C4 : X7Evidence := .floor [(0, (252004 / 4587)), (1, (83816 / 1529)), (4, (2 / 9)), (6, (1 / 3)), (14, (1 / 18))]

def x7Reduce22D3K1G3C5 : X7Evidence := .floor [(0, (142004 / 4587)), (1, (141448 / 4587)), (4, (5 / 21)), (6, (1 / 3)), (15, (1 / 21))]

def x7Reduce22D3K1G3C6 : X7Evidence := .floor [(0, (59504 / 4587)), (1, (58948 / 4587)), (4, (1 / 4)), (6, (1 / 3)), (16, (1 / 24))]

def x7Reduce22D3K1G3C7 : X7Evidence := .floor [(3, (34750000 / 400230897)), (4, (97265162 / 400230897)), (6, (43491045 / 133410299)), (16, (734291 / 800461794)), (17, (17705423 / 400230897))]

def x7Reduce22D3K1G3C8 : X7Evidence := .floor [(3, (695 / 3432)), (4, (4573391 / 15600000)), (6, (177 / 1144)), (16, (734291 / 343200000)), (17, (769801 / 42900000))]

def x7Reduce22D3K1G3C9 : X7Evidence := .floor [(3, (695 / 3432)), (4, (4573391 / 15600000)), (6, (177 / 1144)), (16, (734291 / 343200000)), (17, (769801 / 42900000))]

def x7Reduce22D3K1G3 : ℕ → X7Evidence
  | 0 => x7Reduce22D3K1G3C0
  | 1 => x7Reduce22D3K1G3C0
  | 2 => x7Reduce22D3K1G3C0
  | 3 => x7Reduce22D3K1G3C1
  | 4 => x7Reduce22D3K1G3C2
  | 5 => x7Reduce22D3K1G3C3
  | 6 => x7Reduce22D3K1G3C4
  | 7 => x7Reduce22D3K1G3C5
  | 8 => x7Reduce22D3K1G3C6
  | 9 => x7Reduce22D3K1G3C7
  | 10 => x7Reduce22D3K1G3C8
  | 11 => x7Reduce22D3K1G3C9
  | _ => .floor []

def x7Reduce22D3K1G1C0 : X7Evidence := .floor [(0, (340668 / 1529)), (1, (1021448 / 4587)), (4, (1 / 9)), (6, (1 / 3)), (10, (1 / 9))]

def x7Reduce22D3K1G1C1 : X7Evidence := .floor [(0, (252004 / 4587)), (1, (83816 / 1529)), (4, (2 / 9)), (6, (1 / 3)), (11, (1 / 18))]

def x7Reduce22D3K1G1C2 : X7Evidence := .floor [(0, (2937164 / 119165673)), (3, (391400 / 6001149)), (4, (4406627 / 18003447)), (6, (1 / 3)), (12, (797261 / 18003447))]

def x7Reduce22D3K1G1C3 : X7Evidence := .floor [(0, (118220851 / 2053641183)), (3, (2250550 / 14774397)), (4, (13179875 / 44323191)), (6, (2533016 / 14774397)), (12, (797261 / 44323191))]

def x7Reduce22D3K1G1 : ℕ → X7Evidence
  | 0 => x7Reduce22D3K1G1C0
  | 1 => x7Reduce22D3K1G1C0
  | 2 => x7Reduce22D3K1G1C0
  | 3 => x7Reduce22D3K1G1C0
  | 4 => x7Reduce22D3K1G1C1
  | 5 => x7Reduce22D3K1G1C1
  | 6 => x7Reduce22D3K1G1C1
  | 7 => x7Reduce22D3K1G1C2
  | 8 => x7Reduce22D3K1G1C2
  | 9 => x7Reduce22D3K1G1C2
  | 10 => x7Reduce22D3K1G1C3
  | 11 => x7Reduce22D3K1G1C3
  | _ => .floor []

def x7Reduce22D4K1G4C0 : X7Evidence := .floor [(0, (81328097 / 402292132)), (3, (48925 / 30388974)), (4, (15096637 / 60777948)), (6, (1 / 4)), (10, (48925 / 60777948))]

def x7Reduce22D4K1G4C1 : X7Evidence := .floor [(0, (419202873 / 2091629188)), (3, (146775 / 52666922)), (4, (26137761 / 105333844)), (6, (1 / 4)), (11, (48925 / 52666922))]

def x7Reduce22D4K1G4C2 : X7Evidence := .floor [(0, (1137783 / 5745148)), (3, (48925 / 11138974)), (4, (2760281 / 11138974)), (6, (1 / 4)), (12, (48925 / 44555896))]

def x7Reduce22D4K1G4C3 : X7Evidence := .floor [(0, (18778097 / 96492132)), (3, (48925 / 7288974)), (4, (3605347 / 14577948)), (6, (1 / 4)), (13, (9785 / 7288974))]

def x7Reduce22D4K1G4C4 : X7Evidence := .floor [(0, (106452873 / 562629188)), (3, (146775 / 14166922)), (4, (6985611 / 28333844)), (6, (1 / 4)), (14, (48925 / 28333844))]

def x7Reduce22D4K1G4C5 : X7Evidence := .floor [(0, (144140037 / 803134772)), (3, (48925 / 2888974)), (4, (9915709 / 40445636)), (6, (1 / 4)), (15, (48925 / 20222818))]

def x7Reduce22D4K1G4C6 : X7Evidence := .floor [(0, (3140597 / 20042132)), (3, (48925 / 1513974)), (4, (1465049 / 6055896)), (6, (1 / 4)), (16, (48925 / 12111792))]

def x7Reduce22D4K1G4C7 : X7Evidence := .floor [(3, (19546875 / 133410299)), (4, (475155561 / 2134564784)), (6, (31700420 / 133410299)), (16, (6608619 / 4269129568)), (17, (6484627 / 533641196))]

def x7Reduce22D4K1G4C8 : X7Evidence := .floor [(3, (18765 / 105248)), (4, (113081557 / 478400000)), (6, (20057 / 105248)), (16, (19825857 / 10524800000)), (17, (6484627 / 1315600000))]

def x7Reduce22D4K1G4C9 : X7Evidence := .floor [(3, (18765 / 105248)), (4, (113081557 / 478400000)), (6, (20057 / 105248)), (16, (19825857 / 10524800000)), (17, (6484627 / 1315600000))]

def x7Reduce22D4K1G4 : ℕ → X7Evidence
  | 0 => x7Reduce22D4K1G4C0
  | 1 => x7Reduce22D4K1G4C0
  | 2 => x7Reduce22D4K1G4C0
  | 3 => x7Reduce22D4K1G4C1
  | 4 => x7Reduce22D4K1G4C2
  | 5 => x7Reduce22D4K1G4C3
  | 6 => x7Reduce22D4K1G4C4
  | 7 => x7Reduce22D4K1G4C5
  | 8 => x7Reduce22D4K1G4C6
  | 9 => x7Reduce22D4K1G4C7
  | 10 => x7Reduce22D4K1G4C8
  | 11 => x7Reduce22D4K1G4C9
  | _ => .floor []

def x7Reduce22D5K1G5C0 : X7Evidence := .floor [(0, (202216 / 191125)), (1, (210161 / 191125)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce22D5K1G5C1 : X7Evidence := .floor [(0, (202216 / 191125)), (1, (210161 / 191125)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce22D5K1G5C2 : X7Evidence := .floor [(0, (202216 / 191125)), (1, (210161 / 191125)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce22D5K1G5C3 : X7Evidence := .floor [(0, (202216 / 191125)), (1, (210161 / 191125)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce22D5K1G5C4 : X7Evidence := .floor [(0, (202216 / 191125)), (1, (210161 / 191125)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce22D5K1G5C5 : X7Evidence := .floor [(0, (202216 / 191125)), (1, (210161 / 191125)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce22D5K1G5C6 : X7Evidence := .floor [(0, (202216 / 191125)), (1, (210161 / 191125)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce22D5K1G5C7 : X7Evidence := .floor [(0, (202216 / 191125)), (1, (210161 / 191125)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce22D5K1G5C8 : X7Evidence := .floor [(0, (202216 / 191125)), (1, (210161 / 191125)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce22D5K1G5C9 : X7Evidence := .floor [(0, (202216 / 191125)), (1, (210161 / 191125)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce22D5K1G5 : ℕ → X7Evidence
  | 0 => x7Reduce22D5K1G5C0
  | 1 => x7Reduce22D5K1G5C0
  | 2 => x7Reduce22D5K1G5C0
  | 3 => x7Reduce22D5K1G5C1
  | 4 => x7Reduce22D5K1G5C2
  | 5 => x7Reduce22D5K1G5C3
  | 6 => x7Reduce22D5K1G5C4
  | 7 => x7Reduce22D5K1G5C5
  | 8 => x7Reduce22D5K1G5C6
  | 9 => x7Reduce22D5K1G5C7
  | 10 => x7Reduce22D5K1G5C8
  | 11 => x7Reduce22D5K1G5C9
  | _ => .floor []

def x7Reduce22D5K1G1C0 : X7Evidence := .floor [(0, (202216 / 191125)), (1, (210161 / 191125)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce22D5K1G1C1 : X7Evidence := .floor [(0, (202216 / 191125)), (1, (210161 / 191125)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce22D5K1G1C2 : X7Evidence := .floor [(0, (202216 / 191125)), (1, (210161 / 191125)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce22D5K1G1 : ℕ → X7Evidence
  | 0 => x7Reduce22D5K1G1C0
  | 1 => x7Reduce22D5K1G1C0
  | 2 => x7Reduce22D5K1G1C0
  | 3 => x7Reduce22D5K1G1C0
  | 4 => x7Reduce22D5K1G1C0
  | 5 => x7Reduce22D5K1G1C0
  | 6 => x7Reduce22D5K1G1C1
  | 7 => x7Reduce22D5K1G1C1
  | 8 => x7Reduce22D5K1G1C1
  | 9 => x7Reduce22D5K1G1C1
  | 10 => x7Reduce22D5K1G1C1
  | 11 => x7Reduce22D5K1G1C2
  | _ => .floor []

def x7Reduce22Cases : X7Type → ℕ → X7Evidence
  | ⟨1, 2, 0⟩ => x7Reduce22D1K2G1
  | ⟨1, 5, 0⟩ => x7Reduce22D1K5G1
  | ⟨2, 1, 0⟩ => x7Reduce22D2K1G2
  | ⟨2, 1, 1⟩ => x7Reduce22D2K1G1
  | ⟨2, 2, 0⟩ => x7Reduce22D2K2G2
  | ⟨2, 2, 1⟩ => x7Reduce22D2K2G1
  | ⟨3, 1, 0⟩ => x7Reduce22D3K1G3
  | ⟨3, 1, 1⟩ => x7Reduce22D3K1G1
  | ⟨3, 1, 2⟩ => x7Reduce22D3K1G1
  | ⟨4, 1, 0⟩ => x7Reduce22D4K1G4
  | ⟨5, 1, 0⟩ => x7Reduce22D5K1G5
  | ⟨5, 1, 1⟩ => x7Reduce22D5K1G1
  | ⟨5, 1, 2⟩ => x7Reduce22D5K1G1
  | ⟨5, 1, 3⟩ => x7Reduce22D5K1G1
  | ⟨5, 1, 4⟩ => x7Reduce22D5K1G1
  | _ => fun _ => .floor []

theorem x7Reduce22Cases_ok : ∀ ty ∈ x7NonSurvivors, ∀ q ≤ 11,
    (x7Reduce22Cases ty q).ok x7Reduce22Cell ty q = true := by
  intro ty hty q hq
  simp only [x7NonSurvivors, List.mem_cons, List.not_mem_nil, or_false] at hty
  rcases hty with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> interval_cases q <;> decide +kernel

def x7Reduce22Strip : X7Strip x7NonSurvivors := ⟨x7Reduce22Cell, x7Reduce22Cases, x7Reduce22Cases_ok⟩

end Erdos361.Certificates.Row24Signed
