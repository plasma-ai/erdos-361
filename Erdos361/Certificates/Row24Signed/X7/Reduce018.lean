module

public import Erdos361.Certificates.Row24Signed.X7Checker
import Mathlib.Tactic.IntervalCases

/-! # Donor cuts for the lower packing reduction -/

@[expose] public section

namespace Erdos361.Certificates.Row24Signed

def x7Reduce18Cell : Cell := ⟨(46271 / 105000), (61741 / 140000), (18 / 77), (-24 / 77), (-76185537 / 139000000), (1029 / 695), 0⟩

def x7Reduce18D1K2G1C0 : X7Evidence := .floor [(1, (30000 / 78259)), (2, 1), (4, (230849 / 547813)), (6, (288259 / 547813)), (10, (28705 / 1095626))]

def x7Reduce18D1K2G1C1 : X7Evidence := .floor [(0, (2020231 / 10703)), (1, (6075844 / 32109)), (2, (5 / 6)), (6, (2 / 3)), (11, (1 / 6))]

def x7Reduce18D1K2G1C2 : X7Evidence := .floor [(0, (1501123 / 10703)), (1, (4516852 / 32109)), (2, (2 / 3)), (6, (2 / 3)), (12, (1 / 6))]

def x7Reduce18D1K2G1C3 : X7Evidence := .floor [(0, (982015 / 10703)), (1, (2957860 / 32109)), (2, (1 / 2)), (6, (2 / 3)), (13, (1 / 6))]

def x7Reduce18D1K2G1C4 : X7Evidence := .floor [(0, (462907 / 10703)), (1, (1398868 / 32109)), (2, (1 / 3)), (6, (2 / 3)), (14, (1 / 6))]

def x7Reduce18D1K2G1C5 : X7Evidence := .floor [(1, (28000 / 70101)), (2, (30317 / 350505)), (5, (56201 / 350505)), (6, (289871 / 350505)), (15, (86518 / 350505))]

def x7Reduce18D1K2G1C6 : X7Evidence := .floor [(0, (30866493 / 472941106)), (3, (356100 / 1701227)), (4, (1164533 / 3402454)), (6, (270043 / 3402454)), (15, (89449 / 1701227))]

def x7Reduce18D1K2G1C7 : X7Evidence := .floor [(0, (30866493 / 472941106)), (3, (356100 / 1701227)), (4, (1164533 / 3402454)), (6, (270043 / 3402454)), (15, (89449 / 1701227))]

def x7Reduce18D1K2G1 : ℕ → X7Evidence
  | 0 => x7Reduce18D1K2G1C0
  | 1 => x7Reduce18D1K2G1C0
  | 2 => x7Reduce18D1K2G1C0
  | 3 => x7Reduce18D1K2G1C0
  | 4 => x7Reduce18D1K2G1C0
  | 5 => x7Reduce18D1K2G1C1
  | 6 => x7Reduce18D1K2G1C2
  | 7 => x7Reduce18D1K2G1C3
  | 8 => x7Reduce18D1K2G1C4
  | 9 => x7Reduce18D1K2G1C5
  | 10 => x7Reduce18D1K2G1C6
  | 11 => x7Reduce18D1K2G1C7
  | _ => .floor []

def x7Reduce18D1K5G1C0 : X7Evidence := .floor [(0, (436443 / 382250)), (1, (452333 / 382250)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce18D1K5G1C1 : X7Evidence := .floor [(0, (436443 / 382250)), (1, (452333 / 382250)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce18D1K5G1 : ℕ → X7Evidence
  | 0 => x7Reduce18D1K5G1C0
  | 1 => x7Reduce18D1K5G1C0
  | 2 => x7Reduce18D1K5G1C0
  | 3 => x7Reduce18D1K5G1C0
  | 4 => x7Reduce18D1K5G1C0
  | 5 => x7Reduce18D1K5G1C0
  | 6 => x7Reduce18D1K5G1C0
  | 7 => x7Reduce18D1K5G1C0
  | 8 => x7Reduce18D1K5G1C0
  | 9 => x7Reduce18D1K5G1C0
  | 10 => x7Reduce18D1K5G1C0
  | 11 => x7Reduce18D1K5G1C1
  | _ => .floor []

def x7Reduce18D2K1G2C0 : X7Evidence := .floor [(0, (12108087 / 21406)), (1, (6056198 / 10703)), (2, (1 / 2)), (6, (1 / 2)), (10, (1 / 4))]

def x7Reduce18D2K1G2C1 : X7Evidence := .floor [(0, (10550763 / 21406)), (1, (5276702 / 10703)), (2, (1 / 4)), (6, (1 / 2)), (11, (1 / 4))]

def x7Reduce18D2K1G2C2 : X7Evidence := .floor [(0, (9243 / 22)), (1, (4622 / 11)), (6, (1 / 2)), (12, (1 / 4))]

def x7Reduce18D2K1G2C3 : X7Evidence := .floor [(0, (822777 / 3058)), (1, (411458 / 1529)), (4, (1 / 10)), (6, (1 / 2)), (13, (1 / 5))]

def x7Reduce18D2K1G2C4 : X7Evidence := .floor [(0, (514777 / 3058)), (1, (257458 / 1529)), (4, (1 / 6)), (6, (1 / 2)), (14, (1 / 6))]

def x7Reduce18D2K1G2C5 : X7Evidence := .floor [(0, (294777 / 3058)), (1, (147458 / 1529)), (4, (3 / 14)), (6, (1 / 2)), (15, (1 / 7))]

def x7Reduce18D2K1G2C6 : X7Evidence := .floor [(0, (129777 / 3058)), (1, (64958 / 1529)), (4, (1 / 4)), (6, (1 / 2)), (16, (1 / 8))]

def x7Reduce18D2K1G2C7 : X7Evidence := .floor [(1, (134138335 / 86200433)), (3, (5895250 / 4341029)), (4, (6401335 / 34728232)), (16, (1 / 16)), (17, (827719 / 8682058))]

def x7Reduce18D2K1G2C8 : X7Evidence := .floor [(1, (4369 / 15290)), (3, (1 / 2)), (4, (29702719 / 77000000)), (16, (2175529 / 154000000)), (17, (827719 / 19250000))]

def x7Reduce18D2K1G2C9 : X7Evidence := .floor [(1, (4369 / 15290)), (3, (1 / 2)), (4, (29702719 / 77000000)), (16, (2175529 / 154000000)), (17, (827719 / 19250000))]

def x7Reduce18D2K1G2 : ℕ → X7Evidence
  | 0 => x7Reduce18D2K1G2C0
  | 1 => x7Reduce18D2K1G2C0
  | 2 => x7Reduce18D2K1G2C0
  | 3 => x7Reduce18D2K1G2C1
  | 4 => x7Reduce18D2K1G2C2
  | 5 => x7Reduce18D2K1G2C3
  | 6 => x7Reduce18D2K1G2C4
  | 7 => x7Reduce18D2K1G2C5
  | 8 => x7Reduce18D2K1G2C6
  | 9 => x7Reduce18D2K1G2C7
  | 10 => x7Reduce18D2K1G2C8
  | 11 => x7Reduce18D2K1G2C9
  | _ => .floor []

def x7Reduce18D2K1G1C0 : X7Evidence := .floor [(0, (12108087 / 21406)), (1, (6056198 / 10703)), (2, (1 / 2)), (6, (1 / 2)), (10, (1 / 4))]

def x7Reduce18D2K1G1C1 : X7Evidence := .floor [(0, (9243 / 22)), (1, (4622 / 11)), (6, (1 / 2)), (11, (1 / 4))]

def x7Reduce18D2K1G1C2 : X7Evidence := .floor [(0, (514777 / 3058)), (1, (257458 / 1529)), (4, (1 / 6)), (6, (1 / 2)), (12, (1 / 6))]

def x7Reduce18D2K1G1C3 : X7Evidence := .floor [(0, (129777 / 3058)), (1, (64958 / 1529)), (4, (1 / 4)), (6, (1 / 2)), (13, (1 / 8))]

def x7Reduce18D2K1G1C4 : X7Evidence := .shell [(0, (632091 / 27800)), (1, (676321 / 27800)), (3, (7 / 4))] [[(1, (14099 / 30580)), (3, (1 / 4))], [(0, (216065451 / 323740174)), (3, (2492700 / 1164533)), (4, (17140727 / 4658132)), (5, (3166331 / 4658132)), (7, (20124329 / 2329066))], [(1, (24107 / 6116)), (3, (5 / 4)), (5, 1), (6, 1)], [(1, (70000 / 142719)), (2, (30317 / 285438)), (4, (756854 / 142719)), (5, (614135 / 142719)), (7, (198920 / 142719))]]

def x7Reduce18D2K1G1C5 : X7Evidence := .floor [(1, (4369 / 15290)), (3, (1 / 2)), (4, (29702719 / 77000000)), (13, (1097281 / 30800000)), (14, (827719 / 38500000))]

def x7Reduce18D2K1G1 : ℕ → X7Evidence
  | 0 => x7Reduce18D2K1G1C0
  | 1 => x7Reduce18D2K1G1C0
  | 2 => x7Reduce18D2K1G1C0
  | 3 => x7Reduce18D2K1G1C1
  | 4 => x7Reduce18D2K1G1C1
  | 5 => x7Reduce18D2K1G1C2
  | 6 => x7Reduce18D2K1G1C2
  | 7 => x7Reduce18D2K1G1C3
  | 8 => x7Reduce18D2K1G1C3
  | 9 => x7Reduce18D2K1G1C4
  | 10 => x7Reduce18D2K1G1C4
  | 11 => x7Reduce18D2K1G1C5
  | _ => .floor []

def x7Reduce18D2K2G2C0 : X7Evidence := .floor [(0, (131250 / 646019)), (4, (158834 / 646019)), (6, (162395 / 646019)), (10, (3561 / 2584076))]

def x7Reduce18D2K2G2C1 : X7Evidence := .floor [(0, (11706866493 / 58434117148)), (3, (178050 / 105097333)), (4, (102960733 / 420389332)), (6, (105809533 / 420389332)), (11, (178050 / 105097333))]

def x7Reduce18D2K2G2C2 : X7Evidence := .floor [(0, (4409366493 / 22515460748)), (3, (178050 / 40495433)), (4, (39427133 / 161981732)), (6, (40851533 / 161981732)), (12, (89025 / 40495433))]

def x7Reduce18D2K2G2C3 : X7Evidence := .floor [(0, (5930599479 / 31627725844)), (3, (534150 / 56884399)), (4, (54747799 / 227537596)), (6, (57596599 / 227537596)), (13, (178050 / 56884399))]

def x7Reduce18D2K2G2C4 : X7Evidence := .floor [(0, (760616493 / 4556132548)), (3, (178050 / 8194483)), (4, (7660333 / 32777932)), (6, (8372533 / 32777932)), (14, (89025 / 16388966))]

def x7Reduce18D2K2G2C5 : X7Evidence := .floor [(0, (30866493 / 964266908)), (3, (178050 / 1734293)), (4, (1306973 / 6937172)), (6, (1876733 / 6937172)), (15, (35610 / 1734293))]

def x7Reduce18D2K2G2C6 : X7Evidence := .floor [(0, (709929339 / 16079997604)), (3, (4095150 / 28920859)), (4, (26784259 / 115683436)), (6, (23223259 / 115683436)), (15, (178050 / 28920859))]

def x7Reduce18D2K2G2C7 : X7Evidence := .floor [(0, (709929339 / 16079997604)), (3, (4095150 / 28920859)), (4, (26784259 / 115683436)), (6, (23223259 / 115683436)), (15, (178050 / 28920859))]

def x7Reduce18D2K2G2 : ℕ → X7Evidence
  | 0 => x7Reduce18D2K2G2C0
  | 1 => x7Reduce18D2K2G2C0
  | 2 => x7Reduce18D2K2G2C0
  | 3 => x7Reduce18D2K2G2C0
  | 4 => x7Reduce18D2K2G2C0
  | 5 => x7Reduce18D2K2G2C1
  | 6 => x7Reduce18D2K2G2C2
  | 7 => x7Reduce18D2K2G2C3
  | 8 => x7Reduce18D2K2G2C4
  | 9 => x7Reduce18D2K2G2C5
  | 10 => x7Reduce18D2K2G2C6
  | 11 => x7Reduce18D2K2G2C7
  | _ => .floor []

def x7Reduce18D2K2G1C0 : X7Evidence := .floor [(0, (131250 / 646019)), (4, (158834 / 646019)), (6, (162395 / 646019)), (10, (3561 / 2584076))]

def x7Reduce18D2K2G1C1 : X7Evidence := .floor [(0, (4409366493 / 22515460748)), (3, (178050 / 40495433)), (4, (39427133 / 161981732)), (6, (40851533 / 161981732)), (11, (89025 / 40495433))]

def x7Reduce18D2K2G1C2 : X7Evidence := .floor [(0, (760616493 / 4556132548)), (3, (178050 / 8194483)), (4, (7660333 / 32777932)), (6, (8372533 / 32777932)), (12, (89025 / 16388966))]

def x7Reduce18D2K2G1C3 : X7Evidence := .shell [(0, (632091 / 27800)), (1, (676321 / 27800)), (3, (7 / 4))] [[(1, (14099 / 30580)), (3, (1 / 4))], [(0, (216065451 / 323740174)), (3, (2492700 / 1164533)), (4, (21798859 / 4658132)), (5, (17140727 / 4658132)), (7, (20124329 / 2329066))], [(1, (245000 / 255121)), (2, (212219 / 1020484)), (5, (185978 / 255121)), (6, (834506 / 255121)), (7, (1945584 / 255121))], [(1, (70000 / 142719)), (2, (30317 / 285438)), (4, (328697 / 142719)), (5, (756854 / 142719)), (7, (198920 / 142719))]]

def x7Reduce18D2K2G1C4 : X7Evidence := .floor [(0, (620254803 / 5411516308)), (3, (771550 / 9732943)), (4, (9376843 / 38931772)), (6, (8664643 / 38931772)), (13, (29675 / 9732943))]

def x7Reduce18D2K2G1 : ℕ → X7Evidence
  | 0 => x7Reduce18D2K2G1C0
  | 1 => x7Reduce18D2K2G1C0
  | 2 => x7Reduce18D2K2G1C0
  | 3 => x7Reduce18D2K2G1C0
  | 4 => x7Reduce18D2K2G1C0
  | 5 => x7Reduce18D2K2G1C1
  | 6 => x7Reduce18D2K2G1C1
  | 7 => x7Reduce18D2K2G1C2
  | 8 => x7Reduce18D2K2G1C2
  | 9 => x7Reduce18D2K2G1C3
  | 10 => x7Reduce18D2K2G1C3
  | 11 => x7Reduce18D2K2G1C4
  | _ => .floor []

def x7Reduce18D3K1G3C0 : X7Evidence := .floor [(0, (596964 / 1529)), (1, (1790336 / 4587)), (6, (1 / 3)), (10, (1 / 6))]

def x7Reduce18D3K1G3C1 : X7Evidence := .floor [(0, (1020892 / 4587)), (1, (340112 / 1529)), (4, (1 / 9)), (6, (1 / 3)), (11, (1 / 9))]

def x7Reduce18D3K1G3C2 : X7Evidence := .floor [(0, (211964 / 1529)), (1, (635336 / 4587)), (4, (1 / 6)), (6, (1 / 3)), (12, (1 / 12))]

def x7Reduce18D3K1G3C3 : X7Evidence := .floor [(0, (134964 / 1529)), (1, (404336 / 4587)), (4, (1 / 5)), (6, (1 / 3)), (13, (1 / 15))]

def x7Reduce18D3K1G3C4 : X7Evidence := .floor [(0, (250892 / 4587)), (1, (250336 / 4587)), (4, (2 / 9)), (6, (1 / 3)), (14, (1 / 18))]

def x7Reduce18D3K1G3C5 : X7Evidence := .floor [(0, (46964 / 1529)), (1, (140336 / 4587)), (4, (5 / 21)), (6, (1 / 3)), (15, (1 / 21))]

def x7Reduce18D3K1G3C6 : X7Evidence := .floor [(0, (19464 / 1529)), (1, (57836 / 4587)), (4, (1 / 4)), (6, (1 / 3)), (16, (1 / 24))]

def x7Reduce18D3K1G3C7 : X7Evidence := .floor [(1, (86975835 / 86200433)), (3, (12873250 / 13023087)), (4, (9297583 / 52092348)), (16, (1 / 24)), (17, (465688 / 13023087))]

def x7Reduce18D3K1G3C8 : X7Evidence := .floor [(1, (4071 / 7645)), (3, (2 / 3)), (4, (1833793 / 7218750)), (16, (339613 / 14437500)), (17, (58211 / 3609375))]

def x7Reduce18D3K1G3C9 : X7Evidence := .floor [(1, (4071 / 7645)), (3, (2 / 3)), (4, (1833793 / 7218750)), (16, (339613 / 14437500)), (17, (58211 / 3609375))]

def x7Reduce18D3K1G3 : ℕ → X7Evidence
  | 0 => x7Reduce18D3K1G3C0
  | 1 => x7Reduce18D3K1G3C0
  | 2 => x7Reduce18D3K1G3C0
  | 3 => x7Reduce18D3K1G3C1
  | 4 => x7Reduce18D3K1G3C2
  | 5 => x7Reduce18D3K1G3C3
  | 6 => x7Reduce18D3K1G3C4
  | 7 => x7Reduce18D3K1G3C5
  | 8 => x7Reduce18D3K1G3C6
  | 9 => x7Reduce18D3K1G3C7
  | 10 => x7Reduce18D3K1G3C8
  | 11 => x7Reduce18D3K1G3C9
  | _ => .floor []

def x7Reduce18D3K1G1C0 : X7Evidence := .floor [(0, (1020892 / 4587)), (1, (340112 / 1529)), (4, (1 / 9)), (6, (1 / 3)), (10, (1 / 9))]

def x7Reduce18D3K1G1C1 : X7Evidence := .floor [(0, (250892 / 4587)), (1, (250336 / 4587)), (4, (2 / 9)), (6, (1 / 3)), (11, (1 / 18))]

def x7Reduce18D3K1G1C2 : X7Evidence := .floor [(0, (5879332 / 278829969)), (3, (949600 / 14041797)), (4, (10288331 / 42125391)), (6, (1 / 3)), (12, (1876733 / 42125391))]

def x7Reduce18D3K1G1C3 : X7Evidence := .floor [(0, (236643113 / 4766475549)), (3, (5460200 / 34291191)), (4, (30537725 / 102873573)), (6, (5800198 / 34291191)), (12, (1876733 / 102873573))]

def x7Reduce18D3K1G1 : ℕ → X7Evidence
  | 0 => x7Reduce18D3K1G1C0
  | 1 => x7Reduce18D3K1G1C0
  | 2 => x7Reduce18D3K1G1C0
  | 3 => x7Reduce18D3K1G1C0
  | 4 => x7Reduce18D3K1G1C1
  | 5 => x7Reduce18D3K1G1C1
  | 6 => x7Reduce18D3K1G1C1
  | 7 => x7Reduce18D3K1G1C2
  | 8 => x7Reduce18D3K1G1C2
  | 9 => x7Reduce18D3K1G1C2
  | 10 => x7Reduce18D3K1G1C3
  | 11 => x7Reduce18D3K1G1C3
  | _ => .floor []

def x7Reduce18D4K1G4C0 : X7Evidence := .floor [(0, (162656611 / 806584196)), (3, (59350 / 30464511)), (4, (30227111 / 121858044)), (6, (1 / 4)), (10, (29675 / 30464511))]

def x7Reduce18D4K1G4C1 : X7Evidence := .floor [(0, (838409499 / 4201257764)), (3, (178050 / 52893533)), (4, (52418733 / 211574132)), (6, (1 / 4)), (11, (59350 / 52893533))]

def x7Reduce18D4K1G4C2 : X7Evidence := .floor [(0, (175219833 / 890752588)), (3, (59350 / 11214511)), (4, (11095811 / 44858044)), (6, (1 / 4)), (12, (29675 / 22429022))]

def x7Reduce18D4K1G4C3 : X7Evidence := .floor [(0, (37556611 / 194984196)), (3, (59350 / 7364511)), (4, (7269551 / 29458044)), (6, (1 / 4)), (13, (11870 / 7364511))]

def x7Reduce18D4K1G4C4 : X7Evidence := .floor [(0, (19355409 / 103932524)), (3, (178050 / 14393533)), (4, (14156133 / 57574132)), (6, (1 / 4)), (14, (29675 / 14393533))]

def x7Reduce18D4K1G4C5 : X7Evidence := .floor [(0, (288288831 / 1648268116)), (3, (59350 / 2964511)), (4, (20276777 / 83006308)), (6, (1 / 4)), (15, (59350 / 20751577))]

def x7Reduce18D4K1G4C6 : X7Evidence := .floor [(0, (897373 / 6012028)), (3, (59350 / 1589511)), (4, (1530161 / 6358044)), (6, (1 / 4)), (16, (29675 / 6358044))]

def x7Reduce18D4K1G4C7 : X7Evidence := .floor [(1, (63394585 / 86200433)), (3, (3489000 / 4341029)), (4, (12193831 / 69456464)), (16, (1 / 32)), (17, (103657 / 17364116))]

def x7Reduce18D4K1G4C8 : X7Evidence := .floor [(1, (20057 / 30580)), (3, (3 / 4)), (4, (28978657 / 154000000)), (16, (8692087 / 308000000)), (17, (103657 / 38500000))]

def x7Reduce18D4K1G4C9 : X7Evidence := .floor [(1, (20057 / 30580)), (3, (3 / 4)), (4, (28978657 / 154000000)), (16, (8692087 / 308000000)), (17, (103657 / 38500000))]

def x7Reduce18D4K1G4 : ℕ → X7Evidence
  | 0 => x7Reduce18D4K1G4C0
  | 1 => x7Reduce18D4K1G4C0
  | 2 => x7Reduce18D4K1G4C0
  | 3 => x7Reduce18D4K1G4C1
  | 4 => x7Reduce18D4K1G4C2
  | 5 => x7Reduce18D4K1G4C3
  | 6 => x7Reduce18D4K1G4C4
  | 7 => x7Reduce18D4K1G4C5
  | 8 => x7Reduce18D4K1G4C6
  | 9 => x7Reduce18D4K1G4C7
  | 10 => x7Reduce18D4K1G4C8
  | 11 => x7Reduce18D4K1G4C9
  | _ => .floor []

def x7Reduce18D5K1G5C0 : X7Evidence := .floor [(0, (436443 / 382250)), (1, (452333 / 382250)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce18D5K1G5C1 : X7Evidence := .floor [(0, (436443 / 382250)), (1, (452333 / 382250)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce18D5K1G5C2 : X7Evidence := .floor [(0, (436443 / 382250)), (1, (452333 / 382250)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce18D5K1G5C3 : X7Evidence := .floor [(0, (436443 / 382250)), (1, (452333 / 382250)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce18D5K1G5C4 : X7Evidence := .floor [(0, (436443 / 382250)), (1, (452333 / 382250)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce18D5K1G5C5 : X7Evidence := .floor [(0, (436443 / 382250)), (1, (452333 / 382250)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce18D5K1G5C6 : X7Evidence := .floor [(0, (436443 / 382250)), (1, (452333 / 382250)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce18D5K1G5C7 : X7Evidence := .floor [(0, (436443 / 382250)), (1, (452333 / 382250)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce18D5K1G5C8 : X7Evidence := .floor [(0, (436443 / 382250)), (1, (452333 / 382250)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce18D5K1G5C9 : X7Evidence := .floor [(0, (436443 / 382250)), (1, (452333 / 382250)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce18D5K1G5 : ℕ → X7Evidence
  | 0 => x7Reduce18D5K1G5C0
  | 1 => x7Reduce18D5K1G5C0
  | 2 => x7Reduce18D5K1G5C0
  | 3 => x7Reduce18D5K1G5C1
  | 4 => x7Reduce18D5K1G5C2
  | 5 => x7Reduce18D5K1G5C3
  | 6 => x7Reduce18D5K1G5C4
  | 7 => x7Reduce18D5K1G5C5
  | 8 => x7Reduce18D5K1G5C6
  | 9 => x7Reduce18D5K1G5C7
  | 10 => x7Reduce18D5K1G5C8
  | 11 => x7Reduce18D5K1G5C9
  | _ => .floor []

def x7Reduce18D5K1G1C0 : X7Evidence := .floor [(0, (436443 / 382250)), (1, (452333 / 382250)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce18D5K1G1C1 : X7Evidence := .floor [(0, (436443 / 382250)), (1, (452333 / 382250)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce18D5K1G1C2 : X7Evidence := .floor [(0, (436443 / 382250)), (1, (452333 / 382250)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce18D5K1G1 : ℕ → X7Evidence
  | 0 => x7Reduce18D5K1G1C0
  | 1 => x7Reduce18D5K1G1C0
  | 2 => x7Reduce18D5K1G1C0
  | 3 => x7Reduce18D5K1G1C0
  | 4 => x7Reduce18D5K1G1C0
  | 5 => x7Reduce18D5K1G1C0
  | 6 => x7Reduce18D5K1G1C1
  | 7 => x7Reduce18D5K1G1C1
  | 8 => x7Reduce18D5K1G1C1
  | 9 => x7Reduce18D5K1G1C1
  | 10 => x7Reduce18D5K1G1C1
  | 11 => x7Reduce18D5K1G1C2
  | _ => .floor []

def x7Reduce18Cases : X7Type → ℕ → X7Evidence
  | ⟨1, 2, 0⟩ => x7Reduce18D1K2G1
  | ⟨1, 5, 0⟩ => x7Reduce18D1K5G1
  | ⟨2, 1, 0⟩ => x7Reduce18D2K1G2
  | ⟨2, 1, 1⟩ => x7Reduce18D2K1G1
  | ⟨2, 2, 0⟩ => x7Reduce18D2K2G2
  | ⟨2, 2, 1⟩ => x7Reduce18D2K2G1
  | ⟨3, 1, 0⟩ => x7Reduce18D3K1G3
  | ⟨3, 1, 1⟩ => x7Reduce18D3K1G1
  | ⟨3, 1, 2⟩ => x7Reduce18D3K1G1
  | ⟨4, 1, 0⟩ => x7Reduce18D4K1G4
  | ⟨5, 1, 0⟩ => x7Reduce18D5K1G5
  | ⟨5, 1, 1⟩ => x7Reduce18D5K1G1
  | ⟨5, 1, 2⟩ => x7Reduce18D5K1G1
  | ⟨5, 1, 3⟩ => x7Reduce18D5K1G1
  | ⟨5, 1, 4⟩ => x7Reduce18D5K1G1
  | _ => fun _ => .floor []

theorem x7Reduce18Cases_ok : ∀ ty ∈ x7NonSurvivors, ∀ q ≤ 11,
    (x7Reduce18Cases ty q).ok x7Reduce18Cell ty q = true := by
  intro ty hty q hq
  simp only [x7NonSurvivors, List.mem_cons, List.not_mem_nil, or_false] at hty
  rcases hty with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> interval_cases q <;> decide +kernel

def x7Reduce18Strip : X7Strip x7NonSurvivors := ⟨x7Reduce18Cell, x7Reduce18Cases, x7Reduce18Cases_ok⟩

end Erdos361.Certificates.Row24Signed
