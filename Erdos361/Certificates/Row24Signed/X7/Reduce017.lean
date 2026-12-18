module

public import Erdos361.Certificates.Row24Signed.X7Checker
import Mathlib.Tactic.IntervalCases

/-! # Donor cuts for the lower packing reduction -/

@[expose] public section

namespace Erdos361.Certificates.Row24Signed

def x7Reduce17Cell : Cell := ⟨(36989 / 84000), (46271 / 105000), (18 / 77), (-24 / 77), (-60268313 / 139000000), (4242 / 3475), 0⟩

def x7Reduce17D1K2G1C0 : X7Evidence := .floor [(1, (22500 / 58729)), (2, 1), (4, (173519 / 411103)), (6, (216229 / 411103)), (10, (21355 / 822206))]

def x7Reduce17D1K2G1C1 : X7Evidence := .floor [(0, (6075844 / 32109)), (1, (6090995 / 32109)), (2, (5 / 6)), (6, (2 / 3)), (11, (1 / 6))]

def x7Reduce17D1K2G1C2 : X7Evidence := .floor [(0, (4516852 / 32109)), (1, (4530335 / 32109)), (2, (2 / 3)), (6, (2 / 3)), (12, (1 / 6))]

def x7Reduce17D1K2G1C3 : X7Evidence := .floor [(0, (2957860 / 32109)), (1, (2969675 / 32109)), (2, (1 / 2)), (6, (2 / 3)), (13, (1 / 6))]

def x7Reduce17D1K2G1C4 : X7Evidence := .floor [(0, (1398868 / 32109)), (1, (1409015 / 32109)), (2, (1 / 3)), (6, (2 / 3)), (14, (1 / 6))]

def x7Reduce17D1K2G1C5 : X7Evidence := .floor [(1, (35000 / 146861)), (5, (40031 / 440583)), (6, (101755 / 146861)), (14, (1187 / 146861)), (15, (89885 / 440583))]

def x7Reduce17D1K2G1C6 : X7Evidence := .floor [(3, (1181500000 / 3407488557)), (4, (365405786 / 1135829519)), (6, (35526145 / 1135829519)), (14, (45811889 / 6814977114)), (15, (9452791 / 179341503))]

def x7Reduce17D1K2G1C7 : X7Evidence := .floor [(3, (1181500000 / 3407488557)), (4, (365405786 / 1135829519)), (6, (35526145 / 1135829519)), (14, (45811889 / 6814977114)), (15, (9452791 / 179341503))]

def x7Reduce17D1K2G1 : ℕ → X7Evidence
  | 0 => x7Reduce17D1K2G1C0
  | 1 => x7Reduce17D1K2G1C0
  | 2 => x7Reduce17D1K2G1C0
  | 3 => x7Reduce17D1K2G1C0
  | 4 => x7Reduce17D1K2G1C0
  | 5 => x7Reduce17D1K2G1C1
  | 6 => x7Reduce17D1K2G1C2
  | 7 => x7Reduce17D1K2G1C3
  | 8 => x7Reduce17D1K2G1C4
  | 9 => x7Reduce17D1K2G1C5
  | 10 => x7Reduce17D1K2G1C6
  | 11 => x7Reduce17D1K2G1C7
  | _ => .floor []

def x7Reduce17D1K5G1C0 : X7Evidence := .floor [(0, (452333 / 382250)), (1, (448357 / 382250)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce17D1K5G1C1 : X7Evidence := .floor [(0, (452333 / 382250)), (1, (448357 / 382250)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce17D1K5G1 : ℕ → X7Evidence
  | 0 => x7Reduce17D1K5G1C0
  | 1 => x7Reduce17D1K5G1C0
  | 2 => x7Reduce17D1K5G1C0
  | 3 => x7Reduce17D1K5G1C0
  | 4 => x7Reduce17D1K5G1C0
  | 5 => x7Reduce17D1K5G1C0
  | 6 => x7Reduce17D1K5G1C0
  | 7 => x7Reduce17D1K5G1C0
  | 8 => x7Reduce17D1K5G1C0
  | 9 => x7Reduce17D1K5G1C0
  | 10 => x7Reduce17D1K5G1C0
  | 11 => x7Reduce17D1K5G1C1
  | _ => .floor []

def x7Reduce17D2K1G2C0 : X7Evidence := .floor [(0, (6056198 / 10703)), (1, (12116705 / 21406)), (2, (1 / 2)), (6, (1 / 2)), (10, (1 / 4))]

def x7Reduce17D2K1G2C1 : X7Evidence := .floor [(0, (5276702 / 10703)), (1, (10556045 / 21406)), (2, (1 / 4)), (6, (1 / 2)), (11, (1 / 4))]

def x7Reduce17D2K1G2C2 : X7Evidence := .floor [(0, (4622 / 11)), (1, (9245 / 22)), (6, (1 / 2)), (12, (1 / 4))]

def x7Reduce17D2K1G2C3 : X7Evidence := .floor [(0, (411458 / 1529)), (1, (823055 / 3058)), (4, (1 / 10)), (6, (1 / 2)), (13, (1 / 5))]

def x7Reduce17D2K1G2C4 : X7Evidence := .floor [(0, (257458 / 1529)), (1, (515055 / 3058)), (4, (1 / 6)), (6, (1 / 2)), (14, (1 / 6))]

def x7Reduce17D2K1G2C5 : X7Evidence := .floor [(0, (147458 / 1529)), (1, (295055 / 3058)), (4, (3 / 14)), (6, (1 / 2)), (15, (1 / 7))]

def x7Reduce17D2K1G2C6 : X7Evidence := .floor [(0, (64958 / 1529)), (1, (130055 / 3058)), (4, (1 / 4)), (6, (1 / 2)), (16, (1 / 8))]

def x7Reduce17D2K1G2C7 : X7Evidence := .floor [(1, (103180915 / 92943323)), (3, (5999500 / 4680599)), (4, (22609655 / 112334376)), (16, (1 / 16)), (17, (2439467 / 28083594))]

def x7Reduce17D2K1G2C8 : X7Evidence := .floor [(1, (5956 / 38225)), (3, (1 / 2)), (4, (89064467 / 231000000)), (16, (2306599 / 154000000)), (17, (2439467 / 57750000))]

def x7Reduce17D2K1G2C9 : X7Evidence := .floor [(1, (5956 / 38225)), (3, (1 / 2)), (4, (89064467 / 231000000)), (16, (2306599 / 154000000)), (17, (2439467 / 57750000))]

def x7Reduce17D2K1G2 : ℕ → X7Evidence
  | 0 => x7Reduce17D2K1G2C0
  | 1 => x7Reduce17D2K1G2C0
  | 2 => x7Reduce17D2K1G2C0
  | 3 => x7Reduce17D2K1G2C1
  | 4 => x7Reduce17D2K1G2C2
  | 5 => x7Reduce17D2K1G2C3
  | 6 => x7Reduce17D2K1G2C4
  | 7 => x7Reduce17D2K1G2C5
  | 8 => x7Reduce17D2K1G2C6
  | 9 => x7Reduce17D2K1G2C7
  | 10 => x7Reduce17D2K1G2C8
  | 11 => x7Reduce17D2K1G2C9
  | _ => .floor []

def x7Reduce17D2K1G1C0 : X7Evidence := .floor [(0, (6056198 / 10703)), (1, (12116705 / 21406)), (2, (1 / 2)), (6, (1 / 2)), (10, (1 / 4))]

def x7Reduce17D2K1G1C1 : X7Evidence := .floor [(0, (4622 / 11)), (1, (9245 / 22)), (6, (1 / 2)), (11, (1 / 4))]

def x7Reduce17D2K1G1C2 : X7Evidence := .floor [(0, (257458 / 1529)), (1, (515055 / 3058)), (4, (1 / 6)), (6, (1 / 2)), (12, (1 / 6))]

def x7Reduce17D2K1G1C3 : X7Evidence := .floor [(0, (64958 / 1529)), (1, (130055 / 3058)), (4, (1 / 4)), (6, (1 / 2)), (13, (1 / 8))]

def x7Reduce17D2K1G1C4 : X7Evidence := .shell [(0, (676321 / 27800)), (1, (707909 / 27800)), (3, (7 / 4))] [[(1, (30281 / 76450)), (3, (1 / 4))], [(0, (396138099 / 340023746)), (3, (2711625 / 1223107)), (4, (17815783 / 4892428)), (5, (3138499 / 4892428)), (7, (21323641 / 2446214))], [(1, (55301 / 15290)), (3, (5 / 4)), (5, 1), (6, 1)], [(1, (52500 / 104989)), (2, (24927 / 209978)), (4, (557424 / 104989)), (5, (452435 / 104989)), (7, (145020 / 104989))]]

def x7Reduce17D2K1G1C5 : X7Evidence := .floor [(1, (5956 / 38225)), (3, (1 / 2)), (4, (89064467 / 231000000)), (13, (3335533 / 92400000)), (14, (2439467 / 115500000))]

def x7Reduce17D2K1G1 : ℕ → X7Evidence
  | 0 => x7Reduce17D2K1G1C0
  | 1 => x7Reduce17D2K1G1C0
  | 2 => x7Reduce17D2K1G1C0
  | 3 => x7Reduce17D2K1G1C1
  | 4 => x7Reduce17D2K1G1C1
  | 5 => x7Reduce17D2K1G1C2
  | 6 => x7Reduce17D2K1G1C2
  | 7 => x7Reduce17D2K1G1C3
  | 8 => x7Reduce17D2K1G1C3
  | 9 => x7Reduce17D2K1G1C4
  | 10 => x7Reduce17D2K1G1C4
  | 11 => x7Reduce17D2K1G1C5
  | _ => .floor []

def x7Reduce17D2K2G2C0 : X7Evidence := .floor [(0, (105000 / 517121)), (4, (126956 / 517121)), (6, (130055 / 517121)), (10, (3099 / 2068484))]

def x7Reduce17D2K2G2C1 : X7Evidence := .floor [(0, (11732591157 / 58528511492)), (3, (387375 / 210534214)), (4, (102942857 / 421068428)), (6, (106041857 / 421068428)), (11, (387375 / 210534214))]

def x7Reduce17D2K2G2C2 : X7Evidence := .floor [(0, (4435091157 / 22588601992)), (3, (387375 / 81253964)), (4, (39464857 / 162507928)), (6, (41014357 / 162507928)), (12, (387375 / 162507928))]

def x7Reduce17D2K2G2C3 : X7Evidence := .floor [(0, (6007773471 / 31825896476)), (3, (1162125 / 114481642)), (4, (54916571 / 228963284)), (6, (58015571 / 228963284)), (13, (387375 / 114481642))]

def x7Reduce17D2K2G2C4 : X7Evidence := .floor [(0, (786341157 / 4618647242)), (3, (387375 / 16613839)), (4, (7725857 / 33227678)), (6, (8500607 / 33227678)), (14, (387375 / 66455356))]

def x7Reduce17D2K2G2C5 : X7Evidence := .floor [(3, (34750000 / 205134127)), (4, (36496870 / 205134127)), (6, (50822785 / 205134127)), (14, (2694817 / 820536508)), (15, (223957 / 10796533))]

def x7Reduce17D2K2G2C6 : X7Evidence := .floor [(3, (799250000 / 3407488557)), (4, (247186267 / 1135829519)), (6, (191066145 / 1135829519)), (14, (61980791 / 13629954228)), (15, (1119785 / 179341503))]

def x7Reduce17D2K2G2C7 : X7Evidence := .floor [(3, (799250000 / 3407488557)), (4, (247186267 / 1135829519)), (6, (191066145 / 1135829519)), (14, (61980791 / 13629954228)), (15, (1119785 / 179341503))]

def x7Reduce17D2K2G2 : ℕ → X7Evidence
  | 0 => x7Reduce17D2K2G2C0
  | 1 => x7Reduce17D2K2G2C0
  | 2 => x7Reduce17D2K2G2C0
  | 3 => x7Reduce17D2K2G2C0
  | 4 => x7Reduce17D2K2G2C0
  | 5 => x7Reduce17D2K2G2C1
  | 6 => x7Reduce17D2K2G2C2
  | 7 => x7Reduce17D2K2G2C3
  | 8 => x7Reduce17D2K2G2C4
  | 9 => x7Reduce17D2K2G2C5
  | 10 => x7Reduce17D2K2G2C6
  | 11 => x7Reduce17D2K2G2C7
  | _ => .floor []

def x7Reduce17D2K2G1C0 : X7Evidence := .floor [(0, (105000 / 517121)), (4, (126956 / 517121)), (6, (130055 / 517121)), (10, (3099 / 2068484))]

def x7Reduce17D2K2G1C1 : X7Evidence := .floor [(0, (4435091157 / 22588601992)), (3, (387375 / 81253964)), (4, (39464857 / 162507928)), (6, (41014357 / 162507928)), (11, (387375 / 162507928))]

def x7Reduce17D2K2G1C2 : X7Evidence := .floor [(0, (786341157 / 4618647242)), (3, (387375 / 16613839)), (4, (7725857 / 33227678)), (6, (8500607 / 33227678)), (12, (387375 / 66455356))]

def x7Reduce17D2K2G1C3 : X7Evidence := .shell [(0, (676321 / 27800)), (1, (707909 / 27800)), (3, (7 / 4))] [[(1, (30281 / 76450)), (3, (1 / 4))], [(0, (396138099 / 340023746)), (3, (2711625 / 1223107)), (4, (22708211 / 4892428)), (5, (17815783 / 4892428)), (7, (21323641 / 2446214))], [(1, (183750 / 185051)), (2, (174489 / 740204)), (5, (137468 / 185051)), (6, (602736 / 185051)), (7, (1395804 / 185051))], [(1, (52500 / 104989)), (2, (24927 / 209978)), (4, (242457 / 104989)), (5, (557424 / 104989)), (7, (145020 / 104989))]]

def x7Reduce17D2K2G1C4 : X7Evidence := .floor [(3, (799250000 / 3407488557)), (4, (247186267 / 1135829519)), (6, (191066145 / 1135829519)), (12, (34844207 / 4543318076)), (13, (1119785 / 358683006))]

def x7Reduce17D2K2G1 : ℕ → X7Evidence
  | 0 => x7Reduce17D2K2G1C0
  | 1 => x7Reduce17D2K2G1C0
  | 2 => x7Reduce17D2K2G1C0
  | 3 => x7Reduce17D2K2G1C0
  | 4 => x7Reduce17D2K2G1C0
  | 5 => x7Reduce17D2K2G1C1
  | 6 => x7Reduce17D2K2G1C1
  | 7 => x7Reduce17D2K2G1C2
  | 8 => x7Reduce17D2K2G1C2
  | 9 => x7Reduce17D2K2G1C3
  | 10 => x7Reduce17D2K2G1C3
  | 11 => x7Reduce17D2K2G1C4
  | _ => .floor []

def x7Reduce17D3K1G3C0 : X7Evidence := .floor [(0, (1790336 / 4587)), (1, (1789780 / 4587)), (6, (1 / 3)), (10, (1 / 6))]

def x7Reduce17D3K1G3C1 : X7Evidence := .floor [(0, (340112 / 1529)), (1, (1019780 / 4587)), (4, (1 / 9)), (6, (1 / 3)), (11, (1 / 9))]

def x7Reduce17D3K1G3C2 : X7Evidence := .floor [(0, (635336 / 4587)), (1, (634780 / 4587)), (4, (1 / 6)), (6, (1 / 3)), (12, (1 / 12))]

def x7Reduce17D3K1G3C3 : X7Evidence := .floor [(0, (404336 / 4587)), (1, (403780 / 4587)), (4, (1 / 5)), (6, (1 / 3)), (13, (1 / 15))]

def x7Reduce17D3K1G3C4 : X7Evidence := .floor [(0, (250336 / 4587)), (1, (83260 / 1529)), (4, (2 / 9)), (6, (1 / 3)), (14, (1 / 18))]

def x7Reduce17D3K1G3C5 : X7Evidence := .floor [(0, (140336 / 4587)), (1, (139780 / 4587)), (4, (5 / 21)), (6, (1 / 3)), (15, (1 / 21))]

def x7Reduce17D3K1G3C6 : X7Evidence := .floor [(0, (57836 / 4587)), (1, (57280 / 4587)), (4, (1 / 4)), (6, (1 / 3)), (16, (1 / 24))]

def x7Reduce17D3K1G3C7 : X7Evidence := .floor [(1, (64295915 / 92943323)), (3, (13186000 / 14041797)), (4, (10641973 / 56167188)), (16, (1 / 24)), (17, (424978 / 14041797))]

def x7Reduce17D3K1G3C8 : X7Evidence := .floor [(1, (13733 / 38225)), (3, (2 / 3)), (4, (14649989 / 57750000)), (16, (2900099 / 115500000)), (17, (212489 / 14437500))]

def x7Reduce17D3K1G3C9 : X7Evidence := .floor [(1, (13733 / 38225)), (3, (2 / 3)), (4, (14649989 / 57750000)), (16, (2900099 / 115500000)), (17, (212489 / 14437500))]

def x7Reduce17D3K1G3 : ℕ → X7Evidence
  | 0 => x7Reduce17D3K1G3C0
  | 1 => x7Reduce17D3K1G3C0
  | 2 => x7Reduce17D3K1G3C0
  | 3 => x7Reduce17D3K1G3C1
  | 4 => x7Reduce17D3K1G3C2
  | 5 => x7Reduce17D3K1G3C3
  | 6 => x7Reduce17D3K1G3C4
  | 7 => x7Reduce17D3K1G3C5
  | 8 => x7Reduce17D3K1G3C6
  | 9 => x7Reduce17D3K1G3C7
  | 10 => x7Reduce17D3K1G3C8
  | 11 => x7Reduce17D3K1G3C9
  | _ => .floor []

def x7Reduce17D3K1G1C0 : X7Evidence := .floor [(0, (340112 / 1529)), (1, (1019780 / 4587)), (4, (1 / 9)), (6, (1 / 3)), (10, (1 / 9))]

def x7Reduce17D3K1G1C1 : X7Evidence := .floor [(0, (250336 / 4587)), (1, (83260 / 1529)), (4, (2 / 9)), (6, (1 / 3)), (11, (1 / 18))]

def x7Reduce17D3K1G1C2 : X7Evidence := .floor [(0, (10779268 / 295508301)), (3, (1033000 / 14881713)), (4, (10885999 / 44645139)), (6, (1 / 3)), (12, (1997857 / 44645139))]

def x7Reduce17D3K1G1C3 : X7Evidence := .floor [(0, (433865537 / 5021081571)), (3, (5939750 / 36122889)), (4, (32127175 / 108368667)), (6, (6047392 / 36122889)), (12, (1997857 / 108368667))]

def x7Reduce17D3K1G1 : ℕ → X7Evidence
  | 0 => x7Reduce17D3K1G1C0
  | 1 => x7Reduce17D3K1G1C0
  | 2 => x7Reduce17D3K1G1C0
  | 3 => x7Reduce17D3K1G1C0
  | 4 => x7Reduce17D3K1G1C1
  | 5 => x7Reduce17D3K1G1C1
  | 6 => x7Reduce17D3K1G1C1
  | 7 => x7Reduce17D3K1G1C2
  | 8 => x7Reduce17D3K1G1C2
  | 9 => x7Reduce17D3K1G1C2
  | 10 => x7Reduce17D3K1G1C3
  | 11 => x7Reduce17D3K1G1C3
  | _ => .floor []

def x7Reduce17D4K1G4C0 : X7Evidence := .floor [(0, (489194817 / 2422223452)), (3, (129125 / 60991238)), (4, (30237369 / 121982476)), (6, (1 / 4)), (10, (129125 / 121982476))]

def x7Reduce17D4K1G4C1 : X7Evidence := .floor [(0, (842084451 / 4208670356)), (3, (387375 / 105973714)), (4, (52470357 / 211947428)), (6, (1 / 4)), (11, (129125 / 105973714))]

def x7Reduce17D4K1G4C2 : X7Evidence := .floor [(0, (176444817 / 893223452)), (3, (129125 / 22491238)), (4, (5558247 / 22491238)), (6, (1 / 4)), (12, (129125 / 89964952))]

def x7Reduce17D4K1G4C3 : X7Evidence := .floor [(0, (113894817 / 587423452)), (3, (129125 / 14791238)), (4, (7292319 / 29582476)), (6, (1 / 4)), (13, (25825 / 14791238))]

def x7Reduce17D4K1G4C4 : X7Evidence := .floor [(0, (216584451 / 1150670356)), (3, (387375 / 28973714)), (4, (14228607 / 57947428)), (6, (1 / 4)), (14, (129125 / 57947428))]

def x7Reduce17D4K1G4C5 : X7Evidence := .floor [(0, (296863719 / 1665564164)), (3, (129125 / 5991238)), (4, (20452833 / 83877332)), (6, (1 / 4)), (15, (129125 / 41938666))]

def x7Reduce17D4K1G4C6 : X7Evidence := .floor [(0, (20069817 / 128723452)), (3, (129125 / 3241238)), (4, (3112113 / 12964952)), (6, (1 / 4)), (16, (129125 / 25929904))]

def x7Reduce17D4K1G4C7 : X7Evidence := .floor [(1, (44853415 / 92943323)), (3, (3593250 / 4680599)), (4, (41242183 / 224668752)), (16, (1 / 32)), (17, (110401 / 56167188))]

def x7Reduce17D4K1G4C8 : X7Evidence := .floor [(1, (35243 / 76450)), (3, (3 / 4)), (4, (86735401 / 462000000)), (16, (9293797 / 308000000)), (17, (110401 / 115500000))]

def x7Reduce17D4K1G4C9 : X7Evidence := .floor [(1, (35243 / 76450)), (3, (3 / 4)), (4, (86735401 / 462000000)), (16, (9293797 / 308000000)), (17, (110401 / 115500000))]

def x7Reduce17D4K1G4 : ℕ → X7Evidence
  | 0 => x7Reduce17D4K1G4C0
  | 1 => x7Reduce17D4K1G4C0
  | 2 => x7Reduce17D4K1G4C0
  | 3 => x7Reduce17D4K1G4C1
  | 4 => x7Reduce17D4K1G4C2
  | 5 => x7Reduce17D4K1G4C3
  | 6 => x7Reduce17D4K1G4C4
  | 7 => x7Reduce17D4K1G4C5
  | 8 => x7Reduce17D4K1G4C6
  | 9 => x7Reduce17D4K1G4C7
  | 10 => x7Reduce17D4K1G4C8
  | 11 => x7Reduce17D4K1G4C9
  | _ => .floor []

def x7Reduce17D5K1G5C0 : X7Evidence := .floor [(0, (452333 / 382250)), (1, (448357 / 382250)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce17D5K1G5C1 : X7Evidence := .floor [(0, (452333 / 382250)), (1, (448357 / 382250)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce17D5K1G5C2 : X7Evidence := .floor [(0, (452333 / 382250)), (1, (448357 / 382250)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce17D5K1G5C3 : X7Evidence := .floor [(0, (452333 / 382250)), (1, (448357 / 382250)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce17D5K1G5C4 : X7Evidence := .floor [(0, (452333 / 382250)), (1, (448357 / 382250)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce17D5K1G5C5 : X7Evidence := .floor [(0, (452333 / 382250)), (1, (448357 / 382250)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce17D5K1G5C6 : X7Evidence := .floor [(0, (452333 / 382250)), (1, (448357 / 382250)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce17D5K1G5C7 : X7Evidence := .floor [(0, (452333 / 382250)), (1, (448357 / 382250)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce17D5K1G5C8 : X7Evidence := .floor [(0, (452333 / 382250)), (1, (448357 / 382250)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce17D5K1G5C9 : X7Evidence := .floor [(0, (452333 / 382250)), (1, (448357 / 382250)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce17D5K1G5 : ℕ → X7Evidence
  | 0 => x7Reduce17D5K1G5C0
  | 1 => x7Reduce17D5K1G5C0
  | 2 => x7Reduce17D5K1G5C0
  | 3 => x7Reduce17D5K1G5C1
  | 4 => x7Reduce17D5K1G5C2
  | 5 => x7Reduce17D5K1G5C3
  | 6 => x7Reduce17D5K1G5C4
  | 7 => x7Reduce17D5K1G5C5
  | 8 => x7Reduce17D5K1G5C6
  | 9 => x7Reduce17D5K1G5C7
  | 10 => x7Reduce17D5K1G5C8
  | 11 => x7Reduce17D5K1G5C9
  | _ => .floor []

def x7Reduce17D5K1G1C0 : X7Evidence := .floor [(0, (452333 / 382250)), (1, (448357 / 382250)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce17D5K1G1C1 : X7Evidence := .floor [(0, (452333 / 382250)), (1, (448357 / 382250)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce17D5K1G1C2 : X7Evidence := .floor [(0, (452333 / 382250)), (1, (448357 / 382250)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce17D5K1G1 : ℕ → X7Evidence
  | 0 => x7Reduce17D5K1G1C0
  | 1 => x7Reduce17D5K1G1C0
  | 2 => x7Reduce17D5K1G1C0
  | 3 => x7Reduce17D5K1G1C0
  | 4 => x7Reduce17D5K1G1C0
  | 5 => x7Reduce17D5K1G1C0
  | 6 => x7Reduce17D5K1G1C1
  | 7 => x7Reduce17D5K1G1C1
  | 8 => x7Reduce17D5K1G1C1
  | 9 => x7Reduce17D5K1G1C1
  | 10 => x7Reduce17D5K1G1C1
  | 11 => x7Reduce17D5K1G1C2
  | _ => .floor []

def x7Reduce17Cases : X7Type → ℕ → X7Evidence
  | ⟨1, 2, 0⟩ => x7Reduce17D1K2G1
  | ⟨1, 5, 0⟩ => x7Reduce17D1K5G1
  | ⟨2, 1, 0⟩ => x7Reduce17D2K1G2
  | ⟨2, 1, 1⟩ => x7Reduce17D2K1G1
  | ⟨2, 2, 0⟩ => x7Reduce17D2K2G2
  | ⟨2, 2, 1⟩ => x7Reduce17D2K2G1
  | ⟨3, 1, 0⟩ => x7Reduce17D3K1G3
  | ⟨3, 1, 1⟩ => x7Reduce17D3K1G1
  | ⟨3, 1, 2⟩ => x7Reduce17D3K1G1
  | ⟨4, 1, 0⟩ => x7Reduce17D4K1G4
  | ⟨5, 1, 0⟩ => x7Reduce17D5K1G5
  | ⟨5, 1, 1⟩ => x7Reduce17D5K1G1
  | ⟨5, 1, 2⟩ => x7Reduce17D5K1G1
  | ⟨5, 1, 3⟩ => x7Reduce17D5K1G1
  | ⟨5, 1, 4⟩ => x7Reduce17D5K1G1
  | _ => fun _ => .floor []

theorem x7Reduce17Cases_ok : ∀ ty ∈ x7NonSurvivors, ∀ q ≤ 11,
    (x7Reduce17Cases ty q).ok x7Reduce17Cell ty q = true := by
  intro ty hty q hq
  simp only [x7NonSurvivors, List.mem_cons, List.not_mem_nil, or_false] at hty
  rcases hty with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> interval_cases q <;> decide +kernel

def x7Reduce17Strip : X7Strip x7NonSurvivors := ⟨x7Reduce17Cell, x7Reduce17Cases, x7Reduce17Cases_ok⟩

end Erdos361.Certificates.Row24Signed
