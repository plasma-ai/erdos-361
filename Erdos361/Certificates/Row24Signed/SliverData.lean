module

public import Erdos361.Certificates.Row24Signed.SliverChecker
import Mathlib.Tactic.IntervalCases

/-! # Exact sliver cuts -/

@[expose] public section

namespace Erdos361.Certificates.Row24Signed

def sliverD1K1G1C0Hard : Witness := [(0, (18 / 517)), (2, (1125 / 517)), (4, (63 / 47)), (5, (63 / 47)), (11, (63 / 47))]

def sliverD1K1G1C0Soft : Witness := [(0, (18 / 517)), (2, (1125 / 517)), (4, (63 / 47)), (5, (63 / 47)), (11, (63 / 47))]

def sliverD1K1G1C1Hard : Witness := [(0, (9 / 451)), (2, (909 / 451)), (4, (63 / 41)), (5, (63 / 41)), (12, (63 / 41))]

def sliverD1K1G1C1Soft : Witness := [(0, (9 / 451)), (2, (909 / 451)), (4, (63 / 41)), (5, (63 / 41)), (12, (63 / 41))]

def sliverD1K1G1C2Hard : Witness := [(2, (9 / 5)), (4, (9 / 5)), (5, (9 / 5)), (13, (9 / 5))]

def sliverD1K1G1C2Soft : Witness := [(2, (9 / 5)), (4, (9 / 5)), (5, (9 / 5)), (13, (9 / 5))]

def sliverD1K1G1C3Hard : Witness := [(1, (3 / 11)), (2, (36 / 11)), (4, (24 / 11)), (5, (24 / 11)), (14, (24 / 11))]

def sliverD1K1G1C3Soft : Witness := [(1, (3 / 11)), (2, (36 / 11)), (4, (24 / 11)), (5, (24 / 11)), (14, (24 / 11))]

def sliverD1K1G1C4Hard : Witness := [(1, (9 / 13)), (2, (72 / 13)), (4, (36 / 13)), (5, (36 / 13)), (15, (36 / 13))]

def sliverD1K1G1C4Soft : Witness := [(1, (9 / 13)), (2, (72 / 13)), (4, (36 / 13)), (5, (36 / 13)), (15, (36 / 13))]

def sliverD1K1G1C5Hard : Witness := [(1, (27 / 19)), (2, (180 / 19)), (4, (72 / 19)), (5, (72 / 19)), (16, (72 / 19))]

def sliverD1K1G1C5Soft : Witness := [(1, (27 / 19)), (2, (180 / 19)), (4, (72 / 19)), (5, (72 / 19)), (16, (72 / 19))]

def sliverD1K1G1C6Hard : Witness := [(1, 3), (2, 18), (4, 6), (5, 6), (17, 6)]

def sliverD1K1G1C6Soft : Witness := [(1, 3), (2, 18), (4, 6), (5, 6), (17, 6)]

def sliverD1K1G1C7Hard : Witness := [(1, 9), (2, (252 / 5)), (4, (72 / 5)), (5, (72 / 5)), (18, (72 / 5))]

def sliverD1K1G1C7Soft : Witness := [(0, (54 / 11)), (2, (7443 / 22)), (4, (21 / 2)), (9, (147 / 2)), (17, (21 / 2))]

def sliverD1K1G1C8Hard : Witness := [(1, 45), (2, (10620 / 77)), (10, (648 / 7)), (18, (72 / 7)), (19, 36)]

def sliverD1K1G1C8Soft : Witness := [(0, (54 / 11)), (2, (7443 / 22)), (4, (21 / 2)), (9, (147 / 2)), (17, (21 / 2))]

def sliverD1K1G1C9Hard : Witness := [(0, (8 / 11)), (1, 7), (3, 80), (10, 100), (19, 10)]

def sliverD1K1G1C9Soft : Witness := [(0, (54 / 11)), (2, (7443 / 22)), (4, (21 / 2)), (9, (147 / 2)), (17, (21 / 2))]

def sliverD1K1G1C10Hard : Witness := [(0, (8 / 11)), (1, 7), (3, 80), (10, 100), (19, 10)]

def sliverD1K1G1C10Soft : Witness := [(0, (54 / 11)), (2, (7443 / 22)), (4, (21 / 2)), (9, (147 / 2)), (17, (21 / 2))]

def sliverD1K1G1C11Hard : Witness := [(0, (8 / 11)), (1, 7), (3, 80), (10, 100), (19, 10)]

def sliverD1K1G1C11Soft : Witness := [(0, (54 / 11)), (2, (7443 / 22)), (4, (21 / 2)), (9, (147 / 2)), (17, (21 / 2))]

def sliverD1K1G1 : ℕ → Bool → Witness
  | 0, false => sliverD1K1G1C0Hard
  | 0, true => sliverD1K1G1C0Soft
  | 1, false => sliverD1K1G1C0Hard
  | 1, true => sliverD1K1G1C0Soft
  | 2, false => sliverD1K1G1C0Hard
  | 2, true => sliverD1K1G1C0Soft
  | 3, false => sliverD1K1G1C1Hard
  | 3, true => sliverD1K1G1C1Soft
  | 4, false => sliverD1K1G1C2Hard
  | 4, true => sliverD1K1G1C2Soft
  | 5, false => sliverD1K1G1C3Hard
  | 5, true => sliverD1K1G1C3Soft
  | 6, false => sliverD1K1G1C4Hard
  | 6, true => sliverD1K1G1C4Soft
  | 7, false => sliverD1K1G1C5Hard
  | 7, true => sliverD1K1G1C5Soft
  | 8, false => sliverD1K1G1C6Hard
  | 8, true => sliverD1K1G1C6Soft
  | 9, false => sliverD1K1G1C7Hard
  | 9, true => sliverD1K1G1C7Soft
  | 10, false => sliverD1K1G1C8Hard
  | 10, true => sliverD1K1G1C8Soft
  | 11, false => sliverD1K1G1C9Hard
  | 11, true => sliverD1K1G1C9Soft
  | _, _ => []

def sliverD1K1R0 : SliverCut ⟨1, 1, 0⟩ := ⟨sliverD1K1G1, by
  intro q hq soft
  interval_cases q <;> cases soft <;> decide +kernel⟩

def sliverD1K2G1C0Hard : Witness := [(0, (36 / 341)), (2, (2250 / 341)), (4, (126 / 31)), (5, (126 / 31)), (11, (63 / 31))]

def sliverD1K2G1C0Soft : Witness := [(0, (36 / 341)), (2, (2250 / 341)), (4, (126 / 31)), (5, (126 / 31)), (11, (63 / 31))]

def sliverD1K2G1C1Hard : Witness := [(0, (27 / 275)), (2, (2034 / 275)), (4, (126 / 25)), (5, (126 / 25)), (12, (63 / 25))]

def sliverD1K2G1C1Soft : Witness := [(0, (27 / 275)), (2, (2034 / 275)), (4, (126 / 25)), (5, (126 / 25)), (12, (63 / 25))]

def sliverD1K2G1C2Hard : Witness := [(0, (18 / 209)), (2, (1818 / 209)), (4, (126 / 19)), (5, (126 / 19)), (13, (63 / 19))]

def sliverD1K2G1C2Soft : Witness := [(0, (18 / 209)), (2, (1818 / 209)), (4, (126 / 19)), (5, (126 / 19)), (13, (63 / 19))]

def sliverD1K2G1C3Hard : Witness := [(0, (9 / 143)), (2, (1602 / 143)), (4, (126 / 13)), (5, (126 / 13)), (14, (63 / 13))]

def sliverD1K2G1C3Soft : Witness := [(0, (9 / 143)), (2, (1602 / 143)), (4, (126 / 13)), (5, (126 / 13)), (14, (63 / 13))]

def sliverD1K2G1C4Hard : Witness := [(2, 18), (4, 18), (5, 18), (15, 9)]

def sliverD1K2G1C4Soft : Witness := [(2, 18), (4, 18), (5, 18), (15, 9)]

def sliverD1K2G1C5Hard : Witness := [(1, 9), (2, 180), (4, 144), (5, 144), (16, 72)]

def sliverD1K2G1C5Soft : Witness := [(0, (96 / 11)), (2, (6462 / 11)), (4, 42), (9, 126), (15, 21)]

def sliverD1K2G1C6Hard : Witness := [(0, (83 / 121)), (1, (182 / 11)), (3, (625 / 11)), (10, (2000 / 11)), (16, (125 / 11))]

def sliverD1K2G1C6Soft : Witness := [(0, (96 / 11)), (2, (6462 / 11)), (4, 42), (9, 126), (15, 21)]

def sliverD1K2G1C7Hard : Witness := [(0, (83 / 121)), (1, (182 / 11)), (3, (625 / 11)), (10, (2000 / 11)), (16, (125 / 11))]

def sliverD1K2G1C7Soft : Witness := [(0, (96 / 11)), (2, (6462 / 11)), (4, 42), (9, 126), (15, 21)]

def sliverD1K2G1C8Hard : Witness := [(0, (83 / 121)), (1, (182 / 11)), (3, (625 / 11)), (10, (2000 / 11)), (16, (125 / 11))]

def sliverD1K2G1C8Soft : Witness := [(0, (96 / 11)), (2, (6462 / 11)), (4, 42), (9, 126), (15, 21)]

def sliverD1K2G1C9Hard : Witness := [(0, (83 / 121)), (1, (182 / 11)), (3, (625 / 11)), (10, (2000 / 11)), (16, (125 / 11))]

def sliverD1K2G1C9Soft : Witness := [(0, (96 / 11)), (2, (6462 / 11)), (4, 42), (9, 126), (15, 21)]

def sliverD1K2G1 : ℕ → Bool → Witness
  | 0, false => sliverD1K2G1C0Hard
  | 0, true => sliverD1K2G1C0Soft
  | 1, false => sliverD1K2G1C0Hard
  | 1, true => sliverD1K2G1C0Soft
  | 2, false => sliverD1K2G1C0Hard
  | 2, true => sliverD1K2G1C0Soft
  | 3, false => sliverD1K2G1C0Hard
  | 3, true => sliverD1K2G1C0Soft
  | 4, false => sliverD1K2G1C0Hard
  | 4, true => sliverD1K2G1C0Soft
  | 5, false => sliverD1K2G1C1Hard
  | 5, true => sliverD1K2G1C1Soft
  | 6, false => sliverD1K2G1C2Hard
  | 6, true => sliverD1K2G1C2Soft
  | 7, false => sliverD1K2G1C3Hard
  | 7, true => sliverD1K2G1C3Soft
  | 8, false => sliverD1K2G1C4Hard
  | 8, true => sliverD1K2G1C4Soft
  | 9, false => sliverD1K2G1C5Hard
  | 9, true => sliverD1K2G1C5Soft
  | 10, false => sliverD1K2G1C6Hard
  | 10, true => sliverD1K2G1C6Soft
  | 11, false => sliverD1K2G1C7Hard
  | 11, true => sliverD1K2G1C7Soft
  | _, _ => []

def sliverD1K2R0 : SliverCut ⟨1, 2, 0⟩ := ⟨sliverD1K2G1, by
  intro q hq soft
  interval_cases q <;> cases soft <;> decide +kernel⟩

def sliverD1K3G1C0Hard : Witness := [(0, (18 / 55)), (2, (225 / 11)), (4, (63 / 5)), (5, (63 / 5)), (11, (21 / 5))]

def sliverD1K3G1C0Soft : Witness := [(0, (18 / 55)), (2, (225 / 11)), (4, (63 / 5)), (5, (63 / 5)), (11, (21 / 5))]

def sliverD1K3G1C1Hard : Witness := [(0, (5 / 11)), (2, (351 / 11)), (4, 21), (5, 21), (12, 7)]

def sliverD1K3G1C1Soft : Witness := [(0, (5 / 11)), (2, (351 / 11)), (4, 21), (5, 21), (12, 7)]

def sliverD1K3G1C2Hard : Witness := [(0, (12 / 11)), (2, (981 / 11)), (4, 63), (5, 63), (13, 21)]

def sliverD1K3G1C2Soft : Witness := [(0, (12 / 11)), (2, (981 / 11)), (4, 63), (5, 63), (13, 21)]

def sliverD1K3G1C3Hard : Witness := [(0, (28 / 11)), (1, 87), (3, 100), (10, 900), (13, 50)]

def sliverD1K3G1C3Soft : Witness := [(0, (12 / 11)), (2, (414 / 11)), (9, (21 / 2)), (10, 252), (13, 21)]

def sliverD1K3G1C4Hard : Witness := [(0, (28 / 11)), (1, 87), (3, 100), (10, 900), (13, 50)]

def sliverD1K3G1C4Soft : Witness := [(0, (12 / 11)), (2, (414 / 11)), (9, (21 / 2)), (10, 252), (13, 21)]

def sliverD1K3G1C5Hard : Witness := [(0, (28 / 11)), (1, 87), (3, 100), (10, 900), (13, 50)]

def sliverD1K3G1C5Soft : Witness := [(0, (12 / 11)), (2, (414 / 11)), (9, (21 / 2)), (10, 252), (13, 21)]

def sliverD1K3G1C6Hard : Witness := [(0, (28 / 11)), (1, 87), (3, 100), (10, 900), (13, 50)]

def sliverD1K3G1C6Soft : Witness := [(0, (12 / 11)), (2, (414 / 11)), (9, (21 / 2)), (10, 252), (13, 21)]

def sliverD1K3G1C7Hard : Witness := [(0, (28 / 11)), (1, 87), (3, 100), (10, 900), (13, 50)]

def sliverD1K3G1C7Soft : Witness := [(0, (12 / 11)), (2, (414 / 11)), (9, (21 / 2)), (10, 252), (13, 21)]

def sliverD1K3G1 : ℕ → Bool → Witness
  | 0, false => sliverD1K3G1C0Hard
  | 0, true => sliverD1K3G1C0Soft
  | 1, false => sliverD1K3G1C0Hard
  | 1, true => sliverD1K3G1C0Soft
  | 2, false => sliverD1K3G1C0Hard
  | 2, true => sliverD1K3G1C0Soft
  | 3, false => sliverD1K3G1C0Hard
  | 3, true => sliverD1K3G1C0Soft
  | 4, false => sliverD1K3G1C0Hard
  | 4, true => sliverD1K3G1C0Soft
  | 5, false => sliverD1K3G1C0Hard
  | 5, true => sliverD1K3G1C0Soft
  | 6, false => sliverD1K3G1C0Hard
  | 6, true => sliverD1K3G1C0Soft
  | 7, false => sliverD1K3G1C1Hard
  | 7, true => sliverD1K3G1C1Soft
  | 8, false => sliverD1K3G1C2Hard
  | 8, true => sliverD1K3G1C2Soft
  | 9, false => sliverD1K3G1C3Hard
  | 9, true => sliverD1K3G1C3Soft
  | 10, false => sliverD1K3G1C4Hard
  | 10, true => sliverD1K3G1C4Soft
  | 11, false => sliverD1K3G1C5Hard
  | 11, true => sliverD1K3G1C5Soft
  | _, _ => []

def sliverD1K3R0 : SliverCut ⟨1, 3, 0⟩ := ⟨sliverD1K3G1, by
  intro q hq soft
  interval_cases q <;> cases soft <;> decide +kernel⟩

def sliverD1K4G1C0Hard : Witness := [(0, (12 / 11)), (2, (36 / 11)), (5, 168), (10, 420), (11, 21)]

def sliverD1K4G1C0Soft : Witness := [(0, (432 / 11)), (2, (22716 / 11)), (5, 1323), (10, 2520), (11, 126)]

def sliverD1K4G1C1Hard : Witness := [(0, (34 / 33)), (1, (247 / 6)), (10, (1250 / 3)), (11, (125 / 6))]

def sliverD1K4G1C1Soft : Witness := [(0, (34 / 33)), (1, (101 / 48)), (4, (625 / 12)), (10, (1250 / 3)), (11, (1625 / 48))]

def sliverD1K4G1C2Hard : Witness := [(0, (34 / 33)), (1, (247 / 6)), (10, (1250 / 3)), (11, (125 / 6))]

def sliverD1K4G1C2Soft : Witness := [(0, (34 / 33)), (1, (101 / 48)), (4, (625 / 12)), (10, (1250 / 3)), (11, (1625 / 48))]

def sliverD1K4G1C3Hard : Witness := [(0, (34 / 33)), (1, (247 / 6)), (10, (1250 / 3)), (11, (125 / 6))]

def sliverD1K4G1C3Soft : Witness := [(0, (34 / 33)), (1, (101 / 48)), (4, (625 / 12)), (10, (1250 / 3)), (11, (1625 / 48))]

def sliverD1K4G1C4Hard : Witness := [(0, (34 / 33)), (1, (247 / 6)), (10, (1250 / 3)), (11, (125 / 6))]

def sliverD1K4G1C4Soft : Witness := [(0, (34 / 33)), (1, (101 / 48)), (4, (625 / 12)), (10, (1250 / 3)), (11, (1625 / 48))]

def sliverD1K4G1C5Hard : Witness := [(0, (34 / 33)), (1, (247 / 6)), (10, (1250 / 3)), (11, (125 / 6))]

def sliverD1K4G1C5Soft : Witness := [(0, (34 / 33)), (1, (101 / 48)), (4, (625 / 12)), (10, (1250 / 3)), (11, (1625 / 48))]

def sliverD1K4G1 : ℕ → Bool → Witness
  | 0, false => sliverD1K4G1C0Hard
  | 0, true => sliverD1K4G1C0Soft
  | 1, false => sliverD1K4G1C0Hard
  | 1, true => sliverD1K4G1C0Soft
  | 2, false => sliverD1K4G1C0Hard
  | 2, true => sliverD1K4G1C0Soft
  | 3, false => sliverD1K4G1C0Hard
  | 3, true => sliverD1K4G1C0Soft
  | 4, false => sliverD1K4G1C0Hard
  | 4, true => sliverD1K4G1C0Soft
  | 5, false => sliverD1K4G1C0Hard
  | 5, true => sliverD1K4G1C0Soft
  | 6, false => sliverD1K4G1C0Hard
  | 6, true => sliverD1K4G1C0Soft
  | 7, false => sliverD1K4G1C0Hard
  | 7, true => sliverD1K4G1C0Soft
  | 8, false => sliverD1K4G1C0Hard
  | 8, true => sliverD1K4G1C0Soft
  | 9, false => sliverD1K4G1C1Hard
  | 9, true => sliverD1K4G1C1Soft
  | 10, false => sliverD1K4G1C2Hard
  | 10, true => sliverD1K4G1C2Soft
  | 11, false => sliverD1K4G1C3Hard
  | 11, true => sliverD1K4G1C3Soft
  | _, _ => []

def sliverD1K4R0 : SliverCut ⟨1, 4, 0⟩ := ⟨sliverD1K4G1, by
  intro q hq soft
  interval_cases q <;> cases soft <;> decide +kernel⟩

def sliverD1K5G1C0Hard : Witness := [(0, (34 / 33)), (1, (61 / 3)), (3, (250 / 3)), (5, (250 / 3)), (10, (1250 / 3))]

def sliverD1K5G1C0Soft : Witness := [(0, (96 / 11)), (2, (4572 / 11)), (3, 168), (5, 273), (10, 840)]

def sliverD1K5G1C1Hard : Witness := [(0, (34 / 33)), (1, (61 / 3)), (3, (250 / 3)), (5, (250 / 3)), (10, (1250 / 3))]

def sliverD1K5G1C1Soft : Witness := [(0, (96 / 11)), (2, (4572 / 11)), (3, 168), (5, 273), (10, 840)]

def sliverD1K5G1C2Hard : Witness := [(0, (34 / 33)), (1, (61 / 3)), (3, (250 / 3)), (5, (250 / 3)), (10, (1250 / 3))]

def sliverD1K5G1C2Soft : Witness := [(0, (96 / 11)), (2, (4572 / 11)), (3, 168), (5, 273), (10, 840)]

def sliverD1K5G1C3Hard : Witness := [(0, (34 / 33)), (1, (61 / 3)), (3, (250 / 3)), (5, (250 / 3)), (10, (1250 / 3))]

def sliverD1K5G1C3Soft : Witness := [(0, (96 / 11)), (2, (4572 / 11)), (3, 168), (5, 273), (10, 840)]

def sliverD1K5G1 : ℕ → Bool → Witness
  | 0, false => sliverD1K5G1C0Hard
  | 0, true => sliverD1K5G1C0Soft
  | 1, false => sliverD1K5G1C0Hard
  | 1, true => sliverD1K5G1C0Soft
  | 2, false => sliverD1K5G1C0Hard
  | 2, true => sliverD1K5G1C0Soft
  | 3, false => sliverD1K5G1C0Hard
  | 3, true => sliverD1K5G1C0Soft
  | 4, false => sliverD1K5G1C0Hard
  | 4, true => sliverD1K5G1C0Soft
  | 5, false => sliverD1K5G1C0Hard
  | 5, true => sliverD1K5G1C0Soft
  | 6, false => sliverD1K5G1C0Hard
  | 6, true => sliverD1K5G1C0Soft
  | 7, false => sliverD1K5G1C0Hard
  | 7, true => sliverD1K5G1C0Soft
  | 8, false => sliverD1K5G1C0Hard
  | 8, true => sliverD1K5G1C0Soft
  | 9, false => sliverD1K5G1C0Hard
  | 9, true => sliverD1K5G1C0Soft
  | 10, false => sliverD1K5G1C0Hard
  | 10, true => sliverD1K5G1C0Soft
  | 11, false => sliverD1K5G1C1Hard
  | 11, true => sliverD1K5G1C1Soft
  | _, _ => []

def sliverD1K5R0 : SliverCut ⟨1, 5, 0⟩ := ⟨sliverD1K5G1, by
  intro q hq soft
  interval_cases q <;> cases soft <;> decide +kernel⟩

def sliverD1K6G1C0Hard : Witness := [(0, (64 / 143)), (1, (181 / 13)), (3, (500 / 13)), (5, (500 / 13)), (10, (3000 / 13))]

def sliverD1K6G1C0Soft : Witness := [(0, (144 / 55)), (2, (6984 / 55)), (3, (252 / 5)), (5, (441 / 5)), (10, (1512 / 5))]

def sliverD1K6G1C1Hard : Witness := [(0, (64 / 143)), (1, (181 / 13)), (3, (500 / 13)), (5, (500 / 13)), (10, (3000 / 13))]

def sliverD1K6G1C1Soft : Witness := [(0, (144 / 55)), (2, (6984 / 55)), (3, (252 / 5)), (5, (441 / 5)), (10, (1512 / 5))]

def sliverD1K6G1 : ℕ → Bool → Witness
  | 0, false => sliverD1K6G1C0Hard
  | 0, true => sliverD1K6G1C0Soft
  | 1, false => sliverD1K6G1C0Hard
  | 1, true => sliverD1K6G1C0Soft
  | 2, false => sliverD1K6G1C0Hard
  | 2, true => sliverD1K6G1C0Soft
  | 3, false => sliverD1K6G1C0Hard
  | 3, true => sliverD1K6G1C0Soft
  | 4, false => sliverD1K6G1C0Hard
  | 4, true => sliverD1K6G1C0Soft
  | 5, false => sliverD1K6G1C0Hard
  | 5, true => sliverD1K6G1C0Soft
  | 6, false => sliverD1K6G1C0Hard
  | 6, true => sliverD1K6G1C0Soft
  | 7, false => sliverD1K6G1C0Hard
  | 7, true => sliverD1K6G1C0Soft
  | 8, false => sliverD1K6G1C0Hard
  | 8, true => sliverD1K6G1C0Soft
  | 9, false => sliverD1K6G1C0Hard
  | 9, true => sliverD1K6G1C0Soft
  | 10, false => sliverD1K6G1C0Hard
  | 10, true => sliverD1K6G1C0Soft
  | 11, false => sliverD1K6G1C0Hard
  | 11, true => sliverD1K6G1C0Soft
  | _, _ => []

def sliverD1K6R0 : SliverCut ⟨1, 6, 0⟩ := ⟨sliverD1K6G1, by
  intro q hq soft
  interval_cases q <;> cases soft <;> decide +kernel⟩

def sliverD1K7G1C0Hard : Witness := [(0, (3 / 11)), (1, 12), (3, 25), (5, 25), (10, 175)]

def sliverD1K7G1C0Soft : Witness := [(0, (288 / 187)), (2, (14220 / 187)), (3, (504 / 17)), (5, (945 / 17)), (10, (3528 / 17))]

def sliverD1K7G1 : ℕ → Bool → Witness
  | 0, false => sliverD1K7G1C0Hard
  | 0, true => sliverD1K7G1C0Soft
  | 1, false => sliverD1K7G1C0Hard
  | 1, true => sliverD1K7G1C0Soft
  | 2, false => sliverD1K7G1C0Hard
  | 2, true => sliverD1K7G1C0Soft
  | 3, false => sliverD1K7G1C0Hard
  | 3, true => sliverD1K7G1C0Soft
  | 4, false => sliverD1K7G1C0Hard
  | 4, true => sliverD1K7G1C0Soft
  | 5, false => sliverD1K7G1C0Hard
  | 5, true => sliverD1K7G1C0Soft
  | 6, false => sliverD1K7G1C0Hard
  | 6, true => sliverD1K7G1C0Soft
  | 7, false => sliverD1K7G1C0Hard
  | 7, true => sliverD1K7G1C0Soft
  | 8, false => sliverD1K7G1C0Hard
  | 8, true => sliverD1K7G1C0Soft
  | 9, false => sliverD1K7G1C0Hard
  | 9, true => sliverD1K7G1C0Soft
  | 10, false => sliverD1K7G1C0Hard
  | 10, true => sliverD1K7G1C0Soft
  | 11, false => sliverD1K7G1C0Hard
  | 11, true => sliverD1K7G1C0Soft
  | _, _ => []

def sliverD1K7R0 : SliverCut ⟨1, 7, 0⟩ := ⟨sliverD1K7G1, by
  intro q hq soft
  interval_cases q <;> cases soft <;> decide +kernel⟩

def sliverD2K1G2C0Hard : Witness := [(0, (18 / 517)), (2, (1125 / 517)), (4, (63 / 47)), (5, (63 / 47)), (11, (63 / 47))]

def sliverD2K1G2C0Soft : Witness := [(0, (18 / 517)), (2, (1125 / 517)), (4, (63 / 47)), (5, (63 / 47)), (11, (63 / 47))]

def sliverD2K1G2C1Hard : Witness := [(0, (9 / 451)), (2, (909 / 451)), (4, (63 / 41)), (5, (63 / 41)), (12, (63 / 41))]

def sliverD2K1G2C1Soft : Witness := [(0, (9 / 451)), (2, (909 / 451)), (4, (63 / 41)), (5, (63 / 41)), (12, (63 / 41))]

def sliverD2K1G2C2Hard : Witness := [(2, (9 / 5)), (4, (9 / 5)), (5, (9 / 5)), (13, (9 / 5))]

def sliverD2K1G2C2Soft : Witness := [(2, (9 / 5)), (4, (9 / 5)), (5, (9 / 5)), (13, (9 / 5))]

def sliverD2K1G2C3Hard : Witness := [(1, (3 / 11)), (2, (36 / 11)), (4, (24 / 11)), (5, (24 / 11)), (14, (24 / 11))]

def sliverD2K1G2C3Soft : Witness := [(1, (3 / 11)), (2, (36 / 11)), (4, (24 / 11)), (5, (24 / 11)), (14, (24 / 11))]

def sliverD2K1G2C4Hard : Witness := [(1, (9 / 13)), (2, (72 / 13)), (4, (36 / 13)), (5, (36 / 13)), (15, (36 / 13))]

def sliverD2K1G2C4Soft : Witness := [(1, (9 / 13)), (2, (72 / 13)), (4, (36 / 13)), (5, (36 / 13)), (15, (36 / 13))]

def sliverD2K1G2C5Hard : Witness := [(1, (27 / 19)), (2, (180 / 19)), (4, (72 / 19)), (5, (72 / 19)), (16, (72 / 19))]

def sliverD2K1G2C5Soft : Witness := [(1, (27 / 19)), (2, (180 / 19)), (4, (72 / 19)), (5, (72 / 19)), (16, (72 / 19))]

def sliverD2K1G2C6Hard : Witness := [(1, 3), (2, 18), (4, 6), (5, 6), (17, 6)]

def sliverD2K1G2C6Soft : Witness := [(1, (585 / 113)), (2, (22212 / 1243)), (10, (4032 / 113)), (16, (360 / 113)), (17, (648 / 113))]

def sliverD2K1G2C7Hard : Witness := [(1, 9), (2, (252 / 5)), (4, (72 / 5)), (5, (72 / 5)), (18, (72 / 5))]

def sliverD2K1G2C7Soft : Witness := [(0, (54 / 11)), (2, (7443 / 22)), (4, (21 / 2)), (9, (147 / 2)), (17, (21 / 2))]

def sliverD2K1G2C8Hard : Witness := [(0, (162 / 319)), (1, (423 / 29)), (3, (1750 / 29)), (10, (4500 / 29)), (18, (250 / 29))]

def sliverD2K1G2C8Soft : Witness := [(0, (54 / 11)), (2, (7443 / 22)), (4, (21 / 2)), (9, (147 / 2)), (17, (21 / 2))]

def sliverD2K1G2C9Hard : Witness := [(0, (162 / 319)), (1, (423 / 29)), (3, (1750 / 29)), (10, (4500 / 29)), (18, (250 / 29))]

def sliverD2K1G2C9Soft : Witness := [(0, (54 / 11)), (2, (7443 / 22)), (4, (21 / 2)), (9, (147 / 2)), (17, (21 / 2))]

def sliverD2K1G2C10Hard : Witness := [(0, (162 / 319)), (1, (423 / 29)), (3, (1750 / 29)), (10, (4500 / 29)), (18, (250 / 29))]

def sliverD2K1G2C10Soft : Witness := [(0, (54 / 11)), (2, (7443 / 22)), (4, (21 / 2)), (9, (147 / 2)), (17, (21 / 2))]

def sliverD2K1G2C11Hard : Witness := [(0, (162 / 319)), (1, (423 / 29)), (3, (1750 / 29)), (10, (4500 / 29)), (18, (250 / 29))]

def sliverD2K1G2C11Soft : Witness := [(0, (54 / 11)), (2, (7443 / 22)), (4, (21 / 2)), (9, (147 / 2)), (17, (21 / 2))]

def sliverD2K1G2 : ℕ → Bool → Witness
  | 0, false => sliverD2K1G2C0Hard
  | 0, true => sliverD2K1G2C0Soft
  | 1, false => sliverD2K1G2C0Hard
  | 1, true => sliverD2K1G2C0Soft
  | 2, false => sliverD2K1G2C0Hard
  | 2, true => sliverD2K1G2C0Soft
  | 3, false => sliverD2K1G2C1Hard
  | 3, true => sliverD2K1G2C1Soft
  | 4, false => sliverD2K1G2C2Hard
  | 4, true => sliverD2K1G2C2Soft
  | 5, false => sliverD2K1G2C3Hard
  | 5, true => sliverD2K1G2C3Soft
  | 6, false => sliverD2K1G2C4Hard
  | 6, true => sliverD2K1G2C4Soft
  | 7, false => sliverD2K1G2C5Hard
  | 7, true => sliverD2K1G2C5Soft
  | 8, false => sliverD2K1G2C6Hard
  | 8, true => sliverD2K1G2C6Soft
  | 9, false => sliverD2K1G2C7Hard
  | 9, true => sliverD2K1G2C7Soft
  | 10, false => sliverD2K1G2C8Hard
  | 10, true => sliverD2K1G2C8Soft
  | 11, false => sliverD2K1G2C9Hard
  | 11, true => sliverD2K1G2C9Soft
  | _, _ => []

def sliverD2K1R0 : SliverCut ⟨2, 1, 0⟩ := ⟨sliverD2K1G2, by
  intro q hq soft
  interval_cases q <;> cases soft <;> decide +kernel⟩

def sliverD2K1G1C0Hard : Witness := [(0, (18 / 517)), (2, (1125 / 517)), (4, (63 / 47)), (5, (63 / 47)), (11, (63 / 47))]

def sliverD2K1G1C0Soft : Witness := [(0, (18 / 517)), (2, (1125 / 517)), (4, (63 / 47)), (5, (63 / 47)), (11, (63 / 47))]

def sliverD2K1G1C1Hard : Witness := [(2, (9 / 5)), (4, (9 / 5)), (5, (9 / 5)), (12, (9 / 5))]

def sliverD2K1G1C1Soft : Witness := [(2, (9 / 5)), (4, (9 / 5)), (5, (9 / 5)), (12, (9 / 5))]

def sliverD2K1G1C2Hard : Witness := [(1, (9 / 13)), (2, (72 / 13)), (4, (36 / 13)), (5, (36 / 13)), (13, (36 / 13))]

def sliverD2K1G1C2Soft : Witness := [(1, (9 / 13)), (2, (72 / 13)), (4, (36 / 13)), (5, (36 / 13)), (13, (36 / 13))]

def sliverD2K1G1C3Hard : Witness := [(1, 3), (2, 18), (4, 6), (5, 6), (14, 6)]

def sliverD2K1G1C3Soft : Witness := [(1, 3), (2, 18), (4, 6), (5, 6), (14, 6)]

def sliverD2K1G1C4Hard : Witness := [(1, 57), (2, (1548 / 11)), (10, 192), (14, 12), (15, 36)]

def sliverD2K1G1C4Soft : Witness := [(0, (36 / 11)), (2, (2466 / 11)), (9, (99 / 2)), (10, 36), (14, 9)]

def sliverD2K1G1C5Hard : Witness := [(0, (3 / 11)), (1, (47 / 6)), (3, (100 / 3)), (10, (250 / 3)), (15, (25 / 6))]

def sliverD2K1G1C5Soft : Witness := [(0, (36 / 11)), (2, (2466 / 11)), (9, (99 / 2)), (10, 36), (14, 9)]

def sliverD2K1G1C6Hard : Witness := [(0, (3 / 11)), (1, (47 / 6)), (3, (100 / 3)), (10, (250 / 3)), (15, (25 / 6))]

def sliverD2K1G1C6Soft : Witness := [(0, (36 / 11)), (2, (2466 / 11)), (9, (99 / 2)), (10, 36), (14, 9)]

def sliverD2K1G1 : ℕ → Bool → Witness
  | 0, false => sliverD2K1G1C0Hard
  | 0, true => sliverD2K1G1C0Soft
  | 1, false => sliverD2K1G1C0Hard
  | 1, true => sliverD2K1G1C0Soft
  | 2, false => sliverD2K1G1C0Hard
  | 2, true => sliverD2K1G1C0Soft
  | 3, false => sliverD2K1G1C1Hard
  | 3, true => sliverD2K1G1C1Soft
  | 4, false => sliverD2K1G1C1Hard
  | 4, true => sliverD2K1G1C1Soft
  | 5, false => sliverD2K1G1C2Hard
  | 5, true => sliverD2K1G1C2Soft
  | 6, false => sliverD2K1G1C2Hard
  | 6, true => sliverD2K1G1C2Soft
  | 7, false => sliverD2K1G1C3Hard
  | 7, true => sliverD2K1G1C3Soft
  | 8, false => sliverD2K1G1C3Hard
  | 8, true => sliverD2K1G1C3Soft
  | 9, false => sliverD2K1G1C4Hard
  | 9, true => sliverD2K1G1C4Soft
  | 10, false => sliverD2K1G1C4Hard
  | 10, true => sliverD2K1G1C4Soft
  | 11, false => sliverD2K1G1C5Hard
  | 11, true => sliverD2K1G1C5Soft
  | _, _ => []

def sliverD2K1R1 : SliverCut ⟨2, 1, 1⟩ := ⟨sliverD2K1G1, by
  intro q hq soft
  interval_cases q <;> cases soft <;> decide +kernel⟩

def sliverD2K2G2C0Hard : Witness := [(0, (36 / 341)), (2, (2250 / 341)), (4, (126 / 31)), (5, (126 / 31)), (11, (63 / 31))]

def sliverD2K2G2C0Soft : Witness := [(0, (36 / 341)), (2, (2250 / 341)), (4, (126 / 31)), (5, (126 / 31)), (11, (63 / 31))]

def sliverD2K2G2C1Hard : Witness := [(0, (27 / 275)), (2, (2034 / 275)), (4, (126 / 25)), (5, (126 / 25)), (12, (63 / 25))]

def sliverD2K2G2C1Soft : Witness := [(0, (27 / 275)), (2, (2034 / 275)), (4, (126 / 25)), (5, (126 / 25)), (12, (63 / 25))]

def sliverD2K2G2C2Hard : Witness := [(0, (18 / 209)), (2, (1818 / 209)), (4, (126 / 19)), (5, (126 / 19)), (13, (63 / 19))]

def sliverD2K2G2C2Soft : Witness := [(0, (18 / 209)), (2, (1818 / 209)), (4, (126 / 19)), (5, (126 / 19)), (13, (63 / 19))]

def sliverD2K2G2C3Hard : Witness := [(0, (9 / 143)), (2, (1602 / 143)), (4, (126 / 13)), (5, (126 / 13)), (14, (63 / 13))]

def sliverD2K2G2C3Soft : Witness := [(0, (9 / 143)), (2, (1602 / 143)), (4, (126 / 13)), (5, (126 / 13)), (14, (63 / 13))]

def sliverD2K2G2C4Hard : Witness := [(0, (53 / 11)), (1, 312), (3, 375), (10, 3000), (14, 125)]

def sliverD2K2G2C4Soft : Witness := [(0, (59 / 77)), (3, 63), (9, (183 / 7)), (10, (8520 / 7)), (14, (563 / 7))]

def sliverD2K2G2C5Hard : Witness := [(0, (53 / 11)), (1, 312), (3, 375), (10, 3000), (14, 125)]

def sliverD2K2G2C5Soft : Witness := [(0, (59 / 77)), (3, 63), (9, (183 / 7)), (10, (8520 / 7)), (14, (563 / 7))]

def sliverD2K2G2C6Hard : Witness := [(0, (53 / 11)), (1, 312), (3, 375), (10, 3000), (14, 125)]

def sliverD2K2G2C6Soft : Witness := [(0, (59 / 77)), (3, 63), (9, (183 / 7)), (10, (8520 / 7)), (14, (563 / 7))]

def sliverD2K2G2C7Hard : Witness := [(0, (53 / 11)), (1, 312), (3, 375), (10, 3000), (14, 125)]

def sliverD2K2G2C7Soft : Witness := [(0, (59 / 77)), (3, 63), (9, (183 / 7)), (10, (8520 / 7)), (14, (563 / 7))]

def sliverD2K2G2C8Hard : Witness := [(0, (53 / 11)), (1, 312), (3, 375), (10, 3000), (14, 125)]

def sliverD2K2G2C8Soft : Witness := [(0, (59 / 77)), (3, 63), (9, (183 / 7)), (10, (8520 / 7)), (14, (563 / 7))]

def sliverD2K2G2C9Hard : Witness := [(0, (53 / 11)), (1, 312), (3, 375), (10, 3000), (14, 125)]

def sliverD2K2G2C9Soft : Witness := [(0, (59 / 77)), (3, 63), (9, (183 / 7)), (10, (8520 / 7)), (14, (563 / 7))]

def sliverD2K2G2 : ℕ → Bool → Witness
  | 0, false => sliverD2K2G2C0Hard
  | 0, true => sliverD2K2G2C0Soft
  | 1, false => sliverD2K2G2C0Hard
  | 1, true => sliverD2K2G2C0Soft
  | 2, false => sliverD2K2G2C0Hard
  | 2, true => sliverD2K2G2C0Soft
  | 3, false => sliverD2K2G2C0Hard
  | 3, true => sliverD2K2G2C0Soft
  | 4, false => sliverD2K2G2C0Hard
  | 4, true => sliverD2K2G2C0Soft
  | 5, false => sliverD2K2G2C1Hard
  | 5, true => sliverD2K2G2C1Soft
  | 6, false => sliverD2K2G2C2Hard
  | 6, true => sliverD2K2G2C2Soft
  | 7, false => sliverD2K2G2C3Hard
  | 7, true => sliverD2K2G2C3Soft
  | 8, false => sliverD2K2G2C4Hard
  | 8, true => sliverD2K2G2C4Soft
  | 9, false => sliverD2K2G2C5Hard
  | 9, true => sliverD2K2G2C5Soft
  | 10, false => sliverD2K2G2C6Hard
  | 10, true => sliverD2K2G2C6Soft
  | 11, false => sliverD2K2G2C7Hard
  | 11, true => sliverD2K2G2C7Soft
  | _, _ => []

def sliverD2K2R0 : SliverCut ⟨2, 2, 0⟩ := ⟨sliverD2K2G2, by
  intro q hq soft
  interval_cases q <;> cases soft <;> decide +kernel⟩

def sliverD2K2G1C0Hard : Witness := [(0, (36 / 341)), (2, (2250 / 341)), (4, (126 / 31)), (5, (126 / 31)), (11, (63 / 31))]

def sliverD2K2G1C0Soft : Witness := [(0, (36 / 341)), (2, (2250 / 341)), (4, (126 / 31)), (5, (126 / 31)), (11, (63 / 31))]

def sliverD2K2G1C1Hard : Witness := [(0, (18 / 209)), (2, (1818 / 209)), (4, (126 / 19)), (5, (126 / 19)), (12, (63 / 19))]

def sliverD2K2G1C1Soft : Witness := [(0, (18 / 209)), (2, (1818 / 209)), (4, (126 / 19)), (5, (126 / 19)), (12, (63 / 19))]

def sliverD2K2G1C2Hard : Witness := [(2, 18), (4, 18), (5, 18), (13, 9)]

def sliverD2K2G1C2Soft : Witness := [(2, 18), (4, 18), (5, 18), (13, 9)]

def sliverD2K2G1C3Hard : Witness := [(0, (3 / 11)), (1, (73 / 4)), (3, 25), (10, 175), (13, (25 / 4))]

def sliverD2K2G1C3Soft : Witness := [(0, (12 / 11)), (2, 72), (9, (35 / 2)), (10, 84), (13, 7)]

def sliverD2K2G1C4Hard : Witness := [(0, (3 / 11)), (1, (73 / 4)), (3, 25), (10, 175), (13, (25 / 4))]

def sliverD2K2G1C4Soft : Witness := [(0, (12 / 11)), (2, 72), (9, (35 / 2)), (10, 84), (13, 7)]

def sliverD2K2G1C5Hard : Witness := [(0, (3 / 11)), (1, (73 / 4)), (3, 25), (10, 175), (13, (25 / 4))]

def sliverD2K2G1C5Soft : Witness := [(0, (12 / 11)), (2, 72), (9, (35 / 2)), (10, 84), (13, 7)]

def sliverD2K2G1 : ℕ → Bool → Witness
  | 0, false => sliverD2K2G1C0Hard
  | 0, true => sliverD2K2G1C0Soft
  | 1, false => sliverD2K2G1C0Hard
  | 1, true => sliverD2K2G1C0Soft
  | 2, false => sliverD2K2G1C0Hard
  | 2, true => sliverD2K2G1C0Soft
  | 3, false => sliverD2K2G1C0Hard
  | 3, true => sliverD2K2G1C0Soft
  | 4, false => sliverD2K2G1C0Hard
  | 4, true => sliverD2K2G1C0Soft
  | 5, false => sliverD2K2G1C1Hard
  | 5, true => sliverD2K2G1C1Soft
  | 6, false => sliverD2K2G1C1Hard
  | 6, true => sliverD2K2G1C1Soft
  | 7, false => sliverD2K2G1C2Hard
  | 7, true => sliverD2K2G1C2Soft
  | 8, false => sliverD2K2G1C2Hard
  | 8, true => sliverD2K2G1C2Soft
  | 9, false => sliverD2K2G1C3Hard
  | 9, true => sliverD2K2G1C3Soft
  | 10, false => sliverD2K2G1C3Hard
  | 10, true => sliverD2K2G1C3Soft
  | 11, false => sliverD2K2G1C4Hard
  | 11, true => sliverD2K2G1C4Soft
  | _, _ => []

def sliverD2K2R1 : SliverCut ⟨2, 2, 1⟩ := ⟨sliverD2K2G1, by
  intro q hq soft
  interval_cases q <;> cases soft <;> decide +kernel⟩

def sliverD2K3G2C0Hard : Witness := [(0, (64 / 143)), (1, (181 / 13)), (3, (500 / 13)), (5, (500 / 13)), (10, (3000 / 13))]

def sliverD2K3G2C0Soft : Witness := [(0, (144 / 55)), (2, (6984 / 55)), (3, (252 / 5)), (5, (441 / 5)), (10, (1512 / 5))]

def sliverD2K3G2C1Hard : Witness := [(0, (64 / 143)), (1, (181 / 13)), (3, (500 / 13)), (5, (500 / 13)), (10, (3000 / 13))]

def sliverD2K3G2C1Soft : Witness := [(0, (144 / 55)), (2, (6984 / 55)), (3, (252 / 5)), (5, (441 / 5)), (10, (1512 / 5))]

def sliverD2K3G2C2Hard : Witness := [(0, (64 / 143)), (1, (181 / 13)), (3, (500 / 13)), (5, (500 / 13)), (10, (3000 / 13))]

def sliverD2K3G2C2Soft : Witness := [(0, (144 / 55)), (2, (6984 / 55)), (3, (252 / 5)), (5, (441 / 5)), (10, (1512 / 5))]

def sliverD2K3G2C3Hard : Witness := [(0, (64 / 143)), (1, (181 / 13)), (3, (500 / 13)), (5, (500 / 13)), (10, (3000 / 13))]

def sliverD2K3G2C3Soft : Witness := [(0, (144 / 55)), (2, (6984 / 55)), (3, (252 / 5)), (5, (441 / 5)), (10, (1512 / 5))]

def sliverD2K3G2C4Hard : Witness := [(0, (64 / 143)), (1, (181 / 13)), (3, (500 / 13)), (5, (500 / 13)), (10, (3000 / 13))]

def sliverD2K3G2C4Soft : Witness := [(0, (144 / 55)), (2, (6984 / 55)), (3, (252 / 5)), (5, (441 / 5)), (10, (1512 / 5))]

def sliverD2K3G2C5Hard : Witness := [(0, (64 / 143)), (1, (181 / 13)), (3, (500 / 13)), (5, (500 / 13)), (10, (3000 / 13))]

def sliverD2K3G2C5Soft : Witness := [(0, (144 / 55)), (2, (6984 / 55)), (3, (252 / 5)), (5, (441 / 5)), (10, (1512 / 5))]

def sliverD2K3G2C6Hard : Witness := [(0, (64 / 143)), (1, (181 / 13)), (3, (500 / 13)), (5, (500 / 13)), (10, (3000 / 13))]

def sliverD2K3G2C6Soft : Witness := [(0, (144 / 55)), (2, (6984 / 55)), (3, (252 / 5)), (5, (441 / 5)), (10, (1512 / 5))]

def sliverD2K3G2C7Hard : Witness := [(0, (64 / 143)), (1, (181 / 13)), (3, (500 / 13)), (5, (500 / 13)), (10, (3000 / 13))]

def sliverD2K3G2C7Soft : Witness := [(0, (144 / 55)), (2, (6984 / 55)), (3, (252 / 5)), (5, (441 / 5)), (10, (1512 / 5))]

def sliverD2K3G2 : ℕ → Bool → Witness
  | 0, false => sliverD2K3G2C0Hard
  | 0, true => sliverD2K3G2C0Soft
  | 1, false => sliverD2K3G2C0Hard
  | 1, true => sliverD2K3G2C0Soft
  | 2, false => sliverD2K3G2C0Hard
  | 2, true => sliverD2K3G2C0Soft
  | 3, false => sliverD2K3G2C0Hard
  | 3, true => sliverD2K3G2C0Soft
  | 4, false => sliverD2K3G2C0Hard
  | 4, true => sliverD2K3G2C0Soft
  | 5, false => sliverD2K3G2C0Hard
  | 5, true => sliverD2K3G2C0Soft
  | 6, false => sliverD2K3G2C0Hard
  | 6, true => sliverD2K3G2C0Soft
  | 7, false => sliverD2K3G2C1Hard
  | 7, true => sliverD2K3G2C1Soft
  | 8, false => sliverD2K3G2C2Hard
  | 8, true => sliverD2K3G2C2Soft
  | 9, false => sliverD2K3G2C3Hard
  | 9, true => sliverD2K3G2C3Soft
  | 10, false => sliverD2K3G2C4Hard
  | 10, true => sliverD2K3G2C4Soft
  | 11, false => sliverD2K3G2C5Hard
  | 11, true => sliverD2K3G2C5Soft
  | _, _ => []

def sliverD2K3R0 : SliverCut ⟨2, 3, 0⟩ := ⟨sliverD2K3G2, by
  intro q hq soft
  interval_cases q <;> cases soft <;> decide +kernel⟩

def sliverD2K3G1C0Hard : Witness := [(0, (64 / 143)), (1, (181 / 13)), (3, (500 / 13)), (5, (500 / 13)), (10, (3000 / 13))]

def sliverD2K3G1C0Soft : Witness := [(0, (144 / 55)), (2, (6984 / 55)), (3, (252 / 5)), (5, (441 / 5)), (10, (1512 / 5))]

def sliverD2K3G1C1Hard : Witness := [(0, (64 / 143)), (1, (181 / 13)), (3, (500 / 13)), (5, (500 / 13)), (10, (3000 / 13))]

def sliverD2K3G1C1Soft : Witness := [(0, (144 / 55)), (2, (6984 / 55)), (3, (252 / 5)), (5, (441 / 5)), (10, (1512 / 5))]

def sliverD2K3G1C2Hard : Witness := [(0, (64 / 143)), (1, (181 / 13)), (3, (500 / 13)), (5, (500 / 13)), (10, (3000 / 13))]

def sliverD2K3G1C2Soft : Witness := [(0, (144 / 55)), (2, (6984 / 55)), (3, (252 / 5)), (5, (441 / 5)), (10, (1512 / 5))]

def sliverD2K3G1C3Hard : Witness := [(0, (64 / 143)), (1, (181 / 13)), (3, (500 / 13)), (5, (500 / 13)), (10, (3000 / 13))]

def sliverD2K3G1C3Soft : Witness := [(0, (144 / 55)), (2, (6984 / 55)), (3, (252 / 5)), (5, (441 / 5)), (10, (1512 / 5))]

def sliverD2K3G1C4Hard : Witness := [(0, (64 / 143)), (1, (181 / 13)), (3, (500 / 13)), (5, (500 / 13)), (10, (3000 / 13))]

def sliverD2K3G1C4Soft : Witness := [(0, (144 / 55)), (2, (6984 / 55)), (3, (252 / 5)), (5, (441 / 5)), (10, (1512 / 5))]

def sliverD2K3G1 : ℕ → Bool → Witness
  | 0, false => sliverD2K3G1C0Hard
  | 0, true => sliverD2K3G1C0Soft
  | 1, false => sliverD2K3G1C0Hard
  | 1, true => sliverD2K3G1C0Soft
  | 2, false => sliverD2K3G1C0Hard
  | 2, true => sliverD2K3G1C0Soft
  | 3, false => sliverD2K3G1C0Hard
  | 3, true => sliverD2K3G1C0Soft
  | 4, false => sliverD2K3G1C0Hard
  | 4, true => sliverD2K3G1C0Soft
  | 5, false => sliverD2K3G1C0Hard
  | 5, true => sliverD2K3G1C0Soft
  | 6, false => sliverD2K3G1C0Hard
  | 6, true => sliverD2K3G1C0Soft
  | 7, false => sliverD2K3G1C1Hard
  | 7, true => sliverD2K3G1C1Soft
  | 8, false => sliverD2K3G1C1Hard
  | 8, true => sliverD2K3G1C1Soft
  | 9, false => sliverD2K3G1C2Hard
  | 9, true => sliverD2K3G1C2Soft
  | 10, false => sliverD2K3G1C2Hard
  | 10, true => sliverD2K3G1C2Soft
  | 11, false => sliverD2K3G1C3Hard
  | 11, true => sliverD2K3G1C3Soft
  | _, _ => []

def sliverD2K3R1 : SliverCut ⟨2, 3, 1⟩ := ⟨sliverD2K3G1, by
  intro q hq soft
  interval_cases q <;> cases soft <;> decide +kernel⟩

def sliverD3K1G3C0Hard : Witness := [(0, (18 / 517)), (2, (1125 / 517)), (4, (63 / 47)), (5, (63 / 47)), (11, (63 / 47))]

def sliverD3K1G3C0Soft : Witness := [(0, (18 / 517)), (2, (1125 / 517)), (4, (63 / 47)), (5, (63 / 47)), (11, (63 / 47))]

def sliverD3K1G3C1Hard : Witness := [(0, (9 / 451)), (2, (909 / 451)), (4, (63 / 41)), (5, (63 / 41)), (12, (63 / 41))]

def sliverD3K1G3C1Soft : Witness := [(0, (9 / 451)), (2, (909 / 451)), (4, (63 / 41)), (5, (63 / 41)), (12, (63 / 41))]

def sliverD3K1G3C2Hard : Witness := [(2, (9 / 5)), (4, (9 / 5)), (5, (9 / 5)), (13, (9 / 5))]

def sliverD3K1G3C2Soft : Witness := [(2, (9 / 5)), (4, (9 / 5)), (5, (9 / 5)), (13, (9 / 5))]

def sliverD3K1G3C3Hard : Witness := [(1, (3 / 11)), (2, (36 / 11)), (4, (24 / 11)), (5, (24 / 11)), (14, (24 / 11))]

def sliverD3K1G3C3Soft : Witness := [(1, (3 / 11)), (2, (36 / 11)), (4, (24 / 11)), (5, (24 / 11)), (14, (24 / 11))]

def sliverD3K1G3C4Hard : Witness := [(1, (9 / 13)), (2, (72 / 13)), (4, (36 / 13)), (5, (36 / 13)), (15, (36 / 13))]

def sliverD3K1G3C4Soft : Witness := [(1, (9 / 13)), (2, (72 / 13)), (4, (36 / 13)), (5, (36 / 13)), (15, (36 / 13))]

def sliverD3K1G3C5Hard : Witness := [(1, (27 / 19)), (2, (180 / 19)), (4, (72 / 19)), (5, (72 / 19)), (16, (72 / 19))]

def sliverD3K1G3C5Soft : Witness := [(1, (27 / 19)), (2, (180 / 19)), (4, (72 / 19)), (5, (72 / 19)), (16, (72 / 19))]

def sliverD3K1G3C6Hard : Witness := [(1, 3), (2, 18), (4, 6), (5, 6), (17, 6)]

def sliverD3K1G3C6Soft : Witness := [(2, (954 / 55)), (9, (143 / 20)), (10, (258 / 5)), (16, (22 / 5)), (17, (21 / 5))]

def sliverD3K1G3C7Hard : Witness := [(0, (64 / 143)), (1, (306 / 13)), (3, (750 / 13)), (10, (3000 / 13)), (17, (125 / 13))]

def sliverD3K1G3C7Soft : Witness := [(0, (54 / 11)), (2, (7443 / 22)), (4, (21 / 2)), (9, (147 / 2)), (17, (21 / 2))]

def sliverD3K1G3C8Hard : Witness := [(0, (64 / 143)), (1, (306 / 13)), (3, (750 / 13)), (10, (3000 / 13)), (17, (125 / 13))]

def sliverD3K1G3C8Soft : Witness := [(0, (54 / 11)), (2, (7443 / 22)), (4, (21 / 2)), (9, (147 / 2)), (17, (21 / 2))]

def sliverD3K1G3C9Hard : Witness := [(0, (64 / 143)), (1, (306 / 13)), (3, (750 / 13)), (10, (3000 / 13)), (17, (125 / 13))]

def sliverD3K1G3C9Soft : Witness := [(0, (54 / 11)), (2, (7443 / 22)), (4, (21 / 2)), (9, (147 / 2)), (17, (21 / 2))]

def sliverD3K1G3C10Hard : Witness := [(0, (64 / 143)), (1, (306 / 13)), (3, (750 / 13)), (10, (3000 / 13)), (17, (125 / 13))]

def sliverD3K1G3C10Soft : Witness := [(0, (54 / 11)), (2, (7443 / 22)), (4, (21 / 2)), (9, (147 / 2)), (17, (21 / 2))]

def sliverD3K1G3C11Hard : Witness := [(0, (64 / 143)), (1, (306 / 13)), (3, (750 / 13)), (10, (3000 / 13)), (17, (125 / 13))]

def sliverD3K1G3C11Soft : Witness := [(0, (54 / 11)), (2, (7443 / 22)), (4, (21 / 2)), (9, (147 / 2)), (17, (21 / 2))]

def sliverD3K1G3 : ℕ → Bool → Witness
  | 0, false => sliverD3K1G3C0Hard
  | 0, true => sliverD3K1G3C0Soft
  | 1, false => sliverD3K1G3C0Hard
  | 1, true => sliverD3K1G3C0Soft
  | 2, false => sliverD3K1G3C0Hard
  | 2, true => sliverD3K1G3C0Soft
  | 3, false => sliverD3K1G3C1Hard
  | 3, true => sliverD3K1G3C1Soft
  | 4, false => sliverD3K1G3C2Hard
  | 4, true => sliverD3K1G3C2Soft
  | 5, false => sliverD3K1G3C3Hard
  | 5, true => sliverD3K1G3C3Soft
  | 6, false => sliverD3K1G3C4Hard
  | 6, true => sliverD3K1G3C4Soft
  | 7, false => sliverD3K1G3C5Hard
  | 7, true => sliverD3K1G3C5Soft
  | 8, false => sliverD3K1G3C6Hard
  | 8, true => sliverD3K1G3C6Soft
  | 9, false => sliverD3K1G3C7Hard
  | 9, true => sliverD3K1G3C7Soft
  | 10, false => sliverD3K1G3C8Hard
  | 10, true => sliverD3K1G3C8Soft
  | 11, false => sliverD3K1G3C9Hard
  | 11, true => sliverD3K1G3C9Soft
  | _, _ => []

def sliverD3K1R0 : SliverCut ⟨3, 1, 0⟩ := ⟨sliverD3K1G3, by
  intro q hq soft
  interval_cases q <;> cases soft <;> decide +kernel⟩

def sliverD3K1G1C0Hard : Witness := [(0, (9 / 451)), (2, (909 / 451)), (4, (63 / 41)), (5, (63 / 41)), (11, (63 / 41))]

def sliverD3K1G1C0Soft : Witness := [(0, (9 / 451)), (2, (909 / 451)), (4, (63 / 41)), (5, (63 / 41)), (11, (63 / 41))]

def sliverD3K1G1C1Hard : Witness := [(1, (9 / 13)), (2, (72 / 13)), (4, (36 / 13)), (5, (36 / 13)), (12, (36 / 13))]

def sliverD3K1G1C1Soft : Witness := [(1, (9 / 13)), (2, (72 / 13)), (4, (36 / 13)), (5, (36 / 13)), (12, (36 / 13))]

def sliverD3K1G1C2Hard : Witness := [(1, 9), (2, (252 / 5)), (4, (72 / 5)), (5, (72 / 5)), (13, (72 / 5))]

def sliverD3K1G1C2Soft : Witness := [(1, 9), (2, (252 / 5)), (4, (72 / 5)), (5, (72 / 5)), (13, (72 / 5))]

def sliverD3K1G1C3Hard : Witness := [(0, (288 / 1331)), (1, (1377 / 121)), (3, (3500 / 121)), (10, (13500 / 121)), (13, (500 / 121))]

def sliverD3K1G1C3Soft : Witness := [(0, (31 / 22)), (2, (2151 / 22)), (9, (175 / 8)), (10, 21), (13, (7 / 2))]

def sliverD3K1G1C4Hard : Witness := [(0, (288 / 1331)), (1, (1377 / 121)), (3, (3500 / 121)), (10, (13500 / 121)), (13, (500 / 121))]

def sliverD3K1G1C4Soft : Witness := [(0, (31 / 22)), (2, (2151 / 22)), (9, (175 / 8)), (10, 21), (13, (7 / 2))]

def sliverD3K1G1 : ℕ → Bool → Witness
  | 0, false => sliverD3K1G1C0Hard
  | 0, true => sliverD3K1G1C0Soft
  | 1, false => sliverD3K1G1C0Hard
  | 1, true => sliverD3K1G1C0Soft
  | 2, false => sliverD3K1G1C0Hard
  | 2, true => sliverD3K1G1C0Soft
  | 3, false => sliverD3K1G1C0Hard
  | 3, true => sliverD3K1G1C0Soft
  | 4, false => sliverD3K1G1C1Hard
  | 4, true => sliverD3K1G1C1Soft
  | 5, false => sliverD3K1G1C1Hard
  | 5, true => sliverD3K1G1C1Soft
  | 6, false => sliverD3K1G1C1Hard
  | 6, true => sliverD3K1G1C1Soft
  | 7, false => sliverD3K1G1C2Hard
  | 7, true => sliverD3K1G1C2Soft
  | 8, false => sliverD3K1G1C2Hard
  | 8, true => sliverD3K1G1C2Soft
  | 9, false => sliverD3K1G1C2Hard
  | 9, true => sliverD3K1G1C2Soft
  | 10, false => sliverD3K1G1C3Hard
  | 10, true => sliverD3K1G1C3Soft
  | 11, false => sliverD3K1G1C3Hard
  | 11, true => sliverD3K1G1C3Soft
  | _, _ => []

def sliverD3K1R1 : SliverCut ⟨3, 1, 1⟩ := ⟨sliverD3K1G1, by
  intro q hq soft
  interval_cases q <;> cases soft <;> decide +kernel⟩

def sliverD3K1R2 : SliverCut ⟨3, 1, 2⟩ := ⟨sliverD3K1G1, by
  intro q hq soft
  interval_cases q <;> cases soft <;> decide +kernel⟩

def sliverD3K2G3C0Hard : Witness := [(0, (64 / 143)), (1, (181 / 13)), (3, (500 / 13)), (5, (500 / 13)), (10, (3000 / 13))]

def sliverD3K2G3C0Soft : Witness := [(0, (144 / 55)), (2, (6984 / 55)), (3, (252 / 5)), (5, (441 / 5)), (10, (1512 / 5))]

def sliverD3K2G3C1Hard : Witness := [(0, (64 / 143)), (1, (181 / 13)), (3, (500 / 13)), (5, (500 / 13)), (10, (3000 / 13))]

def sliverD3K2G3C1Soft : Witness := [(0, (144 / 55)), (2, (6984 / 55)), (3, (252 / 5)), (5, (441 / 5)), (10, (1512 / 5))]

def sliverD3K2G3C2Hard : Witness := [(0, (64 / 143)), (1, (181 / 13)), (3, (500 / 13)), (5, (500 / 13)), (10, (3000 / 13))]

def sliverD3K2G3C2Soft : Witness := [(0, (144 / 55)), (2, (6984 / 55)), (3, (252 / 5)), (5, (441 / 5)), (10, (1512 / 5))]

def sliverD3K2G3C3Hard : Witness := [(0, (64 / 143)), (1, (181 / 13)), (3, (500 / 13)), (5, (500 / 13)), (10, (3000 / 13))]

def sliverD3K2G3C3Soft : Witness := [(0, (144 / 55)), (2, (6984 / 55)), (3, (252 / 5)), (5, (441 / 5)), (10, (1512 / 5))]

def sliverD3K2G3C4Hard : Witness := [(0, (64 / 143)), (1, (181 / 13)), (3, (500 / 13)), (5, (500 / 13)), (10, (3000 / 13))]

def sliverD3K2G3C4Soft : Witness := [(0, (144 / 55)), (2, (6984 / 55)), (3, (252 / 5)), (5, (441 / 5)), (10, (1512 / 5))]

def sliverD3K2G3C5Hard : Witness := [(0, (64 / 143)), (1, (181 / 13)), (3, (500 / 13)), (5, (500 / 13)), (10, (3000 / 13))]

def sliverD3K2G3C5Soft : Witness := [(0, (144 / 55)), (2, (6984 / 55)), (3, (252 / 5)), (5, (441 / 5)), (10, (1512 / 5))]

def sliverD3K2G3C6Hard : Witness := [(0, (64 / 143)), (1, (181 / 13)), (3, (500 / 13)), (5, (500 / 13)), (10, (3000 / 13))]

def sliverD3K2G3C6Soft : Witness := [(0, (144 / 55)), (2, (6984 / 55)), (3, (252 / 5)), (5, (441 / 5)), (10, (1512 / 5))]

def sliverD3K2G3C7Hard : Witness := [(0, (64 / 143)), (1, (181 / 13)), (3, (500 / 13)), (5, (500 / 13)), (10, (3000 / 13))]

def sliverD3K2G3C7Soft : Witness := [(0, (144 / 55)), (2, (6984 / 55)), (3, (252 / 5)), (5, (441 / 5)), (10, (1512 / 5))]

def sliverD3K2G3C8Hard : Witness := [(0, (64 / 143)), (1, (181 / 13)), (3, (500 / 13)), (5, (500 / 13)), (10, (3000 / 13))]

def sliverD3K2G3C8Soft : Witness := [(0, (144 / 55)), (2, (6984 / 55)), (3, (252 / 5)), (5, (441 / 5)), (10, (1512 / 5))]

def sliverD3K2G3C9Hard : Witness := [(0, (64 / 143)), (1, (181 / 13)), (3, (500 / 13)), (5, (500 / 13)), (10, (3000 / 13))]

def sliverD3K2G3C9Soft : Witness := [(0, (144 / 55)), (2, (6984 / 55)), (3, (252 / 5)), (5, (441 / 5)), (10, (1512 / 5))]

def sliverD3K2G3 : ℕ → Bool → Witness
  | 0, false => sliverD3K2G3C0Hard
  | 0, true => sliverD3K2G3C0Soft
  | 1, false => sliverD3K2G3C0Hard
  | 1, true => sliverD3K2G3C0Soft
  | 2, false => sliverD3K2G3C0Hard
  | 2, true => sliverD3K2G3C0Soft
  | 3, false => sliverD3K2G3C0Hard
  | 3, true => sliverD3K2G3C0Soft
  | 4, false => sliverD3K2G3C0Hard
  | 4, true => sliverD3K2G3C0Soft
  | 5, false => sliverD3K2G3C1Hard
  | 5, true => sliverD3K2G3C1Soft
  | 6, false => sliverD3K2G3C2Hard
  | 6, true => sliverD3K2G3C2Soft
  | 7, false => sliverD3K2G3C3Hard
  | 7, true => sliverD3K2G3C3Soft
  | 8, false => sliverD3K2G3C4Hard
  | 8, true => sliverD3K2G3C4Soft
  | 9, false => sliverD3K2G3C5Hard
  | 9, true => sliverD3K2G3C5Soft
  | 10, false => sliverD3K2G3C6Hard
  | 10, true => sliverD3K2G3C6Soft
  | 11, false => sliverD3K2G3C7Hard
  | 11, true => sliverD3K2G3C7Soft
  | _, _ => []

def sliverD3K2R0 : SliverCut ⟨3, 2, 0⟩ := ⟨sliverD3K2G3, by
  intro q hq soft
  interval_cases q <;> cases soft <;> decide +kernel⟩

def sliverD3K2G1C0Hard : Witness := [(0, (64 / 143)), (1, (181 / 13)), (3, (500 / 13)), (5, (500 / 13)), (10, (3000 / 13))]

def sliverD3K2G1C0Soft : Witness := [(0, (144 / 55)), (2, (6984 / 55)), (3, (252 / 5)), (5, (441 / 5)), (10, (1512 / 5))]

def sliverD3K2G1C1Hard : Witness := [(0, (64 / 143)), (1, (181 / 13)), (3, (500 / 13)), (5, (500 / 13)), (10, (3000 / 13))]

def sliverD3K2G1C1Soft : Witness := [(0, (144 / 55)), (2, (6984 / 55)), (3, (252 / 5)), (5, (441 / 5)), (10, (1512 / 5))]

def sliverD3K2G1C2Hard : Witness := [(0, (64 / 143)), (1, (181 / 13)), (3, (500 / 13)), (5, (500 / 13)), (10, (3000 / 13))]

def sliverD3K2G1C2Soft : Witness := [(0, (144 / 55)), (2, (6984 / 55)), (3, (252 / 5)), (5, (441 / 5)), (10, (1512 / 5))]

def sliverD3K2G1C3Hard : Witness := [(0, (64 / 143)), (1, (181 / 13)), (3, (500 / 13)), (5, (500 / 13)), (10, (3000 / 13))]

def sliverD3K2G1C3Soft : Witness := [(0, (144 / 55)), (2, (6984 / 55)), (3, (252 / 5)), (5, (441 / 5)), (10, (1512 / 5))]

def sliverD3K2G1 : ℕ → Bool → Witness
  | 0, false => sliverD3K2G1C0Hard
  | 0, true => sliverD3K2G1C0Soft
  | 1, false => sliverD3K2G1C0Hard
  | 1, true => sliverD3K2G1C0Soft
  | 2, false => sliverD3K2G1C0Hard
  | 2, true => sliverD3K2G1C0Soft
  | 3, false => sliverD3K2G1C0Hard
  | 3, true => sliverD3K2G1C0Soft
  | 4, false => sliverD3K2G1C0Hard
  | 4, true => sliverD3K2G1C0Soft
  | 5, false => sliverD3K2G1C0Hard
  | 5, true => sliverD3K2G1C0Soft
  | 6, false => sliverD3K2G1C0Hard
  | 6, true => sliverD3K2G1C0Soft
  | 7, false => sliverD3K2G1C1Hard
  | 7, true => sliverD3K2G1C1Soft
  | 8, false => sliverD3K2G1C1Hard
  | 8, true => sliverD3K2G1C1Soft
  | 9, false => sliverD3K2G1C1Hard
  | 9, true => sliverD3K2G1C1Soft
  | 10, false => sliverD3K2G1C2Hard
  | 10, true => sliverD3K2G1C2Soft
  | 11, false => sliverD3K2G1C2Hard
  | 11, true => sliverD3K2G1C2Soft
  | _, _ => []

def sliverD3K2R1 : SliverCut ⟨3, 2, 1⟩ := ⟨sliverD3K2G1, by
  intro q hq soft
  interval_cases q <;> cases soft <;> decide +kernel⟩

def sliverD3K2R2 : SliverCut ⟨3, 2, 2⟩ := ⟨sliverD3K2G1, by
  intro q hq soft
  interval_cases q <;> cases soft <;> decide +kernel⟩

def sliverD4K1G4C0Hard : Witness := [(0, (18 / 517)), (2, (1125 / 517)), (4, (63 / 47)), (5, (63 / 47)), (11, (63 / 47))]

def sliverD4K1G4C0Soft : Witness := [(0, (18 / 517)), (2, (1125 / 517)), (4, (63 / 47)), (5, (63 / 47)), (11, (63 / 47))]

def sliverD4K1G4C1Hard : Witness := [(0, (9 / 451)), (2, (909 / 451)), (4, (63 / 41)), (5, (63 / 41)), (12, (63 / 41))]

def sliverD4K1G4C1Soft : Witness := [(0, (9 / 451)), (2, (909 / 451)), (4, (63 / 41)), (5, (63 / 41)), (12, (63 / 41))]

def sliverD4K1G4C2Hard : Witness := [(2, (9 / 5)), (4, (9 / 5)), (5, (9 / 5)), (13, (9 / 5))]

def sliverD4K1G4C2Soft : Witness := [(2, (9 / 5)), (4, (9 / 5)), (5, (9 / 5)), (13, (9 / 5))]

def sliverD4K1G4C3Hard : Witness := [(1, (3 / 11)), (2, (36 / 11)), (4, (24 / 11)), (5, (24 / 11)), (14, (24 / 11))]

def sliverD4K1G4C3Soft : Witness := [(1, (3 / 11)), (2, (36 / 11)), (4, (24 / 11)), (5, (24 / 11)), (14, (24 / 11))]

def sliverD4K1G4C4Hard : Witness := [(1, (9 / 13)), (2, (72 / 13)), (4, (36 / 13)), (5, (36 / 13)), (15, (36 / 13))]

def sliverD4K1G4C4Soft : Witness := [(1, (9 / 13)), (2, (72 / 13)), (4, (36 / 13)), (5, (36 / 13)), (15, (36 / 13))]

def sliverD4K1G4C5Hard : Witness := [(1, (27 / 19)), (2, (180 / 19)), (4, (72 / 19)), (5, (72 / 19)), (16, (72 / 19))]

def sliverD4K1G4C5Soft : Witness := [(1, (27 / 19)), (2, (180 / 19)), (4, (72 / 19)), (5, (72 / 19)), (16, (72 / 19))]

def sliverD4K1G4C6Hard : Witness := [(0, (49 / 88)), (1, (371 / 8)), (3, (625 / 8)), (10, (875 / 2)), (16, (125 / 8))]

def sliverD4K1G4C6Soft : Witness := [(0, (171 / 22)), (2, (1089 / 2)), (9, 126), (10, 252), (16, (63 / 2))]

def sliverD4K1G4C7Hard : Witness := [(0, (49 / 88)), (1, (371 / 8)), (3, (625 / 8)), (10, (875 / 2)), (16, (125 / 8))]

def sliverD4K1G4C7Soft : Witness := [(0, (171 / 22)), (2, (1089 / 2)), (9, 126), (10, 252), (16, (63 / 2))]

def sliverD4K1G4C8Hard : Witness := [(0, (49 / 88)), (1, (371 / 8)), (3, (625 / 8)), (10, (875 / 2)), (16, (125 / 8))]

def sliverD4K1G4C8Soft : Witness := [(0, (171 / 22)), (2, (1089 / 2)), (9, 126), (10, 252), (16, (63 / 2))]

def sliverD4K1G4C9Hard : Witness := [(0, (49 / 88)), (1, (371 / 8)), (3, (625 / 8)), (10, (875 / 2)), (16, (125 / 8))]

def sliverD4K1G4C9Soft : Witness := [(0, (171 / 22)), (2, (1089 / 2)), (9, 126), (10, 252), (16, (63 / 2))]

def sliverD4K1G4C10Hard : Witness := [(0, (49 / 88)), (1, (371 / 8)), (3, (625 / 8)), (10, (875 / 2)), (16, (125 / 8))]

def sliverD4K1G4C10Soft : Witness := [(0, (171 / 22)), (2, (1089 / 2)), (9, 126), (10, 252), (16, (63 / 2))]

def sliverD4K1G4C11Hard : Witness := [(0, (49 / 88)), (1, (371 / 8)), (3, (625 / 8)), (10, (875 / 2)), (16, (125 / 8))]

def sliverD4K1G4C11Soft : Witness := [(0, (171 / 22)), (2, (1089 / 2)), (9, 126), (10, 252), (16, (63 / 2))]

def sliverD4K1G4 : ℕ → Bool → Witness
  | 0, false => sliverD4K1G4C0Hard
  | 0, true => sliverD4K1G4C0Soft
  | 1, false => sliverD4K1G4C0Hard
  | 1, true => sliverD4K1G4C0Soft
  | 2, false => sliverD4K1G4C0Hard
  | 2, true => sliverD4K1G4C0Soft
  | 3, false => sliverD4K1G4C1Hard
  | 3, true => sliverD4K1G4C1Soft
  | 4, false => sliverD4K1G4C2Hard
  | 4, true => sliverD4K1G4C2Soft
  | 5, false => sliverD4K1G4C3Hard
  | 5, true => sliverD4K1G4C3Soft
  | 6, false => sliverD4K1G4C4Hard
  | 6, true => sliverD4K1G4C4Soft
  | 7, false => sliverD4K1G4C5Hard
  | 7, true => sliverD4K1G4C5Soft
  | 8, false => sliverD4K1G4C6Hard
  | 8, true => sliverD4K1G4C6Soft
  | 9, false => sliverD4K1G4C7Hard
  | 9, true => sliverD4K1G4C7Soft
  | 10, false => sliverD4K1G4C8Hard
  | 10, true => sliverD4K1G4C8Soft
  | 11, false => sliverD4K1G4C9Hard
  | 11, true => sliverD4K1G4C9Soft
  | _, _ => []

def sliverD4K1R0 : SliverCut ⟨4, 1, 0⟩ := ⟨sliverD4K1G4, by
  intro q hq soft
  interval_cases q <;> cases soft <;> decide +kernel⟩

def sliverD4K1G1C0Hard : Witness := [(2, (9 / 5)), (4, (9 / 5)), (5, (9 / 5)), (11, (9 / 5))]

def sliverD4K1G1C0Soft : Witness := [(2, (9 / 5)), (4, (9 / 5)), (5, (9 / 5)), (11, (9 / 5))]

def sliverD4K1G1C1Hard : Witness := [(1, 3), (2, 18), (4, 6), (5, 6), (12, 6)]

def sliverD4K1G1C1Soft : Witness := [(1, 3), (2, 18), (4, 6), (5, 6), (12, 6)]

def sliverD4K1G1C2Hard : Witness := [(0, (56 / 297)), (1, (424 / 27)), (3, (250 / 9)), (10, (4000 / 27)), (12, (125 / 27))]

def sliverD4K1G1C2Soft : Witness := [(0, (216 / 121)), (2, (15138 / 121)), (9, (315 / 11)), (10, (504 / 11)), (12, (63 / 11))]

def sliverD4K1G1C3Hard : Witness := [(0, (56 / 297)), (1, (424 / 27)), (3, (250 / 9)), (10, (4000 / 27)), (12, (125 / 27))]

def sliverD4K1G1C3Soft : Witness := [(0, (216 / 121)), (2, (15138 / 121)), (9, (315 / 11)), (10, (504 / 11)), (12, (63 / 11))]

def sliverD4K1G1 : ℕ → Bool → Witness
  | 0, false => sliverD4K1G1C0Hard
  | 0, true => sliverD4K1G1C0Soft
  | 1, false => sliverD4K1G1C0Hard
  | 1, true => sliverD4K1G1C0Soft
  | 2, false => sliverD4K1G1C0Hard
  | 2, true => sliverD4K1G1C0Soft
  | 3, false => sliverD4K1G1C0Hard
  | 3, true => sliverD4K1G1C0Soft
  | 4, false => sliverD4K1G1C0Hard
  | 4, true => sliverD4K1G1C0Soft
  | 5, false => sliverD4K1G1C1Hard
  | 5, true => sliverD4K1G1C1Soft
  | 6, false => sliverD4K1G1C1Hard
  | 6, true => sliverD4K1G1C1Soft
  | 7, false => sliverD4K1G1C1Hard
  | 7, true => sliverD4K1G1C1Soft
  | 8, false => sliverD4K1G1C1Hard
  | 8, true => sliverD4K1G1C1Soft
  | 9, false => sliverD4K1G1C2Hard
  | 9, true => sliverD4K1G1C2Soft
  | 10, false => sliverD4K1G1C2Hard
  | 10, true => sliverD4K1G1C2Soft
  | 11, false => sliverD4K1G1C2Hard
  | 11, true => sliverD4K1G1C2Soft
  | _, _ => []

def sliverD4K1R1 : SliverCut ⟨4, 1, 1⟩ := ⟨sliverD4K1G1, by
  intro q hq soft
  interval_cases q <;> cases soft <;> decide +kernel⟩

def sliverD4K1G2C0Hard : Witness := [(0, (18 / 517)), (2, (1125 / 517)), (4, (63 / 47)), (5, (63 / 47)), (11, (63 / 47))]

def sliverD4K1G2C0Soft : Witness := [(0, (18 / 517)), (2, (1125 / 517)), (4, (63 / 47)), (5, (63 / 47)), (11, (63 / 47))]

def sliverD4K1G2C1Hard : Witness := [(2, (9 / 5)), (4, (9 / 5)), (5, (9 / 5)), (12, (9 / 5))]

def sliverD4K1G2C1Soft : Witness := [(2, (9 / 5)), (4, (9 / 5)), (5, (9 / 5)), (12, (9 / 5))]

def sliverD4K1G2C2Hard : Witness := [(1, (9 / 13)), (2, (72 / 13)), (4, (36 / 13)), (5, (36 / 13)), (13, (36 / 13))]

def sliverD4K1G2C2Soft : Witness := [(1, (9 / 13)), (2, (72 / 13)), (4, (36 / 13)), (5, (36 / 13)), (13, (36 / 13))]

def sliverD4K1G2C3Hard : Witness := [(1, 3), (2, 18), (4, 6), (5, 6), (14, 6)]

def sliverD4K1G2C3Soft : Witness := [(1, 3), (2, 18), (4, 6), (5, 6), (14, 6)]

def sliverD4K1G2C4Hard : Witness := [(0, (56 / 297)), (1, (424 / 27)), (3, (250 / 9)), (10, (4000 / 27)), (14, (125 / 27))]

def sliverD4K1G2C4Soft : Witness := [(0, (216 / 121)), (2, (15138 / 121)), (9, (315 / 11)), (10, (504 / 11)), (14, (63 / 11))]

def sliverD4K1G2C5Hard : Witness := [(0, (56 / 297)), (1, (424 / 27)), (3, (250 / 9)), (10, (4000 / 27)), (14, (125 / 27))]

def sliverD4K1G2C5Soft : Witness := [(0, (216 / 121)), (2, (15138 / 121)), (9, (315 / 11)), (10, (504 / 11)), (14, (63 / 11))]

def sliverD4K1G2C6Hard : Witness := [(0, (56 / 297)), (1, (424 / 27)), (3, (250 / 9)), (10, (4000 / 27)), (14, (125 / 27))]

def sliverD4K1G2C6Soft : Witness := [(0, (216 / 121)), (2, (15138 / 121)), (9, (315 / 11)), (10, (504 / 11)), (14, (63 / 11))]

def sliverD4K1G2 : ℕ → Bool → Witness
  | 0, false => sliverD4K1G2C0Hard
  | 0, true => sliverD4K1G2C0Soft
  | 1, false => sliverD4K1G2C0Hard
  | 1, true => sliverD4K1G2C0Soft
  | 2, false => sliverD4K1G2C0Hard
  | 2, true => sliverD4K1G2C0Soft
  | 3, false => sliverD4K1G2C1Hard
  | 3, true => sliverD4K1G2C1Soft
  | 4, false => sliverD4K1G2C1Hard
  | 4, true => sliverD4K1G2C1Soft
  | 5, false => sliverD4K1G2C2Hard
  | 5, true => sliverD4K1G2C2Soft
  | 6, false => sliverD4K1G2C2Hard
  | 6, true => sliverD4K1G2C2Soft
  | 7, false => sliverD4K1G2C3Hard
  | 7, true => sliverD4K1G2C3Soft
  | 8, false => sliverD4K1G2C3Hard
  | 8, true => sliverD4K1G2C3Soft
  | 9, false => sliverD4K1G2C4Hard
  | 9, true => sliverD4K1G2C4Soft
  | 10, false => sliverD4K1G2C4Hard
  | 10, true => sliverD4K1G2C4Soft
  | 11, false => sliverD4K1G2C5Hard
  | 11, true => sliverD4K1G2C5Soft
  | _, _ => []

def sliverD4K1R2 : SliverCut ⟨4, 1, 2⟩ := ⟨sliverD4K1G2, by
  intro q hq soft
  interval_cases q <;> cases soft <;> decide +kernel⟩

def sliverD4K1R3 : SliverCut ⟨4, 1, 3⟩ := ⟨sliverD4K1G1, by
  intro q hq soft
  interval_cases q <;> cases soft <;> decide +kernel⟩

def sliverD5K1G5C0Hard : Witness := [(0, (34 / 33)), (1, (61 / 3)), (3, (250 / 3)), (5, (250 / 3)), (10, (1250 / 3))]

def sliverD5K1G5C0Soft : Witness := [(0, (96 / 11)), (2, (4572 / 11)), (3, 168), (5, 273), (10, 840)]

def sliverD5K1G5C1Hard : Witness := [(0, (34 / 33)), (1, (61 / 3)), (3, (250 / 3)), (5, (250 / 3)), (10, (1250 / 3))]

def sliverD5K1G5C1Soft : Witness := [(0, (96 / 11)), (2, (4572 / 11)), (3, 168), (5, 273), (10, 840)]

def sliverD5K1G5C2Hard : Witness := [(0, (34 / 33)), (1, (61 / 3)), (3, (250 / 3)), (5, (250 / 3)), (10, (1250 / 3))]

def sliverD5K1G5C2Soft : Witness := [(0, (96 / 11)), (2, (4572 / 11)), (3, 168), (5, 273), (10, 840)]

def sliverD5K1G5C3Hard : Witness := [(0, (34 / 33)), (1, (61 / 3)), (3, (250 / 3)), (5, (250 / 3)), (10, (1250 / 3))]

def sliverD5K1G5C3Soft : Witness := [(0, (96 / 11)), (2, (4572 / 11)), (3, 168), (5, 273), (10, 840)]

def sliverD5K1G5C4Hard : Witness := [(0, (34 / 33)), (1, (61 / 3)), (3, (250 / 3)), (5, (250 / 3)), (10, (1250 / 3))]

def sliverD5K1G5C4Soft : Witness := [(0, (96 / 11)), (2, (4572 / 11)), (3, 168), (5, 273), (10, 840)]

def sliverD5K1G5C5Hard : Witness := [(0, (34 / 33)), (1, (61 / 3)), (3, (250 / 3)), (5, (250 / 3)), (10, (1250 / 3))]

def sliverD5K1G5C5Soft : Witness := [(0, (96 / 11)), (2, (4572 / 11)), (3, 168), (5, 273), (10, 840)]

def sliverD5K1G5C6Hard : Witness := [(0, (34 / 33)), (1, (61 / 3)), (3, (250 / 3)), (5, (250 / 3)), (10, (1250 / 3))]

def sliverD5K1G5C6Soft : Witness := [(0, (96 / 11)), (2, (4572 / 11)), (3, 168), (5, 273), (10, 840)]

def sliverD5K1G5C7Hard : Witness := [(0, (34 / 33)), (1, (61 / 3)), (3, (250 / 3)), (5, (250 / 3)), (10, (1250 / 3))]

def sliverD5K1G5C7Soft : Witness := [(0, (96 / 11)), (2, (4572 / 11)), (3, 168), (5, 273), (10, 840)]

def sliverD5K1G5C8Hard : Witness := [(0, (34 / 33)), (1, (61 / 3)), (3, (250 / 3)), (5, (250 / 3)), (10, (1250 / 3))]

def sliverD5K1G5C8Soft : Witness := [(0, (96 / 11)), (2, (4572 / 11)), (3, 168), (5, 273), (10, 840)]

def sliverD5K1G5C9Hard : Witness := [(0, (34 / 33)), (1, (61 / 3)), (3, (250 / 3)), (5, (250 / 3)), (10, (1250 / 3))]

def sliverD5K1G5C9Soft : Witness := [(0, (96 / 11)), (2, (4572 / 11)), (3, 168), (5, 273), (10, 840)]

def sliverD5K1G5C10Hard : Witness := [(0, (34 / 33)), (1, (61 / 3)), (3, (250 / 3)), (5, (250 / 3)), (10, (1250 / 3))]

def sliverD5K1G5C10Soft : Witness := [(0, (96 / 11)), (2, (4572 / 11)), (3, 168), (5, 273), (10, 840)]

def sliverD5K1G5C11Hard : Witness := [(0, (34 / 33)), (1, (61 / 3)), (3, (250 / 3)), (5, (250 / 3)), (10, (1250 / 3))]

def sliverD5K1G5C11Soft : Witness := [(0, (96 / 11)), (2, (4572 / 11)), (3, 168), (5, 273), (10, 840)]

def sliverD5K1G5 : ℕ → Bool → Witness
  | 0, false => sliverD5K1G5C0Hard
  | 0, true => sliverD5K1G5C0Soft
  | 1, false => sliverD5K1G5C0Hard
  | 1, true => sliverD5K1G5C0Soft
  | 2, false => sliverD5K1G5C0Hard
  | 2, true => sliverD5K1G5C0Soft
  | 3, false => sliverD5K1G5C1Hard
  | 3, true => sliverD5K1G5C1Soft
  | 4, false => sliverD5K1G5C2Hard
  | 4, true => sliverD5K1G5C2Soft
  | 5, false => sliverD5K1G5C3Hard
  | 5, true => sliverD5K1G5C3Soft
  | 6, false => sliverD5K1G5C4Hard
  | 6, true => sliverD5K1G5C4Soft
  | 7, false => sliverD5K1G5C5Hard
  | 7, true => sliverD5K1G5C5Soft
  | 8, false => sliverD5K1G5C6Hard
  | 8, true => sliverD5K1G5C6Soft
  | 9, false => sliverD5K1G5C7Hard
  | 9, true => sliverD5K1G5C7Soft
  | 10, false => sliverD5K1G5C8Hard
  | 10, true => sliverD5K1G5C8Soft
  | 11, false => sliverD5K1G5C9Hard
  | 11, true => sliverD5K1G5C9Soft
  | _, _ => []

def sliverD5K1R0 : SliverCut ⟨5, 1, 0⟩ := ⟨sliverD5K1G5, by
  intro q hq soft
  interval_cases q <;> cases soft <;> decide +kernel⟩

def sliverD5K1G1C0Hard : Witness := [(0, (34 / 33)), (1, (61 / 3)), (3, (250 / 3)), (5, (250 / 3)), (10, (1250 / 3))]

def sliverD5K1G1C0Soft : Witness := [(0, (96 / 11)), (2, (4572 / 11)), (3, 168), (5, 273), (10, 840)]

def sliverD5K1G1C1Hard : Witness := [(0, (34 / 33)), (1, (61 / 3)), (3, (250 / 3)), (5, (250 / 3)), (10, (1250 / 3))]

def sliverD5K1G1C1Soft : Witness := [(0, (96 / 11)), (2, (4572 / 11)), (3, 168), (5, 273), (10, 840)]

def sliverD5K1G1C2Hard : Witness := [(0, (34 / 33)), (1, (61 / 3)), (3, (250 / 3)), (5, (250 / 3)), (10, (1250 / 3))]

def sliverD5K1G1C2Soft : Witness := [(0, (96 / 11)), (2, (4572 / 11)), (3, 168), (5, 273), (10, 840)]

def sliverD5K1G1 : ℕ → Bool → Witness
  | 0, false => sliverD5K1G1C0Hard
  | 0, true => sliverD5K1G1C0Soft
  | 1, false => sliverD5K1G1C0Hard
  | 1, true => sliverD5K1G1C0Soft
  | 2, false => sliverD5K1G1C0Hard
  | 2, true => sliverD5K1G1C0Soft
  | 3, false => sliverD5K1G1C0Hard
  | 3, true => sliverD5K1G1C0Soft
  | 4, false => sliverD5K1G1C0Hard
  | 4, true => sliverD5K1G1C0Soft
  | 5, false => sliverD5K1G1C0Hard
  | 5, true => sliverD5K1G1C0Soft
  | 6, false => sliverD5K1G1C1Hard
  | 6, true => sliverD5K1G1C1Soft
  | 7, false => sliverD5K1G1C1Hard
  | 7, true => sliverD5K1G1C1Soft
  | 8, false => sliverD5K1G1C1Hard
  | 8, true => sliverD5K1G1C1Soft
  | 9, false => sliverD5K1G1C1Hard
  | 9, true => sliverD5K1G1C1Soft
  | 10, false => sliverD5K1G1C1Hard
  | 10, true => sliverD5K1G1C1Soft
  | 11, false => sliverD5K1G1C2Hard
  | 11, true => sliverD5K1G1C2Soft
  | _, _ => []

def sliverD5K1R1 : SliverCut ⟨5, 1, 1⟩ := ⟨sliverD5K1G1, by
  intro q hq soft
  interval_cases q <;> cases soft <;> decide +kernel⟩

def sliverD5K1R2 : SliverCut ⟨5, 1, 2⟩ := ⟨sliverD5K1G1, by
  intro q hq soft
  interval_cases q <;> cases soft <;> decide +kernel⟩

def sliverD5K1R3 : SliverCut ⟨5, 1, 3⟩ := ⟨sliverD5K1G1, by
  intro q hq soft
  interval_cases q <;> cases soft <;> decide +kernel⟩

def sliverD5K1R4 : SliverCut ⟨5, 1, 4⟩ := ⟨sliverD5K1G1, by
  intro q hq soft
  interval_cases q <;> cases soft <;> decide +kernel⟩

def sliverD6K1G6C0Hard : Witness := [(0, (64 / 143)), (1, (181 / 13)), (3, (500 / 13)), (5, (500 / 13)), (10, (3000 / 13))]

def sliverD6K1G6C0Soft : Witness := [(0, (144 / 55)), (2, (6984 / 55)), (3, (252 / 5)), (5, (441 / 5)), (10, (1512 / 5))]

def sliverD6K1G6C1Hard : Witness := [(0, (64 / 143)), (1, (181 / 13)), (3, (500 / 13)), (5, (500 / 13)), (10, (3000 / 13))]

def sliverD6K1G6C1Soft : Witness := [(0, (144 / 55)), (2, (6984 / 55)), (3, (252 / 5)), (5, (441 / 5)), (10, (1512 / 5))]

def sliverD6K1G6C2Hard : Witness := [(0, (64 / 143)), (1, (181 / 13)), (3, (500 / 13)), (5, (500 / 13)), (10, (3000 / 13))]

def sliverD6K1G6C2Soft : Witness := [(0, (144 / 55)), (2, (6984 / 55)), (3, (252 / 5)), (5, (441 / 5)), (10, (1512 / 5))]

def sliverD6K1G6C3Hard : Witness := [(0, (64 / 143)), (1, (181 / 13)), (3, (500 / 13)), (5, (500 / 13)), (10, (3000 / 13))]

def sliverD6K1G6C3Soft : Witness := [(0, (144 / 55)), (2, (6984 / 55)), (3, (252 / 5)), (5, (441 / 5)), (10, (1512 / 5))]

def sliverD6K1G6C4Hard : Witness := [(0, (64 / 143)), (1, (181 / 13)), (3, (500 / 13)), (5, (500 / 13)), (10, (3000 / 13))]

def sliverD6K1G6C4Soft : Witness := [(0, (144 / 55)), (2, (6984 / 55)), (3, (252 / 5)), (5, (441 / 5)), (10, (1512 / 5))]

def sliverD6K1G6C5Hard : Witness := [(0, (64 / 143)), (1, (181 / 13)), (3, (500 / 13)), (5, (500 / 13)), (10, (3000 / 13))]

def sliverD6K1G6C5Soft : Witness := [(0, (144 / 55)), (2, (6984 / 55)), (3, (252 / 5)), (5, (441 / 5)), (10, (1512 / 5))]

def sliverD6K1G6C6Hard : Witness := [(0, (64 / 143)), (1, (181 / 13)), (3, (500 / 13)), (5, (500 / 13)), (10, (3000 / 13))]

def sliverD6K1G6C6Soft : Witness := [(0, (144 / 55)), (2, (6984 / 55)), (3, (252 / 5)), (5, (441 / 5)), (10, (1512 / 5))]

def sliverD6K1G6C7Hard : Witness := [(0, (64 / 143)), (1, (181 / 13)), (3, (500 / 13)), (5, (500 / 13)), (10, (3000 / 13))]

def sliverD6K1G6C7Soft : Witness := [(0, (144 / 55)), (2, (6984 / 55)), (3, (252 / 5)), (5, (441 / 5)), (10, (1512 / 5))]

def sliverD6K1G6C8Hard : Witness := [(0, (64 / 143)), (1, (181 / 13)), (3, (500 / 13)), (5, (500 / 13)), (10, (3000 / 13))]

def sliverD6K1G6C8Soft : Witness := [(0, (144 / 55)), (2, (6984 / 55)), (3, (252 / 5)), (5, (441 / 5)), (10, (1512 / 5))]

def sliverD6K1G6C9Hard : Witness := [(0, (64 / 143)), (1, (181 / 13)), (3, (500 / 13)), (5, (500 / 13)), (10, (3000 / 13))]

def sliverD6K1G6C9Soft : Witness := [(0, (144 / 55)), (2, (6984 / 55)), (3, (252 / 5)), (5, (441 / 5)), (10, (1512 / 5))]

def sliverD6K1G6C10Hard : Witness := [(0, (64 / 143)), (1, (181 / 13)), (3, (500 / 13)), (5, (500 / 13)), (10, (3000 / 13))]

def sliverD6K1G6C10Soft : Witness := [(0, (144 / 55)), (2, (6984 / 55)), (3, (252 / 5)), (5, (441 / 5)), (10, (1512 / 5))]

def sliverD6K1G6C11Hard : Witness := [(0, (64 / 143)), (1, (181 / 13)), (3, (500 / 13)), (5, (500 / 13)), (10, (3000 / 13))]

def sliverD6K1G6C11Soft : Witness := [(0, (144 / 55)), (2, (6984 / 55)), (3, (252 / 5)), (5, (441 / 5)), (10, (1512 / 5))]

def sliverD6K1G6 : ℕ → Bool → Witness
  | 0, false => sliverD6K1G6C0Hard
  | 0, true => sliverD6K1G6C0Soft
  | 1, false => sliverD6K1G6C0Hard
  | 1, true => sliverD6K1G6C0Soft
  | 2, false => sliverD6K1G6C0Hard
  | 2, true => sliverD6K1G6C0Soft
  | 3, false => sliverD6K1G6C1Hard
  | 3, true => sliverD6K1G6C1Soft
  | 4, false => sliverD6K1G6C2Hard
  | 4, true => sliverD6K1G6C2Soft
  | 5, false => sliverD6K1G6C3Hard
  | 5, true => sliverD6K1G6C3Soft
  | 6, false => sliverD6K1G6C4Hard
  | 6, true => sliverD6K1G6C4Soft
  | 7, false => sliverD6K1G6C5Hard
  | 7, true => sliverD6K1G6C5Soft
  | 8, false => sliverD6K1G6C6Hard
  | 8, true => sliverD6K1G6C6Soft
  | 9, false => sliverD6K1G6C7Hard
  | 9, true => sliverD6K1G6C7Soft
  | 10, false => sliverD6K1G6C8Hard
  | 10, true => sliverD6K1G6C8Soft
  | 11, false => sliverD6K1G6C9Hard
  | 11, true => sliverD6K1G6C9Soft
  | _, _ => []

def sliverD6K1R0 : SliverCut ⟨6, 1, 0⟩ := ⟨sliverD6K1G6, by
  intro q hq soft
  interval_cases q <;> cases soft <;> decide +kernel⟩

def sliverD6K1G1C0Hard : Witness := [(0, (64 / 143)), (1, (181 / 13)), (3, (500 / 13)), (5, (500 / 13)), (10, (3000 / 13))]

def sliverD6K1G1C0Soft : Witness := [(0, (144 / 55)), (2, (6984 / 55)), (3, (252 / 5)), (5, (441 / 5)), (10, (1512 / 5))]

def sliverD6K1G1C1Hard : Witness := [(0, (64 / 143)), (1, (181 / 13)), (3, (500 / 13)), (5, (500 / 13)), (10, (3000 / 13))]

def sliverD6K1G1C1Soft : Witness := [(0, (144 / 55)), (2, (6984 / 55)), (3, (252 / 5)), (5, (441 / 5)), (10, (1512 / 5))]

def sliverD6K1G1C2Hard : Witness := [(0, (64 / 143)), (1, (181 / 13)), (3, (500 / 13)), (5, (500 / 13)), (10, (3000 / 13))]

def sliverD6K1G1C2Soft : Witness := [(0, (144 / 55)), (2, (6984 / 55)), (3, (252 / 5)), (5, (441 / 5)), (10, (1512 / 5))]

def sliverD6K1G1 : ℕ → Bool → Witness
  | 0, false => sliverD6K1G1C0Hard
  | 0, true => sliverD6K1G1C0Soft
  | 1, false => sliverD6K1G1C0Hard
  | 1, true => sliverD6K1G1C0Soft
  | 2, false => sliverD6K1G1C0Hard
  | 2, true => sliverD6K1G1C0Soft
  | 3, false => sliverD6K1G1C0Hard
  | 3, true => sliverD6K1G1C0Soft
  | 4, false => sliverD6K1G1C0Hard
  | 4, true => sliverD6K1G1C0Soft
  | 5, false => sliverD6K1G1C0Hard
  | 5, true => sliverD6K1G1C0Soft
  | 6, false => sliverD6K1G1C0Hard
  | 6, true => sliverD6K1G1C0Soft
  | 7, false => sliverD6K1G1C1Hard
  | 7, true => sliverD6K1G1C1Soft
  | 8, false => sliverD6K1G1C1Hard
  | 8, true => sliverD6K1G1C1Soft
  | 9, false => sliverD6K1G1C1Hard
  | 9, true => sliverD6K1G1C1Soft
  | 10, false => sliverD6K1G1C1Hard
  | 10, true => sliverD6K1G1C1Soft
  | 11, false => sliverD6K1G1C1Hard
  | 11, true => sliverD6K1G1C1Soft
  | _, _ => []

def sliverD6K1R1 : SliverCut ⟨6, 1, 1⟩ := ⟨sliverD6K1G1, by
  intro q hq soft
  interval_cases q <;> cases soft <;> decide +kernel⟩

def sliverD6K1G2C0Hard : Witness := [(0, (64 / 143)), (1, (181 / 13)), (3, (500 / 13)), (5, (500 / 13)), (10, (3000 / 13))]

def sliverD6K1G2C0Soft : Witness := [(0, (144 / 55)), (2, (6984 / 55)), (3, (252 / 5)), (5, (441 / 5)), (10, (1512 / 5))]

def sliverD6K1G2C1Hard : Witness := [(0, (64 / 143)), (1, (181 / 13)), (3, (500 / 13)), (5, (500 / 13)), (10, (3000 / 13))]

def sliverD6K1G2C1Soft : Witness := [(0, (144 / 55)), (2, (6984 / 55)), (3, (252 / 5)), (5, (441 / 5)), (10, (1512 / 5))]

def sliverD6K1G2C2Hard : Witness := [(0, (64 / 143)), (1, (181 / 13)), (3, (500 / 13)), (5, (500 / 13)), (10, (3000 / 13))]

def sliverD6K1G2C2Soft : Witness := [(0, (144 / 55)), (2, (6984 / 55)), (3, (252 / 5)), (5, (441 / 5)), (10, (1512 / 5))]

def sliverD6K1G2C3Hard : Witness := [(0, (64 / 143)), (1, (181 / 13)), (3, (500 / 13)), (5, (500 / 13)), (10, (3000 / 13))]

def sliverD6K1G2C3Soft : Witness := [(0, (144 / 55)), (2, (6984 / 55)), (3, (252 / 5)), (5, (441 / 5)), (10, (1512 / 5))]

def sliverD6K1G2C4Hard : Witness := [(0, (64 / 143)), (1, (181 / 13)), (3, (500 / 13)), (5, (500 / 13)), (10, (3000 / 13))]

def sliverD6K1G2C4Soft : Witness := [(0, (144 / 55)), (2, (6984 / 55)), (3, (252 / 5)), (5, (441 / 5)), (10, (1512 / 5))]

def sliverD6K1G2 : ℕ → Bool → Witness
  | 0, false => sliverD6K1G2C0Hard
  | 0, true => sliverD6K1G2C0Soft
  | 1, false => sliverD6K1G2C0Hard
  | 1, true => sliverD6K1G2C0Soft
  | 2, false => sliverD6K1G2C0Hard
  | 2, true => sliverD6K1G2C0Soft
  | 3, false => sliverD6K1G2C0Hard
  | 3, true => sliverD6K1G2C0Soft
  | 4, false => sliverD6K1G2C1Hard
  | 4, true => sliverD6K1G2C1Soft
  | 5, false => sliverD6K1G2C1Hard
  | 5, true => sliverD6K1G2C1Soft
  | 6, false => sliverD6K1G2C1Hard
  | 6, true => sliverD6K1G2C1Soft
  | 7, false => sliverD6K1G2C2Hard
  | 7, true => sliverD6K1G2C2Soft
  | 8, false => sliverD6K1G2C2Hard
  | 8, true => sliverD6K1G2C2Soft
  | 9, false => sliverD6K1G2C2Hard
  | 9, true => sliverD6K1G2C2Soft
  | 10, false => sliverD6K1G2C3Hard
  | 10, true => sliverD6K1G2C3Soft
  | 11, false => sliverD6K1G2C3Hard
  | 11, true => sliverD6K1G2C3Soft
  | _, _ => []

def sliverD6K1R2 : SliverCut ⟨6, 1, 2⟩ := ⟨sliverD6K1G2, by
  intro q hq soft
  interval_cases q <;> cases soft <;> decide +kernel⟩

def sliverD6K1G3C0Hard : Witness := [(0, (64 / 143)), (1, (181 / 13)), (3, (500 / 13)), (5, (500 / 13)), (10, (3000 / 13))]

def sliverD6K1G3C0Soft : Witness := [(0, (144 / 55)), (2, (6984 / 55)), (3, (252 / 5)), (5, (441 / 5)), (10, (1512 / 5))]

def sliverD6K1G3C1Hard : Witness := [(0, (64 / 143)), (1, (181 / 13)), (3, (500 / 13)), (5, (500 / 13)), (10, (3000 / 13))]

def sliverD6K1G3C1Soft : Witness := [(0, (144 / 55)), (2, (6984 / 55)), (3, (252 / 5)), (5, (441 / 5)), (10, (1512 / 5))]

def sliverD6K1G3C2Hard : Witness := [(0, (64 / 143)), (1, (181 / 13)), (3, (500 / 13)), (5, (500 / 13)), (10, (3000 / 13))]

def sliverD6K1G3C2Soft : Witness := [(0, (144 / 55)), (2, (6984 / 55)), (3, (252 / 5)), (5, (441 / 5)), (10, (1512 / 5))]

def sliverD6K1G3C3Hard : Witness := [(0, (64 / 143)), (1, (181 / 13)), (3, (500 / 13)), (5, (500 / 13)), (10, (3000 / 13))]

def sliverD6K1G3C3Soft : Witness := [(0, (144 / 55)), (2, (6984 / 55)), (3, (252 / 5)), (5, (441 / 5)), (10, (1512 / 5))]

def sliverD6K1G3C4Hard : Witness := [(0, (64 / 143)), (1, (181 / 13)), (3, (500 / 13)), (5, (500 / 13)), (10, (3000 / 13))]

def sliverD6K1G3C4Soft : Witness := [(0, (144 / 55)), (2, (6984 / 55)), (3, (252 / 5)), (5, (441 / 5)), (10, (1512 / 5))]

def sliverD6K1G3C5Hard : Witness := [(0, (64 / 143)), (1, (181 / 13)), (3, (500 / 13)), (5, (500 / 13)), (10, (3000 / 13))]

def sliverD6K1G3C5Soft : Witness := [(0, (144 / 55)), (2, (6984 / 55)), (3, (252 / 5)), (5, (441 / 5)), (10, (1512 / 5))]

def sliverD6K1G3C6Hard : Witness := [(0, (64 / 143)), (1, (181 / 13)), (3, (500 / 13)), (5, (500 / 13)), (10, (3000 / 13))]

def sliverD6K1G3C6Soft : Witness := [(0, (144 / 55)), (2, (6984 / 55)), (3, (252 / 5)), (5, (441 / 5)), (10, (1512 / 5))]

def sliverD6K1G3 : ℕ → Bool → Witness
  | 0, false => sliverD6K1G3C0Hard
  | 0, true => sliverD6K1G3C0Soft
  | 1, false => sliverD6K1G3C0Hard
  | 1, true => sliverD6K1G3C0Soft
  | 2, false => sliverD6K1G3C0Hard
  | 2, true => sliverD6K1G3C0Soft
  | 3, false => sliverD6K1G3C1Hard
  | 3, true => sliverD6K1G3C1Soft
  | 4, false => sliverD6K1G3C1Hard
  | 4, true => sliverD6K1G3C1Soft
  | 5, false => sliverD6K1G3C2Hard
  | 5, true => sliverD6K1G3C2Soft
  | 6, false => sliverD6K1G3C2Hard
  | 6, true => sliverD6K1G3C2Soft
  | 7, false => sliverD6K1G3C3Hard
  | 7, true => sliverD6K1G3C3Soft
  | 8, false => sliverD6K1G3C3Hard
  | 8, true => sliverD6K1G3C3Soft
  | 9, false => sliverD6K1G3C4Hard
  | 9, true => sliverD6K1G3C4Soft
  | 10, false => sliverD6K1G3C4Hard
  | 10, true => sliverD6K1G3C4Soft
  | 11, false => sliverD6K1G3C5Hard
  | 11, true => sliverD6K1G3C5Soft
  | _, _ => []

def sliverD6K1R3 : SliverCut ⟨6, 1, 3⟩ := ⟨sliverD6K1G3, by
  intro q hq soft
  interval_cases q <;> cases soft <;> decide +kernel⟩

def sliverD6K1R4 : SliverCut ⟨6, 1, 4⟩ := ⟨sliverD6K1G2, by
  intro q hq soft
  interval_cases q <;> cases soft <;> decide +kernel⟩

def sliverD6K1R5 : SliverCut ⟨6, 1, 5⟩ := ⟨sliverD6K1G1, by
  intro q hq soft
  interval_cases q <;> cases soft <;> decide +kernel⟩

def sliverD7K1G7C0Hard : Witness := [(0, (3 / 11)), (1, 12), (3, 25), (5, 25), (10, 175)]

def sliverD7K1G7C0Soft : Witness := [(0, (288 / 187)), (2, (14220 / 187)), (3, (504 / 17)), (5, (945 / 17)), (10, (3528 / 17))]

def sliverD7K1G7C1Hard : Witness := [(0, (3 / 11)), (1, 12), (3, 25), (5, 25), (10, 175)]

def sliverD7K1G7C1Soft : Witness := [(0, (288 / 187)), (2, (14220 / 187)), (3, (504 / 17)), (5, (945 / 17)), (10, (3528 / 17))]

def sliverD7K1G7C2Hard : Witness := [(0, (3 / 11)), (1, 12), (3, 25), (5, 25), (10, 175)]

def sliverD7K1G7C2Soft : Witness := [(0, (288 / 187)), (2, (14220 / 187)), (3, (504 / 17)), (5, (945 / 17)), (10, (3528 / 17))]

def sliverD7K1G7C3Hard : Witness := [(0, (3 / 11)), (1, 12), (3, 25), (5, 25), (10, 175)]

def sliverD7K1G7C3Soft : Witness := [(0, (288 / 187)), (2, (14220 / 187)), (3, (504 / 17)), (5, (945 / 17)), (10, (3528 / 17))]

def sliverD7K1G7C4Hard : Witness := [(0, (3 / 11)), (1, 12), (3, 25), (5, 25), (10, 175)]

def sliverD7K1G7C4Soft : Witness := [(0, (288 / 187)), (2, (14220 / 187)), (3, (504 / 17)), (5, (945 / 17)), (10, (3528 / 17))]

def sliverD7K1G7C5Hard : Witness := [(0, (3 / 11)), (1, 12), (3, 25), (5, 25), (10, 175)]

def sliverD7K1G7C5Soft : Witness := [(0, (288 / 187)), (2, (14220 / 187)), (3, (504 / 17)), (5, (945 / 17)), (10, (3528 / 17))]

def sliverD7K1G7C6Hard : Witness := [(0, (3 / 11)), (1, 12), (3, 25), (5, 25), (10, 175)]

def sliverD7K1G7C6Soft : Witness := [(0, (288 / 187)), (2, (14220 / 187)), (3, (504 / 17)), (5, (945 / 17)), (10, (3528 / 17))]

def sliverD7K1G7C7Hard : Witness := [(0, (3 / 11)), (1, 12), (3, 25), (5, 25), (10, 175)]

def sliverD7K1G7C7Soft : Witness := [(0, (288 / 187)), (2, (14220 / 187)), (3, (504 / 17)), (5, (945 / 17)), (10, (3528 / 17))]

def sliverD7K1G7C8Hard : Witness := [(0, (3 / 11)), (1, 12), (3, 25), (5, 25), (10, 175)]

def sliverD7K1G7C8Soft : Witness := [(0, (288 / 187)), (2, (14220 / 187)), (3, (504 / 17)), (5, (945 / 17)), (10, (3528 / 17))]

def sliverD7K1G7C9Hard : Witness := [(0, (3 / 11)), (1, 12), (3, 25), (5, 25), (10, 175)]

def sliverD7K1G7C9Soft : Witness := [(0, (288 / 187)), (2, (14220 / 187)), (3, (504 / 17)), (5, (945 / 17)), (10, (3528 / 17))]

def sliverD7K1G7C10Hard : Witness := [(0, (3 / 11)), (1, 12), (3, 25), (5, 25), (10, 175)]

def sliverD7K1G7C10Soft : Witness := [(0, (288 / 187)), (2, (14220 / 187)), (3, (504 / 17)), (5, (945 / 17)), (10, (3528 / 17))]

def sliverD7K1G7C11Hard : Witness := [(0, (3 / 11)), (1, 12), (3, 25), (5, 25), (10, 175)]

def sliverD7K1G7C11Soft : Witness := [(0, (288 / 187)), (2, (14220 / 187)), (3, (504 / 17)), (5, (945 / 17)), (10, (3528 / 17))]

def sliverD7K1G7 : ℕ → Bool → Witness
  | 0, false => sliverD7K1G7C0Hard
  | 0, true => sliverD7K1G7C0Soft
  | 1, false => sliverD7K1G7C0Hard
  | 1, true => sliverD7K1G7C0Soft
  | 2, false => sliverD7K1G7C0Hard
  | 2, true => sliverD7K1G7C0Soft
  | 3, false => sliverD7K1G7C1Hard
  | 3, true => sliverD7K1G7C1Soft
  | 4, false => sliverD7K1G7C2Hard
  | 4, true => sliverD7K1G7C2Soft
  | 5, false => sliverD7K1G7C3Hard
  | 5, true => sliverD7K1G7C3Soft
  | 6, false => sliverD7K1G7C4Hard
  | 6, true => sliverD7K1G7C4Soft
  | 7, false => sliverD7K1G7C5Hard
  | 7, true => sliverD7K1G7C5Soft
  | 8, false => sliverD7K1G7C6Hard
  | 8, true => sliverD7K1G7C6Soft
  | 9, false => sliverD7K1G7C7Hard
  | 9, true => sliverD7K1G7C7Soft
  | 10, false => sliverD7K1G7C8Hard
  | 10, true => sliverD7K1G7C8Soft
  | 11, false => sliverD7K1G7C9Hard
  | 11, true => sliverD7K1G7C9Soft
  | _, _ => []

def sliverD7K1R0 : SliverCut ⟨7, 1, 0⟩ := ⟨sliverD7K1G7, by
  intro q hq soft
  interval_cases q <;> cases soft <;> decide +kernel⟩

def sliverD7K1G1C0Hard : Witness := [(0, (3 / 11)), (1, 12), (3, 25), (5, 25), (10, 175)]

def sliverD7K1G1C0Soft : Witness := [(0, (288 / 187)), (2, (14220 / 187)), (3, (504 / 17)), (5, (945 / 17)), (10, (3528 / 17))]

def sliverD7K1G1C1Hard : Witness := [(0, (3 / 11)), (1, 12), (3, 25), (5, 25), (10, 175)]

def sliverD7K1G1C1Soft : Witness := [(0, (288 / 187)), (2, (14220 / 187)), (3, (504 / 17)), (5, (945 / 17)), (10, (3528 / 17))]

def sliverD7K1G1 : ℕ → Bool → Witness
  | 0, false => sliverD7K1G1C0Hard
  | 0, true => sliverD7K1G1C0Soft
  | 1, false => sliverD7K1G1C0Hard
  | 1, true => sliverD7K1G1C0Soft
  | 2, false => sliverD7K1G1C0Hard
  | 2, true => sliverD7K1G1C0Soft
  | 3, false => sliverD7K1G1C0Hard
  | 3, true => sliverD7K1G1C0Soft
  | 4, false => sliverD7K1G1C0Hard
  | 4, true => sliverD7K1G1C0Soft
  | 5, false => sliverD7K1G1C0Hard
  | 5, true => sliverD7K1G1C0Soft
  | 6, false => sliverD7K1G1C0Hard
  | 6, true => sliverD7K1G1C0Soft
  | 7, false => sliverD7K1G1C0Hard
  | 7, true => sliverD7K1G1C0Soft
  | 8, false => sliverD7K1G1C1Hard
  | 8, true => sliverD7K1G1C1Soft
  | 9, false => sliverD7K1G1C1Hard
  | 9, true => sliverD7K1G1C1Soft
  | 10, false => sliverD7K1G1C1Hard
  | 10, true => sliverD7K1G1C1Soft
  | 11, false => sliverD7K1G1C1Hard
  | 11, true => sliverD7K1G1C1Soft
  | _, _ => []

def sliverD7K1R1 : SliverCut ⟨7, 1, 1⟩ := ⟨sliverD7K1G1, by
  intro q hq soft
  interval_cases q <;> cases soft <;> decide +kernel⟩

def sliverD7K1R2 : SliverCut ⟨7, 1, 2⟩ := ⟨sliverD7K1G1, by
  intro q hq soft
  interval_cases q <;> cases soft <;> decide +kernel⟩

def sliverD7K1R3 : SliverCut ⟨7, 1, 3⟩ := ⟨sliverD7K1G1, by
  intro q hq soft
  interval_cases q <;> cases soft <;> decide +kernel⟩

def sliverD7K1R4 : SliverCut ⟨7, 1, 4⟩ := ⟨sliverD7K1G1, by
  intro q hq soft
  interval_cases q <;> cases soft <;> decide +kernel⟩

def sliverD7K1R5 : SliverCut ⟨7, 1, 5⟩ := ⟨sliverD7K1G1, by
  intro q hq soft
  interval_cases q <;> cases soft <;> decide +kernel⟩

def sliverD7K1R6 : SliverCut ⟨7, 1, 6⟩ := ⟨sliverD7K1G1, by
  intro q hq soft
  interval_cases q <;> cases soft <;> decide +kernel⟩

def sliverCutAt : (ty : X7Type) → Option (SliverCut ty)
  | ⟨1, 1, 0⟩ => some sliverD1K1R0
  | ⟨1, 2, 0⟩ => some sliverD1K2R0
  | ⟨1, 3, 0⟩ => some sliverD1K3R0
  | ⟨1, 4, 0⟩ => some sliverD1K4R0
  | ⟨1, 5, 0⟩ => some sliverD1K5R0
  | ⟨1, 6, 0⟩ => some sliverD1K6R0
  | ⟨1, 7, 0⟩ => some sliverD1K7R0
  | ⟨2, 1, 0⟩ => some sliverD2K1R0
  | ⟨2, 1, 1⟩ => some sliverD2K1R1
  | ⟨2, 2, 0⟩ => some sliverD2K2R0
  | ⟨2, 2, 1⟩ => some sliverD2K2R1
  | ⟨2, 3, 0⟩ => some sliverD2K3R0
  | ⟨2, 3, 1⟩ => some sliverD2K3R1
  | ⟨3, 1, 0⟩ => some sliverD3K1R0
  | ⟨3, 1, 1⟩ => some sliverD3K1R1
  | ⟨3, 1, 2⟩ => some sliverD3K1R2
  | ⟨3, 2, 0⟩ => some sliverD3K2R0
  | ⟨3, 2, 1⟩ => some sliverD3K2R1
  | ⟨3, 2, 2⟩ => some sliverD3K2R2
  | ⟨4, 1, 0⟩ => some sliverD4K1R0
  | ⟨4, 1, 1⟩ => some sliverD4K1R1
  | ⟨4, 1, 2⟩ => some sliverD4K1R2
  | ⟨4, 1, 3⟩ => some sliverD4K1R3
  | ⟨5, 1, 0⟩ => some sliverD5K1R0
  | ⟨5, 1, 1⟩ => some sliverD5K1R1
  | ⟨5, 1, 2⟩ => some sliverD5K1R2
  | ⟨5, 1, 3⟩ => some sliverD5K1R3
  | ⟨5, 1, 4⟩ => some sliverD5K1R4
  | ⟨6, 1, 0⟩ => some sliverD6K1R0
  | ⟨6, 1, 1⟩ => some sliverD6K1R1
  | ⟨6, 1, 2⟩ => some sliverD6K1R2
  | ⟨6, 1, 3⟩ => some sliverD6K1R3
  | ⟨6, 1, 4⟩ => some sliverD6K1R4
  | ⟨6, 1, 5⟩ => some sliverD6K1R5
  | ⟨7, 1, 0⟩ => some sliverD7K1R0
  | ⟨7, 1, 1⟩ => some sliverD7K1R1
  | ⟨7, 1, 2⟩ => some sliverD7K1R2
  | ⟨7, 1, 3⟩ => some sliverD7K1R3
  | ⟨7, 1, 4⟩ => some sliverD7K1R4
  | ⟨7, 1, 5⟩ => some sliverD7K1R5
  | ⟨7, 1, 6⟩ => some sliverD7K1R6
  | _ => none

theorem sliverCutAt_exists {ty : X7Type} (h : ty ∈ sliverTypes) : ∃ cut, sliverCutAt ty = some cut := by
  simp only [sliverTypes, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩

end Erdos361.Certificates.Row24Signed
