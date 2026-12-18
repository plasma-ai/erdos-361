module

public import Erdos361.Certificates.Row24Signed.X7Checker
import Mathlib.Tactic.IntervalCases

/-! # Donor cuts for the lower packing reduction -/

@[expose] public section

namespace Erdos361.Certificates.Row24Signed

def x7Reduce0Cell : Cell := ⟨(61 / 140), (13187 / 30240), (18 / 77), (-24 / 77), (-3463769 / 11000000), (32697 / 34375), 0⟩

def x7Reduce0D1K2G1C0 : X7Evidence := .floor [(1, (6480 / 17053)), (2, 1), (4, (51503 / 119371)), (6, (62413 / 119371)), (10, (5455 / 238742))]

def x7Reduce0D1K2G1C1 : X7Evidence := .floor [(0, (41147 / 231)), (1, (13752 / 77)), (2, (5 / 6)), (6, (2 / 3)), (11, (1 / 6))]

def x7Reduce0D1K2G1C2 : X7Evidence := .floor [(0, (30791 / 231)), (1, (936 / 7)), (2, (2 / 3)), (6, (2 / 3)), (12, (1 / 6))]

def x7Reduce0D1K2G1C3 : X7Evidence := .floor [(0, (20435 / 231)), (1, (6840 / 77)), (2, (1 / 2)), (6, (2 / 3)), (13, (1 / 6))]

def x7Reduce0D1K2G1C4 : X7Evidence := .floor [(0, (10079 / 231)), (1, (3384 / 77)), (2, (1 / 3)), (6, (2 / 3)), (14, (1 / 6))]

def x7Reduce0D1K2G1C5 : X7Evidence := .floor [(1, (828075 / 1120273)), (3, (24156250 / 19248327)), (5, (1391114 / 19248327)), (14, (3555833 / 38496654)), (15, (708565 / 6416109))]

def x7Reduce0D1K2G1C6 : X7Evidence := .floor [(0, (391735 / 9904873)), (3, (2750000 / 6303101)), (4, (1946899 / 6303101)), (14, (121707 / 12606202)), (15, (48671 / 900443))]

def x7Reduce0D1K2G1C7 : X7Evidence := .floor [(0, (391735 / 9904873)), (3, (2750000 / 6303101)), (4, (1946899 / 6303101)), (14, (121707 / 12606202)), (15, (48671 / 900443))]

def x7Reduce0D1K2G1 : ℕ → X7Evidence
  | 0 => x7Reduce0D1K2G1C0
  | 1 => x7Reduce0D1K2G1C0
  | 2 => x7Reduce0D1K2G1C0
  | 3 => x7Reduce0D1K2G1C0
  | 4 => x7Reduce0D1K2G1C0
  | 5 => x7Reduce0D1K2G1C1
  | 6 => x7Reduce0D1K2G1C2
  | 7 => x7Reduce0D1K2G1C3
  | 8 => x7Reduce0D1K2G1C4
  | 9 => x7Reduce0D1K2G1C5
  | 10 => x7Reduce0D1K2G1C6
  | 11 => x7Reduce0D1K2G1C7
  | _ => .floor []

def x7Reduce0D1K5G1C0 : X7Evidence := .floor [(0, (105833 / 343750)), (1, (83727 / 343750)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce0D1K5G1C1 : X7Evidence := .floor [(0, (105833 / 343750)), (1, (83727 / 343750)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce0D1K5G1 : ℕ → X7Evidence
  | 0 => x7Reduce0D1K5G1C0
  | 1 => x7Reduce0D1K5G1C0
  | 2 => x7Reduce0D1K5G1C0
  | 3 => x7Reduce0D1K5G1C0
  | 4 => x7Reduce0D1K5G1C0
  | 5 => x7Reduce0D1K5G1C0
  | 6 => x7Reduce0D1K5G1C0
  | 7 => x7Reduce0D1K5G1C0
  | 8 => x7Reduce0D1K5G1C0
  | 9 => x7Reduce0D1K5G1C0
  | 10 => x7Reduce0D1K5G1C0
  | 11 => x7Reduce0D1K5G1C1
  | _ => .floor []

def x7Reduce0D2K1G2C0 : X7Evidence := .floor [(0, (7243 / 14)), (1, (39852 / 77)), (2, (1 / 2)), (6, (1 / 2)), (10, (1 / 4))]

def x7Reduce0D2K1G2C1 : X7Evidence := .floor [(0, (69317 / 154)), (1, (34668 / 77)), (2, (1 / 4)), (6, (1 / 2)), (11, (1 / 4))]

def x7Reduce0D2K1G2C2 : X7Evidence := .floor [(0, (8423 / 22)), (1, (4212 / 11)), (6, (1 / 2)), (12, (1 / 4))]

def x7Reduce0D2K1G2C3 : X7Evidence := .floor [(0, (5399 / 22)), (1, (2700 / 11)), (4, (1 / 10)), (6, (1 / 2)), (13, (1 / 5))]

def x7Reduce0D2K1G2C4 : X7Evidence := .floor [(0, (3383 / 22)), (1, (1692 / 11)), (4, (1 / 6)), (6, (1 / 2)), (14, (1 / 6))]

def x7Reduce0D2K1G2C5 : X7Evidence := .floor [(0, (1943 / 22)), (1, (972 / 11)), (4, (3 / 14)), (6, (1 / 2)), (15, (1 / 7))]

def x7Reduce0D2K1G2C6 : X7Evidence := .floor [(0, (863 / 22)), (1, (432 / 11)), (4, (1 / 4)), (6, (1 / 2)), (16, (1 / 8))]

def x7Reduce0D2K1G2C7 : X7Evidence := .floor [(1, (507685 / 1109603)), (3, (2031250 / 2118333)), (4, (41641655 / 152519976)), (16, (1 / 16)), (17, (1944167 / 38129994))]

def x7Reduce0D2K1G2C8 : X7Evidence := .floor [(1, (1447 / 68750)), (3, (1 / 2)), (4, (72819167 / 189000000)), (16, (680833 / 42000000)), (17, (1944167 / 47250000))]

def x7Reduce0D2K1G2C9 : X7Evidence := .floor [(1, (1447 / 68750)), (3, (1 / 2)), (4, (72819167 / 189000000)), (16, (680833 / 42000000)), (17, (1944167 / 47250000))]

def x7Reduce0D2K1G2 : ℕ → X7Evidence
  | 0 => x7Reduce0D2K1G2C0
  | 1 => x7Reduce0D2K1G2C0
  | 2 => x7Reduce0D2K1G2C0
  | 3 => x7Reduce0D2K1G2C1
  | 4 => x7Reduce0D2K1G2C2
  | 5 => x7Reduce0D2K1G2C3
  | 6 => x7Reduce0D2K1G2C4
  | 7 => x7Reduce0D2K1G2C5
  | 8 => x7Reduce0D2K1G2C6
  | 9 => x7Reduce0D2K1G2C7
  | 10 => x7Reduce0D2K1G2C8
  | 11 => x7Reduce0D2K1G2C9
  | _ => .floor []

def x7Reduce0D2K1G1C0 : X7Evidence := .floor [(0, (7243 / 14)), (1, (39852 / 77)), (2, (1 / 2)), (6, (1 / 2)), (10, (1 / 4))]

def x7Reduce0D2K1G1C1 : X7Evidence := .floor [(0, (8423 / 22)), (1, (4212 / 11)), (6, (1 / 2)), (11, (1 / 4))]

def x7Reduce0D2K1G1C2 : X7Evidence := .floor [(0, (3383 / 22)), (1, (1692 / 11)), (4, (1 / 6)), (6, (1 / 2)), (12, (1 / 6))]

def x7Reduce0D2K1G1C3 : X7Evidence := .floor [(0, (863 / 22)), (1, (432 / 11)), (4, (1 / 4)), (6, (1 / 2)), (13, (1 / 8))]

def x7Reduce0D2K1G1C4 : X7Evidence := .shell [(0, (8503331 / 275000)), (1, (8686089 / 275000)), (3, (7 / 4))] [[(1, (45197 / 137500)), (3, (1 / 4))], [(0, (1433299 / 1168222)), (3, (175000 / 53101)), (4, (658919 / 212404)), (5, (21707 / 212404)), (7, (1040313 / 106202))], [(1, (90197 / 27500)), (3, (5 / 4)), (5, 1), (6, 1)], [(1, (15120 / 22033)), (2, (1449 / 4006)), (4, (10878 / 2003)), (5, (8875 / 2003)), (7, (2280 / 2003))]]

def x7Reduce0D2K1G1C5 : X7Evidence := .floor [(1, (1447 / 68750)), (3, (1 / 2)), (4, (72819167 / 189000000)), (13, (2780833 / 75600000)), (14, (1944167 / 94500000))]

def x7Reduce0D2K1G1 : ℕ → X7Evidence
  | 0 => x7Reduce0D2K1G1C0
  | 1 => x7Reduce0D2K1G1C0
  | 2 => x7Reduce0D2K1G1C0
  | 3 => x7Reduce0D2K1G1C1
  | 4 => x7Reduce0D2K1G1C1
  | 5 => x7Reduce0D2K1G1C2
  | 6 => x7Reduce0D2K1G1C2
  | 7 => x7Reduce0D2K1G1C3
  | 8 => x7Reduce0D2K1G1C3
  | 9 => x7Reduce0D2K1G1C4
  | 10 => x7Reduce0D2K1G1C4
  | 11 => x7Reduce0D2K1G1C5
  | _ => .floor []

def x7Reduce0D2K2G2C0 : X7Evidence := .floor [(0, (175 / 869)), (4, (19 / 79)), (6, (20 / 79)), (10, (1 / 316))]

def x7Reduce0D2K2G2C1 : X7Evidence := .floor [(0, (28204757 / 143136444)), (3, (12500 / 3253101)), (4, (1034367 / 4337468)), (6, (3303101 / 13012404)), (11, (12500 / 3253101))]

def x7Reduce0D2K2G2C2 : X7Evidence := .floor [(0, (10704757 / 56236444)), (3, (12500 / 1278101)), (4, (1203101 / 5112404)), (6, (1303101 / 5112404)), (12, (6250 / 1278101))]

def x7Reduce0D2K2G2C3 : X7Evidence := .floor [(0, (14614271 / 81809332)), (3, (37500 / 1859303)), (4, (1709303 / 7437212)), (6, (1909303 / 7437212)), (13, (12500 / 1859303))]

def x7Reduce0D2K2G2C4 : X7Evidence := .floor [(0, (1954757 / 12786444)), (3, (12500 / 290601)), (4, (84367 / 387468)), (6, (303101 / 1162404)), (14, (3125 / 290601))]

def x7Reduce0D2K2G2C5 : X7Evidence := .floor [(1, (560223 / 3236486)), (3, (646875 / 1029791)), (4, (320833 / 2059582)), (6, (8869 / 294226)), (14, (129375 / 4119164))]

def x7Reduce0D2K2G2C6 : X7Evidence := .floor [(1, (560223 / 3236486)), (3, (646875 / 1029791)), (4, (320833 / 2059582)), (6, (8869 / 294226)), (14, (129375 / 4119164))]

def x7Reduce0D2K2G2C7 : X7Evidence := .floor [(1, (560223 / 3236486)), (3, (646875 / 1029791)), (4, (320833 / 2059582)), (6, (8869 / 294226)), (14, (129375 / 4119164))]

def x7Reduce0D2K2G2 : ℕ → X7Evidence
  | 0 => x7Reduce0D2K2G2C0
  | 1 => x7Reduce0D2K2G2C0
  | 2 => x7Reduce0D2K2G2C0
  | 3 => x7Reduce0D2K2G2C0
  | 4 => x7Reduce0D2K2G2C0
  | 5 => x7Reduce0D2K2G2C1
  | 6 => x7Reduce0D2K2G2C2
  | 7 => x7Reduce0D2K2G2C3
  | 8 => x7Reduce0D2K2G2C4
  | 9 => x7Reduce0D2K2G2C5
  | 10 => x7Reduce0D2K2G2C6
  | 11 => x7Reduce0D2K2G2C7
  | _ => .floor []

def x7Reduce0D2K2G1C0 : X7Evidence := .floor [(0, (175 / 869)), (4, (19 / 79)), (6, (20 / 79)), (10, (1 / 316))]

def x7Reduce0D2K2G1C1 : X7Evidence := .floor [(0, (10704757 / 56236444)), (3, (12500 / 1278101)), (4, (1203101 / 5112404)), (6, (1303101 / 5112404)), (11, (6250 / 1278101))]

def x7Reduce0D2K2G1C2 : X7Evidence := .floor [(0, (1954757 / 12786444)), (3, (12500 / 290601)), (4, (84367 / 387468)), (6, (303101 / 1162404)), (12, (3125 / 290601))]

def x7Reduce0D2K2G1C3 : X7Evidence := .floor [(1, (560223 / 3236486)), (3, (646875 / 1029791)), (4, (320833 / 2059582)), (6, (8869 / 294226)), (12, (129375 / 4119164))]

def x7Reduce0D2K2G1C4 : X7Evidence := .floor [(1, (560223 / 3236486)), (3, (646875 / 1029791)), (4, (320833 / 2059582)), (6, (8869 / 294226)), (12, (129375 / 4119164))]

def x7Reduce0D2K2G1 : ℕ → X7Evidence
  | 0 => x7Reduce0D2K2G1C0
  | 1 => x7Reduce0D2K2G1C0
  | 2 => x7Reduce0D2K2G1C0
  | 3 => x7Reduce0D2K2G1C0
  | 4 => x7Reduce0D2K2G1C0
  | 5 => x7Reduce0D2K2G1C1
  | 6 => x7Reduce0D2K2G1C1
  | 7 => x7Reduce0D2K2G1C2
  | 8 => x7Reduce0D2K2G1C2
  | 9 => x7Reduce0D2K2G1C3
  | 10 => x7Reduce0D2K2G1C3
  | 11 => x7Reduce0D2K2G1C4
  | _ => .floor []

def x7Reduce0D3K1G3C0 : X7Evidence := .floor [(0, (11668 / 33)), (1, (3888 / 11)), (6, (1 / 3)), (10, (1 / 6))]

def x7Reduce0D3K1G3C1 : X7Evidence := .floor [(0, (6628 / 33)), (1, (2208 / 11)), (4, (1 / 9)), (6, (1 / 3)), (11, (1 / 9))]

def x7Reduce0D3K1G3C2 : X7Evidence := .floor [(0, (4108 / 33)), (1, (1368 / 11)), (4, (1 / 6)), (6, (1 / 3)), (12, (1 / 12))]

def x7Reduce0D3K1G3C3 : X7Evidence := .floor [(0, (236 / 3)), (1, (864 / 11)), (4, (1 / 5)), (6, (1 / 3)), (13, (1 / 15))]

def x7Reduce0D3K1G3C4 : X7Evidence := .floor [(0, (1588 / 33)), (1, 48), (4, (2 / 9)), (6, (1 / 3)), (14, (1 / 18))]

def x7Reduce0D3K1G3C5 : X7Evidence := .floor [(0, (868 / 33)), (1, (288 / 11)), (4, (5 / 21)), (6, (1 / 3)), (15, (1 / 21))]

def x7Reduce0D3K1G3C6 : X7Evidence := .floor [(0, (328 / 33)), (1, (108 / 11)), (4, (1 / 4)), (6, (1 / 3)), (16, (1 / 24))]

def x7Reduce0D3K1G3C7 : X7Evidence := .floor [(1, (289705 / 1109603)), (3, (531250 / 706111)), (4, (17612773 / 76259988)), (16, (1 / 24)), (17, (181528 / 19064997))]

def x7Reduce0D3K1G3C8 : X7Evidence := .floor [(1, (6173 / 34375)), (3, (2 / 3)), (4, (743954 / 2953125)), (16, (21671 / 656250)), (17, (22691 / 2953125))]

def x7Reduce0D3K1G3C9 : X7Evidence := .floor [(1, (6173 / 34375)), (3, (2 / 3)), (4, (743954 / 2953125)), (16, (21671 / 656250)), (17, (22691 / 2953125))]

def x7Reduce0D3K1G3 : ℕ → X7Evidence
  | 0 => x7Reduce0D3K1G3C0
  | 1 => x7Reduce0D3K1G3C0
  | 2 => x7Reduce0D3K1G3C0
  | 3 => x7Reduce0D3K1G3C1
  | 4 => x7Reduce0D3K1G3C2
  | 5 => x7Reduce0D3K1G3C3
  | 6 => x7Reduce0D3K1G3C4
  | 7 => x7Reduce0D3K1G3C5
  | 8 => x7Reduce0D3K1G3C6
  | 9 => x7Reduce0D3K1G3C7
  | 10 => x7Reduce0D3K1G3C8
  | 11 => x7Reduce0D3K1G3C9
  | _ => .floor []

def x7Reduce0D3K1G1C0 : X7Evidence := .floor [(0, (6628 / 33)), (1, (2208 / 11)), (4, (1 / 9)), (6, (1 / 3)), (10, (1 / 9))]

def x7Reduce0D3K1G1C1 : X7Evidence := .floor [(0, (1588 / 33)), (1, 48), (4, (2 / 9)), (6, (1 / 3)), (11, (1 / 18))]

def x7Reduce0D3K1G1C2 : X7Evidence := .floor [(0, (117004 / 3431571)), (3, (200000 / 2183727)), (4, (521707 / 2183727)), (6, (1 / 3)), (12, (34367 / 727909))]

def x7Reduce0D3K1G1C3 : X7Evidence := .floor [(0, (4709411 / 53912991)), (3, (1150000 / 4901181)), (4, (1427525 / 4901181)), (6, (705818 / 4901181)), (12, (34367 / 1633727))]

def x7Reduce0D3K1G1 : ℕ → X7Evidence
  | 0 => x7Reduce0D3K1G1C0
  | 1 => x7Reduce0D3K1G1C0
  | 2 => x7Reduce0D3K1G1C0
  | 3 => x7Reduce0D3K1G1C0
  | 4 => x7Reduce0D3K1G1C1
  | 5 => x7Reduce0D3K1G1C1
  | 6 => x7Reduce0D3K1G1C1
  | 7 => x7Reduce0D3K1G1C2
  | 8 => x7Reduce0D3K1G1C2
  | 9 => x7Reduce0D3K1G1C2
  | 10 => x7Reduce0D3K1G1C3
  | 11 => x7Reduce0D3K1G1C3
  | _ => .floor []

def x7Reduce0D4K1G4C0 : X7Evidence := .floor [(0, (106947 / 533924)), (3, (12500 / 2803101)), (4, (2753101 / 11212404)), (6, (1 / 4)), (10, (6250 / 2803101))]

def x7Reduce0D4K1G4C1 : X7Evidence := .floor [(0, (6087753 / 30858476)), (3, (37500 / 4909303)), (4, (4809303 / 19637212)), (6, (1 / 4)), (11, (12500 / 4909303))]

def x7Reduce0D4K1G4C2 : X7Evidence := .floor [(0, (1279251 / 6619492)), (3, (12500 / 1053101)), (4, (1028101 / 4212404)), (6, (1 / 4)), (12, (3125 / 1053101))]

def x7Reduce0D4K1G4C3 : X7Evidence := .floor [(0, (276417 / 1473164)), (3, (12500 / 703101)), (4, (683101 / 2812404)), (6, (1 / 4)), (13, (2500 / 703101))]

def x7Reduce0D4K1G4C4 : X7Evidence := .floor [(0, (1587753 / 8858476)), (3, (37500 / 1409303)), (4, (1359303 / 5637212)), (6, (1 / 4)), (14, (6250 / 1409303))]

def x7Reduce0D4K1G4C5 : X7Evidence := .floor [(0, (2204757 / 13336444)), (3, (12500 / 303101)), (4, (2021707 / 8486828)), (6, (1 / 4)), (15, (12500 / 2121707))]

def x7Reduce0D4K1G4C6 : X7Evidence := .floor [(0, (17139 / 124388)), (3, (12500 / 178101)), (4, (165601 / 712404)), (6, (1 / 4)), (16, (3125 / 356202))]

def x7Reduce0D4K1G4C7 : X7Evidence := .floor [(1, (414099 / 5561468)), (3, (1940625 / 4297498)), (4, (3650623 / 17189992)), (6, (854999 / 8594996)), (16, (646875 / 34379984))]

def x7Reduce0D4K1G4C8 : X7Evidence := .floor [(1, (414099 / 5561468)), (3, (1940625 / 4297498)), (4, (3650623 / 17189992)), (6, (854999 / 8594996)), (16, (646875 / 34379984))]

def x7Reduce0D4K1G4C9 : X7Evidence := .floor [(1, (414099 / 5561468)), (3, (1940625 / 4297498)), (4, (3650623 / 17189992)), (6, (854999 / 8594996)), (16, (646875 / 34379984))]

def x7Reduce0D4K1G4 : ℕ → X7Evidence
  | 0 => x7Reduce0D4K1G4C0
  | 1 => x7Reduce0D4K1G4C0
  | 2 => x7Reduce0D4K1G4C0
  | 3 => x7Reduce0D4K1G4C1
  | 4 => x7Reduce0D4K1G4C2
  | 5 => x7Reduce0D4K1G4C3
  | 6 => x7Reduce0D4K1G4C4
  | 7 => x7Reduce0D4K1G4C5
  | 8 => x7Reduce0D4K1G4C6
  | 9 => x7Reduce0D4K1G4C7
  | 10 => x7Reduce0D4K1G4C8
  | 11 => x7Reduce0D4K1G4C9
  | _ => .floor []

def x7Reduce0D5K1G5C0 : X7Evidence := .floor [(0, (105833 / 343750)), (1, (83727 / 343750)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce0D5K1G5C1 : X7Evidence := .floor [(0, (105833 / 343750)), (1, (83727 / 343750)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce0D5K1G5C2 : X7Evidence := .floor [(0, (105833 / 343750)), (1, (83727 / 343750)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce0D5K1G5C3 : X7Evidence := .floor [(0, (105833 / 343750)), (1, (83727 / 343750)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce0D5K1G5C4 : X7Evidence := .floor [(0, (105833 / 343750)), (1, (83727 / 343750)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce0D5K1G5C5 : X7Evidence := .floor [(0, (105833 / 343750)), (1, (83727 / 343750)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce0D5K1G5C6 : X7Evidence := .floor [(0, (105833 / 343750)), (1, (83727 / 343750)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce0D5K1G5C7 : X7Evidence := .floor [(0, (105833 / 343750)), (1, (83727 / 343750)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce0D5K1G5C8 : X7Evidence := .floor [(0, (105833 / 343750)), (1, (83727 / 343750)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce0D5K1G5C9 : X7Evidence := .floor [(0, (105833 / 343750)), (1, (83727 / 343750)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce0D5K1G5 : ℕ → X7Evidence
  | 0 => x7Reduce0D5K1G5C0
  | 1 => x7Reduce0D5K1G5C0
  | 2 => x7Reduce0D5K1G5C0
  | 3 => x7Reduce0D5K1G5C1
  | 4 => x7Reduce0D5K1G5C2
  | 5 => x7Reduce0D5K1G5C3
  | 6 => x7Reduce0D5K1G5C4
  | 7 => x7Reduce0D5K1G5C5
  | 8 => x7Reduce0D5K1G5C6
  | 9 => x7Reduce0D5K1G5C7
  | 10 => x7Reduce0D5K1G5C8
  | 11 => x7Reduce0D5K1G5C9
  | _ => .floor []

def x7Reduce0D5K1G1C0 : X7Evidence := .floor [(0, (105833 / 343750)), (1, (83727 / 343750)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce0D5K1G1C1 : X7Evidence := .floor [(0, (105833 / 343750)), (1, (83727 / 343750)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce0D5K1G1C2 : X7Evidence := .floor [(0, (105833 / 343750)), (1, (83727 / 343750)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce0D5K1G1 : ℕ → X7Evidence
  | 0 => x7Reduce0D5K1G1C0
  | 1 => x7Reduce0D5K1G1C0
  | 2 => x7Reduce0D5K1G1C0
  | 3 => x7Reduce0D5K1G1C0
  | 4 => x7Reduce0D5K1G1C0
  | 5 => x7Reduce0D5K1G1C0
  | 6 => x7Reduce0D5K1G1C1
  | 7 => x7Reduce0D5K1G1C1
  | 8 => x7Reduce0D5K1G1C1
  | 9 => x7Reduce0D5K1G1C1
  | 10 => x7Reduce0D5K1G1C1
  | 11 => x7Reduce0D5K1G1C2
  | _ => .floor []

def x7Reduce0Cases : X7Type → ℕ → X7Evidence
  | ⟨1, 2, 0⟩ => x7Reduce0D1K2G1
  | ⟨1, 5, 0⟩ => x7Reduce0D1K5G1
  | ⟨2, 1, 0⟩ => x7Reduce0D2K1G2
  | ⟨2, 1, 1⟩ => x7Reduce0D2K1G1
  | ⟨2, 2, 0⟩ => x7Reduce0D2K2G2
  | ⟨2, 2, 1⟩ => x7Reduce0D2K2G1
  | ⟨3, 1, 0⟩ => x7Reduce0D3K1G3
  | ⟨3, 1, 1⟩ => x7Reduce0D3K1G1
  | ⟨3, 1, 2⟩ => x7Reduce0D3K1G1
  | ⟨4, 1, 0⟩ => x7Reduce0D4K1G4
  | ⟨5, 1, 0⟩ => x7Reduce0D5K1G5
  | ⟨5, 1, 1⟩ => x7Reduce0D5K1G1
  | ⟨5, 1, 2⟩ => x7Reduce0D5K1G1
  | ⟨5, 1, 3⟩ => x7Reduce0D5K1G1
  | ⟨5, 1, 4⟩ => x7Reduce0D5K1G1
  | _ => fun _ => .floor []

theorem x7Reduce0Cases_ok : ∀ ty ∈ x7NonSurvivors, ∀ q ≤ 11,
    (x7Reduce0Cases ty q).ok x7Reduce0Cell ty q = true := by
  intro ty hty q hq
  simp only [x7NonSurvivors, List.mem_cons, List.not_mem_nil, or_false] at hty
  rcases hty with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> interval_cases q <;> decide +kernel

def x7Reduce0Strip : X7Strip x7NonSurvivors := ⟨x7Reduce0Cell, x7Reduce0Cases, x7Reduce0Cases_ok⟩

end Erdos361.Certificates.Row24Signed
