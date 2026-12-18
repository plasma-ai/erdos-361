module

public import Erdos361.Certificates.Row24Signed.X7Checker
import Mathlib.Tactic.IntervalCases

/-! # Donor cuts for the lower packing wedge -/

@[expose] public section

namespace Erdos361.Certificates.Row24Signed

def x7Wedge22Cell : Cell := ⟨(22381 / 50625), (44779 / 101250), (-1 / 8), (1 / 2), (-3277847 / 17000000), (8991 / 13600), 0⟩

def x7Wedge22D1K1G1C0 : X7Evidence := .floor [(0, (802165 / 374)), (1, (801995 / 374)), (2, 2), (6, 1), (10, (1 / 2))]

def x7Wedge22D1K1G1C1 : X7Evidence := .floor [(0, (2780397 / 1496)), (1, (2780091 / 1496)), (2, (3 / 2)), (6, 1), (11, (1 / 2))]

def x7Wedge22D1K1G1C2 : X7Evidence := .floor [(0, (1176067 / 748)), (1, (1176101 / 748)), (2, 1), (6, 1), (12, (1 / 2))]

def x7Wedge22D1K1G1C3 : X7Evidence := .floor [(0, (1923871 / 1496)), (1, (1924313 / 1496)), (2, (1 / 2)), (6, 1), (13, (1 / 2))]

def x7Wedge22D1K1G1C4 : X7Evidence := .floor [(0, (186951 / 187)), (1, (187053 / 187)), (6, 1), (14, (1 / 2))]

def x7Wedge22D1K1G1C5 : X7Evidence := .floor [(0, (751782 / 1309)), (1, (752496 / 1309)), (4, (1 / 7)), (6, 1), (15, (3 / 7))]

def x7Wedge22D1K1G1C6 : X7Evidence := .floor [(1, (399935 / 1008882)), (3, (102094000 / 79315929)), (4, (31130735 / 79315929)), (15, (1 / 7)), (16, (12761750 / 79315929))]

def x7Wedge22D1K1G1C7 : X7Evidence := .floor [(1, (30900665 / 77721688)), (3, (6629500 / 5143347)), (4, (85834369 / 185160492)), (16, (1 / 8)), (17, (6629500 / 46290123))]

def x7Wedge22D1K1G1C8 : X7Evidence := .floor [(1, (5045 / 4774)), (3, (442000 / 193347)), (4, (61981 / 193347)), (17, (1 / 9)), (18, (44200 / 193347))]

def x7Wedge22D1K1G1C9 : X7Evidence := .floor [(0, (5 / 11)), (4, (86863 / 111375)), (17, (2237 / 22275)), (18, (119 / 12375))]

def x7Wedge22D1K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge22D1K1G1C0
  | 1 => x7Wedge22D1K1G1C0
  | 2 => x7Wedge22D1K1G1C0
  | 3 => x7Wedge22D1K1G1C1
  | 4 => x7Wedge22D1K1G1C2
  | 5 => x7Wedge22D1K1G1C3
  | 6 => x7Wedge22D1K1G1C4
  | 7 => x7Wedge22D1K1G1C5
  | 8 => x7Wedge22D1K1G1C6
  | 9 => x7Wedge22D1K1G1C7
  | 10 => x7Wedge22D1K1G1C8
  | 11 => x7Wedge22D1K1G1C9
  | _ => .floor []

def x7Wedge22D1K2G1C0 : X7Evidence := .floor [(0, (1063125 / 2485472)), (2, 1), (4, (1042831 / 2485472)), (6, (1309371 / 2485472)), (10, (66635 / 2485472))]

def x7Wedge22D1K2G1C1 : X7Evidence := .floor [(0, (552897 / 1496)), (1, (552591 / 1496)), (2, (5 / 6)), (6, (2 / 3)), (11, (1 / 6))]

def x7Wedge22D1K2G1C2 : X7Evidence := .floor [(0, (307607 / 1122)), (1, (307471 / 1122)), (2, (2 / 3)), (6, (2 / 3)), (12, (1 / 6))]

def x7Wedge22D1K2G1C3 : X7Evidence := .floor [(0, (802165 / 4488)), (1, (801995 / 4488)), (2, (1 / 2)), (6, (2 / 3)), (13, (1 / 6))]

def x7Wedge22D1K2G1C4 : X7Evidence := .floor [(0, (62317 / 748)), (1, (62351 / 748)), (2, (1 / 3)), (6, (2 / 3)), (14, (1 / 6))]

def x7Wedge22D1K2G1C5 : X7Evidence := .floor [(1, (1029395 / 9796369)), (3, (3592000 / 4243347)), (4, (8039674 / 77794695)), (14, (36887429 / 466768170)), (15, (12413959 / 233384085))]

def x7Wedge22D1K2G1C6 : X7Evidence := .floor [(0, (5667472 / 33680383)), (3, (69490400 / 160477119)), (4, (15998027 / 53492373)), (14, (11493433 / 320954238)), (15, (5001443 / 160477119))]

def x7Wedge22D1K2G1C7 : X7Evidence := .floor [(0, (5667472 / 33680383)), (3, (69490400 / 160477119)), (4, (15998027 / 53492373)), (14, (11493433 / 320954238)), (15, (5001443 / 160477119))]

def x7Wedge22D1K2G1 : ℕ → X7Evidence
  | 0 => x7Wedge22D1K2G1C0
  | 1 => x7Wedge22D1K2G1C0
  | 2 => x7Wedge22D1K2G1C0
  | 3 => x7Wedge22D1K2G1C0
  | 4 => x7Wedge22D1K2G1C0
  | 5 => x7Wedge22D1K2G1C1
  | 6 => x7Wedge22D1K2G1C2
  | 7 => x7Wedge22D1K2G1C3
  | 8 => x7Wedge22D1K2G1C4
  | 9 => x7Wedge22D1K2G1C5
  | 10 => x7Wedge22D1K2G1C6
  | 11 => x7Wedge22D1K2G1C7
  | _ => .floor []

def x7Wedge22D1K3G1C0 : X7Evidence := .floor [(0, (16875 / 62351)), (2, (252260 / 685861)), (4, (181341 / 685861)), (6, (252260 / 685861)), (10, (70919 / 4115166))]

def x7Wedge22D1K3G1C1 : X7Evidence := .floor [(0, (78750 / 314611)), (2, (1014752 / 2831499)), (4, (660157 / 2831499)), (6, (1085671 / 2831499)), (11, (70919 / 2831499))]

def x7Wedge22D1K3G1C2 : X7Evidence := .floor [(0, (50625 / 257972)), (2, (1 / 3)), (4, (58067 / 386958)), (6, (328891 / 773916)), (12, (70919 / 1547832))]

def x7Wedge22D1K3G1C3 : X7Evidence := .floor [(0, (156 / 1375759)), (3, (13517600 / 19665261)), (4, (1909 / 19665261)), (12, (2457919 / 39330522)), (13, (136445 / 6555087))]

def x7Wedge22D1K3G1C4 : X7Evidence := .floor [(0, (429449 / 4993461)), (3, (39790400 / 71377119)), (4, (8203681 / 71377119)), (12, (3487838 / 71377119)), (13, (136445 / 23792373))]

def x7Wedge22D1K3G1C5 : X7Evidence := .floor [(0, (429449 / 4993461)), (3, (39790400 / 71377119)), (4, (8203681 / 71377119)), (12, (3487838 / 71377119)), (13, (136445 / 23792373))]

def x7Wedge22D1K3G1 : ℕ → X7Evidence
  | 0 => x7Wedge22D1K3G1C0
  | 1 => x7Wedge22D1K3G1C0
  | 2 => x7Wedge22D1K3G1C0
  | 3 => x7Wedge22D1K3G1C0
  | 4 => x7Wedge22D1K3G1C0
  | 5 => x7Wedge22D1K3G1C0
  | 6 => x7Wedge22D1K3G1C0
  | 7 => x7Wedge22D1K3G1C1
  | 8 => x7Wedge22D1K3G1C2
  | 9 => x7Wedge22D1K3G1C3
  | 10 => x7Wedge22D1K3G1C4
  | 11 => x7Wedge22D1K3G1C5
  | _ => .floor []

def x7Wedge22D1K4G1C0 : X7Evidence := .floor [(0, (50625 / 257972)), (2, (2142 / 64493)), (4, (53783 / 257972)), (6, (70919 / 257972)), (10, (1071 / 128986))]

def x7Wedge22D1K4G1C1 : X7Evidence := .floor [(0, (263331 / 2165020)), (3, (36720 / 108251)), (4, (47051 / 433004)), (6, (47051 / 433004)), (10, (3060 / 108251))]

def x7Wedge22D1K4G1C2 : X7Evidence := .floor [(0, (263331 / 2165020)), (3, (36720 / 108251)), (4, (47051 / 433004)), (6, (47051 / 433004)), (10, (3060 / 108251))]

def x7Wedge22D1K4G1C3 : X7Evidence := .floor [(0, (263331 / 2165020)), (3, (36720 / 108251)), (4, (47051 / 433004)), (6, (47051 / 433004)), (10, (3060 / 108251))]

def x7Wedge22D1K4G1 : ℕ → X7Evidence
  | 0 => x7Wedge22D1K4G1C0
  | 1 => x7Wedge22D1K4G1C0
  | 2 => x7Wedge22D1K4G1C0
  | 3 => x7Wedge22D1K4G1C0
  | 4 => x7Wedge22D1K4G1C0
  | 5 => x7Wedge22D1K4G1C0
  | 6 => x7Wedge22D1K4G1C0
  | 7 => x7Wedge22D1K4G1C0
  | 8 => x7Wedge22D1K4G1C0
  | 9 => x7Wedge22D1K4G1C1
  | 10 => x7Wedge22D1K4G1C2
  | 11 => x7Wedge22D1K4G1C3
  | _ => .floor []

def x7Wedge22D1K5G1C0 : X7Evidence := .floor [(0, (3905747 / 374000)), (1, (1543999 / 149600)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge22D1K5G1C1 : X7Evidence := .floor [(0, (3905747 / 374000)), (1, (1543999 / 149600)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge22D1K5G1 : ℕ → X7Evidence
  | 0 => x7Wedge22D1K5G1C0
  | 1 => x7Wedge22D1K5G1C0
  | 2 => x7Wedge22D1K5G1C0
  | 3 => x7Wedge22D1K5G1C0
  | 4 => x7Wedge22D1K5G1C0
  | 5 => x7Wedge22D1K5G1C0
  | 6 => x7Wedge22D1K5G1C0
  | 7 => x7Wedge22D1K5G1C0
  | 8 => x7Wedge22D1K5G1C0
  | 9 => x7Wedge22D1K5G1C0
  | 10 => x7Wedge22D1K5G1C0
  | 11 => x7Wedge22D1K5G1C1
  | _ => .floor []

def x7Wedge22D2K1G2C0 : X7Evidence := .floor [(0, (1666647 / 1496)), (1, (1666341 / 1496)), (2, (1 / 2)), (6, (1 / 2)), (10, (1 / 4))]

def x7Wedge22D2K1G2C1 : X7Evidence := .floor [(0, (2905031 / 2992)), (1, (2904793 / 2992)), (2, (1 / 4)), (6, (1 / 2)), (11, (1 / 4))]

def x7Wedge22D2K1G2C2 : X7Evidence := .floor [(0, (154798 / 187)), (1, (309613 / 374)), (6, (1 / 2)), (12, (1 / 4))]

def x7Wedge22D2K1G2C3 : X7Evidence := .floor [(0, (198221 / 374)), (1, (99119 / 187)), (4, (1 / 10)), (6, (1 / 2)), (13, (1 / 5))]

def x7Wedge22D2K1G2C4 : X7Evidence := .floor [(0, (123971 / 374)), (1, (61994 / 187)), (4, (1 / 6)), (6, (1 / 2)), (14, (1 / 6))]

def x7Wedge22D2K1G2C5 : X7Evidence := .floor [(0, (496547 / 2618)), (1, (248333 / 1309)), (4, (3 / 14)), (6, (1 / 2)), (15, (1 / 7))]

def x7Wedge22D2K1G2C6 : X7Evidence := .floor [(1, (1326355 / 8071056)), (3, (74250250 / 79315929)), (4, (157432369 / 634527432)), (15, (1 / 14)), (16, (69184571 / 1269054864))]

def x7Wedge22D2K1G2C7 : X7Evidence := .floor [(0, (2359 / 31387576)), (3, (1427900 / 2077119)), (4, (49852765 / 149552568)), (16, (1 / 16)), (17, (778681 / 37388142))]

def x7Wedge22D2K1G2C8 : X7Evidence := .floor [(0, (37099 / 299200)), (3, (1 / 2)), (4, (67603681 / 178200000)), (16, (1696319 / 39600000)), (17, (778681 / 44550000))]

def x7Wedge22D2K1G2C9 : X7Evidence := .floor [(0, (37099 / 299200)), (3, (1 / 2)), (4, (67603681 / 178200000)), (16, (1696319 / 39600000)), (17, (778681 / 44550000))]

def x7Wedge22D2K1G2 : ℕ → X7Evidence
  | 0 => x7Wedge22D2K1G2C0
  | 1 => x7Wedge22D2K1G2C0
  | 2 => x7Wedge22D2K1G2C0
  | 3 => x7Wedge22D2K1G2C1
  | 4 => x7Wedge22D2K1G2C2
  | 5 => x7Wedge22D2K1G2C3
  | 6 => x7Wedge22D2K1G2C4
  | 7 => x7Wedge22D2K1G2C5
  | 8 => x7Wedge22D2K1G2C6
  | 9 => x7Wedge22D2K1G2C7
  | 10 => x7Wedge22D2K1G2C8
  | 11 => x7Wedge22D2K1G2C9
  | _ => .floor []

def x7Wedge22D2K1G1C0 : X7Evidence := .floor [(0, (1666647 / 1496)), (1, (1666341 / 1496)), (2, (1 / 2)), (6, (1 / 2)), (10, (1 / 4))]

def x7Wedge22D2K1G1C1 : X7Evidence := .floor [(0, (154798 / 187)), (1, (309613 / 374)), (6, (1 / 2)), (11, (1 / 4))]

def x7Wedge22D2K1G1C2 : X7Evidence := .floor [(0, (123971 / 374)), (1, (61994 / 187)), (4, (1 / 6)), (6, (1 / 2)), (12, (1 / 6))]

def x7Wedge22D2K1G1C3 : X7Evidence := .floor [(0, (62317 / 748)), (1, (62351 / 748)), (4, (1 / 4)), (6, (1 / 2)), (13, (1 / 8))]

def x7Wedge22D2K1G1C4 : X7Evidence := .shell [(0, (2919439 / 27200)), (1, (1169483 / 10880)), (3, (7 / 4))] [[(1, (153301 / 598400)), (3, (1 / 4))], [(0, (51551073 / 18867190)), (3, (1199520 / 1886719)), (4, (33448621 / 7546876)), (5, (10807993 / 7546876)), (7, (26926387 / 3773438))], [(1, (349141 / 119680)), (3, (5 / 4)), (5, 1), (6, 1)], [(1, (50625 / 124634)), (2, (3978 / 62317)), (4, (1316613 / 249268)), (5, (1067345 / 249268)), (7, (178995 / 124634))]]

def x7Wedge22D2K1G1C5 : X7Evidence := .floor [(0, (37099 / 299200)), (3, (1 / 2)), (4, (67603681 / 178200000)), (13, (3676319 / 71280000)), (14, (778681 / 89100000))]

def x7Wedge22D2K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge22D2K1G1C0
  | 1 => x7Wedge22D2K1G1C0
  | 2 => x7Wedge22D2K1G1C0
  | 3 => x7Wedge22D2K1G1C1
  | 4 => x7Wedge22D2K1G1C1
  | 5 => x7Wedge22D2K1G1C2
  | 6 => x7Wedge22D2K1G1C2
  | 7 => x7Wedge22D2K1G1C3
  | 8 => x7Wedge22D2K1G1C3
  | 9 => x7Wedge22D2K1G1C4
  | 10 => x7Wedge22D2K1G1C4
  | 11 => x7Wedge22D2K1G1C5
  | _ => .floor []

def x7Wedge22D2K2G2C0 : X7Evidence := .floor [(0, (253125 / 1242736)), (4, (307471 / 1242736)), (6, (311755 / 1242736)), (10, (1071 / 1242736))]

def x7Wedge22D2K2G2C1 : X7Evidence := .floor [(0, (47337777 / 233417140)), (3, (720 / 686521)), (4, (677881 / 2746084)), (6, (689401 / 2746084)), (11, (720 / 686521))]

def x7Wedge22D2K2G2C2 : X7Evidence := .floor [(0, (11714949 / 58157380)), (3, (85680 / 31986559)), (4, (31472479 / 127946236)), (6, (32157919 / 127946236)), (12, (42840 / 31986559))]

def x7Wedge22D2K2G2C3 : X7Evidence := .floor [(0, (184093317 / 925004740)), (3, (257040 / 46250237)), (4, (45222077 / 185000948)), (6, (46592957 / 185000948)), (13, (85680 / 46250237))]

def x7Wedge22D2K2G2C4 : X7Evidence := .floor [(0, (27614439 / 142636780)), (3, (85680 / 7131839)), (4, (6874799 / 28527356)), (6, (7217519 / 28527356)), (14, (21420 / 7131839))]

def x7Wedge22D2K2G2C5 : X7Evidence := .floor [(0, (3314439 / 18810220)), (3, (85680 / 940511)), (4, (889103 / 3762044)), (6, (820559 / 3762044)), (14, (4284 / 940511))]

def x7Wedge22D2K2G2C6 : X7Evidence := .floor [(0, (3314439 / 18810220)), (3, (85680 / 940511)), (4, (889103 / 3762044)), (6, (820559 / 3762044)), (14, (4284 / 940511))]

def x7Wedge22D2K2G2C7 : X7Evidence := .floor [(0, (3314439 / 18810220)), (3, (85680 / 940511)), (4, (889103 / 3762044)), (6, (820559 / 3762044)), (14, (4284 / 940511))]

def x7Wedge22D2K2G2 : ℕ → X7Evidence
  | 0 => x7Wedge22D2K2G2C0
  | 1 => x7Wedge22D2K2G2C0
  | 2 => x7Wedge22D2K2G2C0
  | 3 => x7Wedge22D2K2G2C0
  | 4 => x7Wedge22D2K2G2C0
  | 5 => x7Wedge22D2K2G2C1
  | 6 => x7Wedge22D2K2G2C2
  | 7 => x7Wedge22D2K2G2C3
  | 8 => x7Wedge22D2K2G2C4
  | 9 => x7Wedge22D2K2G2C5
  | 10 => x7Wedge22D2K2G2C6
  | 11 => x7Wedge22D2K2G2C7
  | _ => .floor []

def x7Wedge22D2K2G1C0 : X7Evidence := .floor [(0, (253125 / 1242736)), (4, (307471 / 1242736)), (6, (311755 / 1242736)), (10, (1071 / 1242736))]

def x7Wedge22D2K2G1C1 : X7Evidence := .floor [(0, (11714949 / 58157380)), (3, (85680 / 31986559)), (4, (31472479 / 127946236)), (6, (32157919 / 127946236)), (11, (42840 / 31986559))]

def x7Wedge22D2K2G1C2 : X7Evidence := .floor [(0, (27614439 / 142636780)), (3, (85680 / 7131839)), (4, (6874799 / 28527356)), (6, (7217519 / 28527356)), (12, (21420 / 7131839))]

def x7Wedge22D2K2G1C3 : X7Evidence := .floor [(0, (3314439 / 18810220)), (3, (85680 / 940511)), (4, (889103 / 3762044)), (6, (820559 / 3762044)), (12, (4284 / 940511))]

def x7Wedge22D2K2G1C4 : X7Evidence := .floor [(0, (3314439 / 18810220)), (3, (85680 / 940511)), (4, (889103 / 3762044)), (6, (820559 / 3762044)), (12, (4284 / 940511))]

def x7Wedge22D2K2G1 : ℕ → X7Evidence
  | 0 => x7Wedge22D2K2G1C0
  | 1 => x7Wedge22D2K2G1C0
  | 2 => x7Wedge22D2K2G1C0
  | 3 => x7Wedge22D2K2G1C0
  | 4 => x7Wedge22D2K2G1C0
  | 5 => x7Wedge22D2K2G1C1
  | 6 => x7Wedge22D2K2G1C1
  | 7 => x7Wedge22D2K2G1C2
  | 8 => x7Wedge22D2K2G1C2
  | 9 => x7Wedge22D2K2G1C3
  | 10 => x7Wedge22D2K2G1C3
  | 11 => x7Wedge22D2K2G1C4
  | _ => .floor []

def x7Wedge22D3K1G3C0 : X7Evidence := .floor [(0, (432241 / 561)), (1, (432173 / 561)), (6, (1 / 3)), (10, (1 / 6))]

def x7Wedge22D3K1G3C1 : X7Evidence := .floor [(0, (246616 / 561)), (1, (246548 / 561)), (4, (1 / 9)), (6, (1 / 3)), (11, (1 / 9))]

def x7Wedge22D3K1G3C2 : X7Evidence := .floor [(0, (307607 / 1122)), (1, (307471 / 1122)), (4, (1 / 6)), (6, (1 / 3)), (12, (1 / 12))]

def x7Wedge22D3K1G3C3 : X7Evidence := .floor [(0, (98116 / 561)), (1, (98048 / 561)), (4, (1 / 5)), (6, (1 / 3)), (13, (1 / 15))]

def x7Wedge22D3K1G3C4 : X7Evidence := .floor [(0, (60991 / 561)), (1, (60923 / 561)), (4, (2 / 9)), (6, (1 / 3)), (14, (1 / 18))]

def x7Wedge22D3K1G3C5 : X7Evidence := .floor [(0, (241312 / 3927)), (1, (240836 / 3927)), (4, (5 / 21)), (6, (1 / 3)), (15, (1 / 21))]

def x7Wedge22D3K1G3C6 : X7Evidence := .floor [(1, (175495 / 2017764)), (3, (64969000 / 79315929)), (4, (31723633 / 158631858)), (15, (1 / 21)), (16, (6045857 / 317263716))]

def x7Wedge22D3K1G3C7 : X7Evidence := .floor [(0, (1033 / 74800)), (3, (2 / 3)), (4, (10952827 / 44550000)), (15, (184673 / 11137500)), (16, (2419789 / 89100000))]

def x7Wedge22D3K1G3C8 : X7Evidence := .floor [(0, (1033 / 74800)), (3, (2 / 3)), (4, (10952827 / 44550000)), (15, (184673 / 11137500)), (16, (2419789 / 89100000))]

def x7Wedge22D3K1G3C9 : X7Evidence := .floor [(0, (1033 / 74800)), (3, (2 / 3)), (4, (10952827 / 44550000)), (15, (184673 / 11137500)), (16, (2419789 / 89100000))]

def x7Wedge22D3K1G3 : ℕ → X7Evidence
  | 0 => x7Wedge22D3K1G3C0
  | 1 => x7Wedge22D3K1G3C0
  | 2 => x7Wedge22D3K1G3C0
  | 3 => x7Wedge22D3K1G3C1
  | 4 => x7Wedge22D3K1G3C2
  | 5 => x7Wedge22D3K1G3C3
  | 6 => x7Wedge22D3K1G3C4
  | 7 => x7Wedge22D3K1G3C5
  | 8 => x7Wedge22D3K1G3C6
  | 9 => x7Wedge22D3K1G3C7
  | 10 => x7Wedge22D3K1G3C8
  | 11 => x7Wedge22D3K1G3C9
  | _ => .floor []

def x7Wedge22D3K1G1C0 : X7Evidence := .floor [(0, (246616 / 561)), (1, (246548 / 561)), (4, (1 / 9)), (6, (1 / 3)), (10, (1 / 9))]

def x7Wedge22D3K1G1C1 : X7Evidence := .floor [(0, (60991 / 561)), (1, (60923 / 561)), (4, (2 / 9)), (6, (1 / 3)), (11, (1 / 18))]

def x7Wedge22D3K1G1C2 : X7Evidence := .floor [(0, (363676 / 3461865)), (3, (152320 / 6231357)), (4, (14235193 / 56082213)), (6, (1 / 3)), (12, (2229439 / 56082213))]

def x7Wedge22D3K1G1C3 : X7Evidence := .floor [(0, (6273411 / 29062385)), (3, (875840 / 17437431)), (4, (47853415 / 156936879)), (6, (1194346 / 5812477)), (12, (2229439 / 156936879))]

def x7Wedge22D3K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge22D3K1G1C0
  | 1 => x7Wedge22D3K1G1C0
  | 2 => x7Wedge22D3K1G1C0
  | 3 => x7Wedge22D3K1G1C0
  | 4 => x7Wedge22D3K1G1C1
  | 5 => x7Wedge22D3K1G1C1
  | 6 => x7Wedge22D3K1G1C1
  | 7 => x7Wedge22D3K1G1C2
  | 8 => x7Wedge22D3K1G1C2
  | 9 => x7Wedge22D3K1G1C2
  | 10 => x7Wedge22D3K1G1C3
  | 11 => x7Wedge22D3K1G1C3
  | _ => .floor []

def x7Wedge22D4K1G4C0 : X7Evidence := .floor [(0, (132997 / 652740)), (3, (9520 / 7930791)), (4, (7892711 / 31723164)), (6, (1 / 4)), (10, (4760 / 7930791))]

def x7Wedge22D4K1G4C1 : X7Evidence := .floor [(0, (6272757 / 30871940)), (3, (9520 / 4630791)), (4, (13816213 / 55569492)), (6, (1 / 4)), (11, (9520 / 13892373))]

def x7Wedge22D4K1G4C2 : X7Evidence := .floor [(0, (1340919 / 6623980)), (3, (9520 / 2980791)), (4, (2961751 / 11923164)), (6, (1 / 4)), (12, (2380 / 2980791))]

def x7Wedge22D4K1G4C3 : X7Evidence := .floor [(0, (296973 / 1474660)), (3, (9520 / 1990791)), (4, (1975559 / 7963164)), (6, (1 / 4)), (13, (1904 / 1990791))]

def x7Wedge22D4K1G4C4 : X7Evidence := .floor [(0, (253251 / 1267420)), (3, (1360 / 190113)), (4, (564899 / 2281356)), (6, (1 / 4)), (14, (680 / 570339))]

def x7Wedge22D4K1G4C5 : X7Evidence := .floor [(0, (2636433 / 13367860)), (3, (66640 / 6015537)), (4, (5939377 / 24062148)), (6, (1 / 4)), (15, (9520 / 6015537))]

def x7Wedge22D4K1G4C6 : X7Evidence := .floor [(1, (779585 / 16142112)), (3, (60328375 / 79315929)), (4, (223251227 / 1269054864)), (15, (1 / 28)), (16, (3365713 / 2538109728))]

def x7Wedge22D4K1G4C7 : X7Evidence := .floor [(1, (24703 / 598400)), (3, (3 / 4)), (4, (159587959 / 891000000)), (15, (7474541 / 222750000)), (16, (3365713 / 1782000000))]

def x7Wedge22D4K1G4C8 : X7Evidence := .floor [(1, (24703 / 598400)), (3, (3 / 4)), (4, (159587959 / 891000000)), (15, (7474541 / 222750000)), (16, (3365713 / 1782000000))]

def x7Wedge22D4K1G4C9 : X7Evidence := .floor [(1, (24703 / 598400)), (3, (3 / 4)), (4, (159587959 / 891000000)), (15, (7474541 / 222750000)), (16, (3365713 / 1782000000))]

def x7Wedge22D4K1G4 : ℕ → X7Evidence
  | 0 => x7Wedge22D4K1G4C0
  | 1 => x7Wedge22D4K1G4C0
  | 2 => x7Wedge22D4K1G4C0
  | 3 => x7Wedge22D4K1G4C1
  | 4 => x7Wedge22D4K1G4C2
  | 5 => x7Wedge22D4K1G4C3
  | 6 => x7Wedge22D4K1G4C4
  | 7 => x7Wedge22D4K1G4C5
  | 8 => x7Wedge22D4K1G4C6
  | 9 => x7Wedge22D4K1G4C7
  | 10 => x7Wedge22D4K1G4C8
  | 11 => x7Wedge22D4K1G4C9
  | _ => .floor []

def x7Wedge22D4K1G1C0 : X7Evidence := .floor [(0, (1340919 / 6623980)), (3, (9520 / 2980791)), (4, (2961751 / 11923164)), (6, (1 / 4)), (10, (2380 / 2980791))]

def x7Wedge22D4K1G1C1 : X7Evidence := .floor [(0, (6543 / 34060)), (3, (9520 / 505791)), (4, (496271 / 2023164)), (6, (1 / 4)), (11, (1190 / 505791))]

def x7Wedge22D4K1G1C2 : X7Evidence := .floor [(0, (11968317 / 66749540)), (3, (257040 / 3337477)), (4, (3251797 / 13349908)), (6, (2994757 / 13349908)), (11, (10710 / 3337477))]

def x7Wedge22D4K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge22D4K1G1C0
  | 1 => x7Wedge22D4K1G1C0
  | 2 => x7Wedge22D4K1G1C0
  | 3 => x7Wedge22D4K1G1C0
  | 4 => x7Wedge22D4K1G1C0
  | 5 => x7Wedge22D4K1G1C1
  | 6 => x7Wedge22D4K1G1C1
  | 7 => x7Wedge22D4K1G1C1
  | 8 => x7Wedge22D4K1G1C1
  | 9 => x7Wedge22D4K1G1C2
  | 10 => x7Wedge22D4K1G1C2
  | 11 => x7Wedge22D4K1G1C2
  | _ => .floor []

def x7Wedge22D4K1G2C0 : X7Evidence := .floor [(0, (132997 / 652740)), (3, (9520 / 7930791)), (4, (7892711 / 31723164)), (6, (1 / 4)), (10, (4760 / 7930791))]

def x7Wedge22D4K1G2C1 : X7Evidence := .floor [(0, (1340919 / 6623980)), (3, (9520 / 2980791)), (4, (2961751 / 11923164)), (6, (1 / 4)), (11, (2380 / 2980791))]

def x7Wedge22D4K1G2C2 : X7Evidence := .floor [(0, (253251 / 1267420)), (3, (1360 / 190113)), (4, (564899 / 2281356)), (6, (1 / 4)), (12, (680 / 570339))]

def x7Wedge22D4K1G2C3 : X7Evidence := .floor [(0, (6543 / 34060)), (3, (9520 / 505791)), (4, (496271 / 2023164)), (6, (1 / 4)), (13, (1190 / 505791))]

def x7Wedge22D4K1G2C4 : X7Evidence := .floor [(0, (11968317 / 66749540)), (3, (257040 / 3337477)), (4, (3251797 / 13349908)), (6, (2994757 / 13349908)), (13, (10710 / 3337477))]

def x7Wedge22D4K1G2C5 : X7Evidence := .floor [(0, (11968317 / 66749540)), (3, (257040 / 3337477)), (4, (3251797 / 13349908)), (6, (2994757 / 13349908)), (13, (10710 / 3337477))]

def x7Wedge22D4K1G2 : ℕ → X7Evidence
  | 0 => x7Wedge22D4K1G2C0
  | 1 => x7Wedge22D4K1G2C0
  | 2 => x7Wedge22D4K1G2C0
  | 3 => x7Wedge22D4K1G2C1
  | 4 => x7Wedge22D4K1G2C1
  | 5 => x7Wedge22D4K1G2C2
  | 6 => x7Wedge22D4K1G2C2
  | 7 => x7Wedge22D4K1G2C3
  | 8 => x7Wedge22D4K1G2C3
  | 9 => x7Wedge22D4K1G2C4
  | 10 => x7Wedge22D4K1G2C4
  | 11 => x7Wedge22D4K1G2C5
  | _ => .floor []

def x7Wedge22D5K1G5C0 : X7Evidence := .floor [(0, (3905747 / 374000)), (1, (1543999 / 149600)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge22D5K1G5C1 : X7Evidence := .floor [(0, (3905747 / 374000)), (1, (1543999 / 149600)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge22D5K1G5C2 : X7Evidence := .floor [(0, (3905747 / 374000)), (1, (1543999 / 149600)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge22D5K1G5C3 : X7Evidence := .floor [(0, (3905747 / 374000)), (1, (1543999 / 149600)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge22D5K1G5C4 : X7Evidence := .floor [(0, (3905747 / 374000)), (1, (1543999 / 149600)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge22D5K1G5C5 : X7Evidence := .floor [(0, (3905747 / 374000)), (1, (1543999 / 149600)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge22D5K1G5C6 : X7Evidence := .floor [(0, (3905747 / 374000)), (1, (1543999 / 149600)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge22D5K1G5C7 : X7Evidence := .floor [(0, (3905747 / 374000)), (1, (1543999 / 149600)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge22D5K1G5C8 : X7Evidence := .floor [(0, (3905747 / 374000)), (1, (1543999 / 149600)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge22D5K1G5C9 : X7Evidence := .floor [(0, (3905747 / 374000)), (1, (1543999 / 149600)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge22D5K1G5 : ℕ → X7Evidence
  | 0 => x7Wedge22D5K1G5C0
  | 1 => x7Wedge22D5K1G5C0
  | 2 => x7Wedge22D5K1G5C0
  | 3 => x7Wedge22D5K1G5C1
  | 4 => x7Wedge22D5K1G5C2
  | 5 => x7Wedge22D5K1G5C3
  | 6 => x7Wedge22D5K1G5C4
  | 7 => x7Wedge22D5K1G5C5
  | 8 => x7Wedge22D5K1G5C6
  | 9 => x7Wedge22D5K1G5C7
  | 10 => x7Wedge22D5K1G5C8
  | 11 => x7Wedge22D5K1G5C9
  | _ => .floor []

def x7Wedge22D5K1G1C0 : X7Evidence := .floor [(0, (3905747 / 374000)), (1, (1543999 / 149600)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge22D5K1G1C1 : X7Evidence := .floor [(0, (3905747 / 374000)), (1, (1543999 / 149600)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge22D5K1G1C2 : X7Evidence := .floor [(0, (3905747 / 374000)), (1, (1543999 / 149600)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge22D5K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge22D5K1G1C0
  | 1 => x7Wedge22D5K1G1C0
  | 2 => x7Wedge22D5K1G1C0
  | 3 => x7Wedge22D5K1G1C0
  | 4 => x7Wedge22D5K1G1C0
  | 5 => x7Wedge22D5K1G1C0
  | 6 => x7Wedge22D5K1G1C1
  | 7 => x7Wedge22D5K1G1C1
  | 8 => x7Wedge22D5K1G1C1
  | 9 => x7Wedge22D5K1G1C1
  | 10 => x7Wedge22D5K1G1C1
  | 11 => x7Wedge22D5K1G1C2
  | _ => .floor []

def x7Wedge22Cases : X7Type → ℕ → X7Evidence
  | ⟨1, 1, 0⟩ => x7Wedge22D1K1G1
  | ⟨1, 2, 0⟩ => x7Wedge22D1K2G1
  | ⟨1, 3, 0⟩ => x7Wedge22D1K3G1
  | ⟨1, 4, 0⟩ => x7Wedge22D1K4G1
  | ⟨1, 5, 0⟩ => x7Wedge22D1K5G1
  | ⟨2, 1, 0⟩ => x7Wedge22D2K1G2
  | ⟨2, 1, 1⟩ => x7Wedge22D2K1G1
  | ⟨2, 2, 0⟩ => x7Wedge22D2K2G2
  | ⟨2, 2, 1⟩ => x7Wedge22D2K2G1
  | ⟨3, 1, 0⟩ => x7Wedge22D3K1G3
  | ⟨3, 1, 1⟩ => x7Wedge22D3K1G1
  | ⟨3, 1, 2⟩ => x7Wedge22D3K1G1
  | ⟨4, 1, 0⟩ => x7Wedge22D4K1G4
  | ⟨4, 1, 1⟩ => x7Wedge22D4K1G1
  | ⟨4, 1, 2⟩ => x7Wedge22D4K1G2
  | ⟨4, 1, 3⟩ => x7Wedge22D4K1G1
  | ⟨5, 1, 0⟩ => x7Wedge22D5K1G5
  | ⟨5, 1, 1⟩ => x7Wedge22D5K1G1
  | ⟨5, 1, 2⟩ => x7Wedge22D5K1G1
  | ⟨5, 1, 3⟩ => x7Wedge22D5K1G1
  | ⟨5, 1, 4⟩ => x7Wedge22D5K1G1
  | _ => fun _ => .floor []

theorem x7Wedge22Cases_ok : ∀ ty ∈ x7Types, ∀ q ≤ 11,
    (x7Wedge22Cases ty q).ok x7Wedge22Cell ty q = true := by
  intro ty hty q hq
  simp only [x7Types, List.mem_cons, List.not_mem_nil, or_false] at hty
  rcases hty with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> interval_cases q <;> decide +kernel

def x7Wedge22Strip : X7Strip x7Types := ⟨x7Wedge22Cell, x7Wedge22Cases, x7Wedge22Cases_ok⟩

end Erdos361.Certificates.Row24Signed
