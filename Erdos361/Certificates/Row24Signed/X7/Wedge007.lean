module

public import Erdos361.Certificates.Row24Signed.X7Checker
import Mathlib.Tactic.IntervalCases

/-! # Donor cuts for the lower packing wedge -/

@[expose] public section

namespace Erdos361.Certificates.Row24Signed

def x7Wedge7Cell : Cell := ⟨(22262 / 50625), (4949 / 11250), (18 / 77), (-24 / 77), (-3277847 / 17000000), (8991 / 13600), 0⟩

def x7Wedge7D1K1G1C0 : X7Evidence := .floor [(0, (2825685 / 1309)), (1, (2827215 / 1309)), (2, 2), (6, 1), (10, (1 / 2))]

def x7Wedge7D1K1G1C1 : X7Evidence := .floor [(0, (2448927 / 1309)), (1, (2450253 / 1309)), (2, (3 / 2)), (6, 1), (11, (1 / 2))]

def x7Wedge7D1K1G1C2 : X7Evidence := .floor [(0, (188379 / 119)), (1, (188481 / 119)), (2, 1), (6, 1), (12, (1 / 2))]

def x7Wedge7D1K1G1C3 : X7Evidence := .floor [(0, (1695411 / 1309)), (1, (1696329 / 1309)), (2, (1 / 2)), (6, 1), (13, (1 / 2))]

def x7Wedge7D1K1G1C4 : X7Evidence := .floor [(0, (188379 / 187)), (1, (188481 / 187)), (6, 1), (14, (1 / 2))]

def x7Wedge7D1K1G1C5 : X7Evidence := .floor [(0, (761778 / 1309)), (1, (762492 / 1309)), (4, (1 / 7)), (6, 1), (15, (3 / 7))]

def x7Wedge7D1K1G1C6 : X7Evidence := .floor [(1, (399935 / 1070524)), (3, (5857000 / 4675671)), (4, (1875515 / 4675671)), (15, (1 / 7)), (16, (732125 / 4675671))]

def x7Wedge7D1K1G1C7 : X7Evidence := .floor [(1, (30900665 / 88183216)), (3, (394750 / 324203)), (4, (5595481 / 11671308)), (16, (1 / 8)), (17, (394750 / 2917827))]

def x7Wedge7D1K1G1C8 : X7Evidence := .floor [(1, (5045 / 21868)), (3, (17000 / 16401)), (4, (28069 / 49203)), (17, (1 / 9)), (18, (1700 / 16401))]

def x7Wedge7D1K1G1C9 : X7Evidence := .floor [(0, (5 / 11)), (4, (87101 / 111375)), (17, (1999 / 22275)), (18, (238 / 12375))]

def x7Wedge7D1K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge7D1K1G1C0
  | 1 => x7Wedge7D1K1G1C0
  | 2 => x7Wedge7D1K1G1C0
  | 3 => x7Wedge7D1K1G1C1
  | 4 => x7Wedge7D1K1G1C2
  | 5 => x7Wedge7D1K1G1C3
  | 6 => x7Wedge7D1K1G1C4
  | 7 => x7Wedge7D1K1G1C5
  | 8 => x7Wedge7D1K1G1C6
  | 9 => x7Wedge7D1K1G1C7
  | 10 => x7Wedge7D1K1G1C8
  | 11 => x7Wedge7D1K1G1C9
  | _ => .floor []

def x7Wedge7D1K2G1C0 : X7Evidence := .floor [(1, (16875 / 44107)), (2, 1), (4, (18686 / 44107)), (6, (23176 / 44107)), (10, (2245 / 88214))]

def x7Wedge7D1K2G1C1 : X7Evidence := .floor [(0, (491052 / 1309)), (1, (1475009 / 3927)), (2, (5 / 6)), (6, (2 / 3)), (11, (1 / 6))]

def x7Wedge7D1K2G1C2 : X7Evidence := .floor [(0, (21498 / 77)), (1, (64591 / 231)), (2, (2 / 3)), (6, (2 / 3)), (12, (1 / 6))]

def x7Wedge7D1K2G1C3 : X7Evidence := .floor [(0, (239880 / 1309)), (1, (721085 / 3927)), (2, (1 / 2)), (6, (2 / 3)), (13, (1 / 6))]

def x7Wedge7D1K2G1C4 : X7Evidence := .floor [(0, (114294 / 1309)), (1, (344123 / 3927)), (2, (1 / 3)), (6, (2 / 3)), (14, (1 / 6))]

def x7Wedge7D1K2G1C5 : X7Evidence := .floor [(1, (1029395 / 11394658)), (3, (226000 / 274203)), (4, (568426 / 5027055)), (14, (2371421 / 30162330)), (15, (759391 / 15081165))]

def x7Wedge7D1K2G1C6 : X7Evidence := .floor [(0, (28337360 / 168692513)), (3, (348404000 / 803770209)), (4, (80480597 / 267923403)), (14, (51927463 / 1607540418)), (15, (27517373 / 803770209))]

def x7Wedge7D1K2G1C7 : X7Evidence := .floor [(0, (28337360 / 168692513)), (3, (348404000 / 803770209)), (4, (80480597 / 267923403)), (14, (51927463 / 1607540418)), (15, (27517373 / 803770209))]

def x7Wedge7D1K2G1 : ℕ → X7Evidence
  | 0 => x7Wedge7D1K2G1C0
  | 1 => x7Wedge7D1K2G1C0
  | 2 => x7Wedge7D1K2G1C0
  | 3 => x7Wedge7D1K2G1C0
  | 4 => x7Wedge7D1K2G1C0
  | 5 => x7Wedge7D1K2G1C1
  | 6 => x7Wedge7D1K2G1C2
  | 7 => x7Wedge7D1K2G1C3
  | 8 => x7Wedge7D1K2G1C4
  | 9 => x7Wedge7D1K2G1C5
  | 10 => x7Wedge7D1K2G1C6
  | 11 => x7Wedge7D1K2G1C7
  | _ => .floor []

def x7Wedge7D1K3G1C0 : X7Evidence := .floor [(1, (1875 / 67888)), (2, (24955 / 67888)), (4, (8989 / 33944)), (6, (24955 / 67888)), (10, (6977 / 407328))]

def x7Wedge7D1K3G1C1 : X7Evidence := .floor [(1, (1875 / 46957)), (2, (100891 / 281742)), (4, (11001 / 46957)), (6, (17978 / 46957)), (11, (6977 / 281742))]

def x7Wedge7D1K3G1C2 : X7Evidence := .floor [(1, (1875 / 26026)), (2, (1 / 3)), (4, (2012 / 13013)), (6, (11001 / 26026)), (12, (6977 / 156156))]

def x7Wedge7D1K3G1C3 : X7Evidence := .floor [(0, (780 / 8719249)), (3, (85676000 / 124633971)), (4, (8299 / 124633971)), (12, (15578209 / 249267942)), (13, (864995 / 41544657))]

def x7Wedge7D1K3G1C4 : X7Evidence := .floor [(0, (2147245 / 25064171)), (3, (199904000 / 358270209)), (4, (41537791 / 358270209)), (12, (16876418 / 358270209)), (13, (864995 / 119423403))]

def x7Wedge7D1K3G1C5 : X7Evidence := .floor [(0, (2147245 / 25064171)), (3, (199904000 / 358270209)), (4, (41537791 / 358270209)), (12, (16876418 / 358270209)), (13, (864995 / 119423403))]

def x7Wedge7D1K3G1 : ℕ → X7Evidence
  | 0 => x7Wedge7D1K3G1C0
  | 1 => x7Wedge7D1K3G1C0
  | 2 => x7Wedge7D1K3G1C0
  | 3 => x7Wedge7D1K3G1C0
  | 4 => x7Wedge7D1K3G1C0
  | 5 => x7Wedge7D1K3G1C0
  | 6 => x7Wedge7D1K3G1C0
  | 7 => x7Wedge7D1K3G1C1
  | 8 => x7Wedge7D1K3G1C2
  | 9 => x7Wedge7D1K3G1C3
  | 10 => x7Wedge7D1K3G1C4
  | 11 => x7Wedge7D1K3G1C5
  | _ => .floor []

def x7Wedge7D1K4G1C0 : X7Evidence := .floor [(0, (50625 / 351268)), (2, (4998 / 87817)), (4, (62827 / 351268)), (6, (102811 / 351268)), (10, (2499 / 175634))]

def x7Wedge7D1K4G1C1 : X7Evidence := .floor [(0, (263331 / 3042644)), (3, (367200 / 760661)), (4, (148661 / 3042644)), (6, (148661 / 3042644)), (10, (30600 / 760661))]

def x7Wedge7D1K4G1C2 : X7Evidence := .floor [(0, (263331 / 3042644)), (3, (367200 / 760661)), (4, (148661 / 3042644)), (6, (148661 / 3042644)), (10, (30600 / 760661))]

def x7Wedge7D1K4G1C3 : X7Evidence := .floor [(0, (263331 / 3042644)), (3, (367200 / 760661)), (4, (148661 / 3042644)), (6, (148661 / 3042644)), (10, (30600 / 760661))]

def x7Wedge7D1K4G1 : ℕ → X7Evidence
  | 0 => x7Wedge7D1K4G1C0
  | 1 => x7Wedge7D1K4G1C0
  | 2 => x7Wedge7D1K4G1C0
  | 3 => x7Wedge7D1K4G1C0
  | 4 => x7Wedge7D1K4G1C0
  | 5 => x7Wedge7D1K4G1C0
  | 6 => x7Wedge7D1K4G1C0
  | 7 => x7Wedge7D1K4G1C0
  | 8 => x7Wedge7D1K4G1C0
  | 9 => x7Wedge7D1K4G1C1
  | 10 => x7Wedge7D1K4G1C2
  | 11 => x7Wedge7D1K4G1C3
  | _ => .floor []

def x7Wedge7D1K5G1C0 : X7Evidence := .floor [(0, (1632627 / 187000)), (1, (6439009 / 748000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge7D1K5G1C1 : X7Evidence := .floor [(0, (1632627 / 187000)), (1, (6439009 / 748000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge7D1K5G1 : ℕ → X7Evidence
  | 0 => x7Wedge7D1K5G1C0
  | 1 => x7Wedge7D1K5G1C0
  | 2 => x7Wedge7D1K5G1C0
  | 3 => x7Wedge7D1K5G1C0
  | 4 => x7Wedge7D1K5G1C0
  | 5 => x7Wedge7D1K5G1C0
  | 6 => x7Wedge7D1K5G1C0
  | 7 => x7Wedge7D1K5G1C0
  | 8 => x7Wedge7D1K5G1C0
  | 9 => x7Wedge7D1K5G1C0
  | 10 => x7Wedge7D1K5G1C0
  | 11 => x7Wedge7D1K5G1C1
  | _ => .floor []

def x7Wedge7D2K1G2C0 : X7Evidence := .floor [(0, (1461177 / 1309)), (1, (2922881 / 2618)), (2, (1 / 2)), (6, (1 / 2)), (10, (1 / 4))]

def x7Wedge7D2K1G2C1 : X7Evidence := .floor [(0, (1272798 / 1309)), (1, (2545919 / 2618)), (2, (1 / 4)), (6, (1 / 2)), (11, (1 / 4))]

def x7Wedge7D2K1G2C2 : X7Evidence := .floor [(0, (154917 / 187)), (1, (309851 / 374)), (6, (1 / 2)), (12, (1 / 4))]

def x7Wedge7D2K1G2C3 : X7Evidence := .floor [(0, (198459 / 374)), (1, (99238 / 187)), (4, (1 / 10)), (6, (1 / 2)), (13, (1 / 5))]

def x7Wedge7D2K1G2C4 : X7Evidence := .floor [(0, (124209 / 374)), (1, (62113 / 187)), (4, (1 / 6)), (6, (1 / 2)), (14, (1 / 6))]

def x7Wedge7D2K1G2C5 : X7Evidence := .floor [(0, (498213 / 2618)), (1, (249166 / 1309)), (4, (3 / 14)), (6, (1 / 2)), (15, (1 / 7))]

def x7Wedge7D2K1G2C6 : X7Evidence := .floor [(1, (1326355 / 8564192)), (3, (4310125 / 4675671)), (4, (9414481 / 37405368)), (15, (1 / 14)), (16, (3944579 / 74810736))]

def x7Wedge7D2K1G2C7 : X7Evidence := .floor [(0, (11795 / 177860936)), (3, (8091500 / 11770209)), (4, (282493315 / 847455048)), (16, (1 / 16)), (17, (4412791 / 211863762))]

def x7Wedge7D2K1G2C8 : X7Evidence := .floor [(0, (37099 / 299200)), (3, (1 / 2)), (4, (338537791 / 891000000)), (16, (7962209 / 198000000)), (17, (4412791 / 222750000))]

def x7Wedge7D2K1G2C9 : X7Evidence := .floor [(0, (37099 / 299200)), (3, (1 / 2)), (4, (338537791 / 891000000)), (16, (7962209 / 198000000)), (17, (4412791 / 222750000))]

def x7Wedge7D2K1G2 : ℕ → X7Evidence
  | 0 => x7Wedge7D2K1G2C0
  | 1 => x7Wedge7D2K1G2C0
  | 2 => x7Wedge7D2K1G2C0
  | 3 => x7Wedge7D2K1G2C1
  | 4 => x7Wedge7D2K1G2C2
  | 5 => x7Wedge7D2K1G2C3
  | 6 => x7Wedge7D2K1G2C4
  | 7 => x7Wedge7D2K1G2C5
  | 8 => x7Wedge7D2K1G2C6
  | 9 => x7Wedge7D2K1G2C7
  | 10 => x7Wedge7D2K1G2C8
  | 11 => x7Wedge7D2K1G2C9
  | _ => .floor []

def x7Wedge7D2K1G1C0 : X7Evidence := .floor [(0, (1461177 / 1309)), (1, (2922881 / 2618)), (2, (1 / 2)), (6, (1 / 2)), (10, (1 / 4))]

def x7Wedge7D2K1G1C1 : X7Evidence := .floor [(0, (154917 / 187)), (1, (309851 / 374)), (6, (1 / 2)), (11, (1 / 4))]

def x7Wedge7D2K1G1C2 : X7Evidence := .floor [(0, (124209 / 374)), (1, (62113 / 187)), (4, (1 / 6)), (6, (1 / 2)), (12, (1 / 6))]

def x7Wedge7D2K1G1C3 : X7Evidence := .floor [(0, (62793 / 748)), (1, (62827 / 748)), (4, (1 / 4)), (6, (1 / 2)), (13, (1 / 8))]

def x7Wedge7D2K1G1C4 : X7Evidence := .floor [(1, (2059745 / 2974048)), (3, (85375 / 49203)), (4, (251857 / 1968120)), (13, (1 / 16)), (14, (121547 / 984060))]

def x7Wedge7D2K1G1C5 : X7Evidence := .floor [(0, (37099 / 299200)), (3, (1 / 2)), (4, (338537791 / 891000000)), (13, (17862209 / 356400000)), (14, (4412791 / 445500000))]

def x7Wedge7D2K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge7D2K1G1C0
  | 1 => x7Wedge7D2K1G1C0
  | 2 => x7Wedge7D2K1G1C0
  | 3 => x7Wedge7D2K1G1C1
  | 4 => x7Wedge7D2K1G1C1
  | 5 => x7Wedge7D2K1G1C2
  | 6 => x7Wedge7D2K1G1C2
  | 7 => x7Wedge7D2K1G1C3
  | 8 => x7Wedge7D2K1G1C3
  | 9 => x7Wedge7D2K1G1C4
  | 10 => x7Wedge7D2K1G1C4
  | 11 => x7Wedge7D2K1G1C5
  | _ => .floor []

def x7Wedge7D2K2G2C0 : X7Evidence := .floor [(0, (253125 / 1247972)), (4, (305567 / 1247972)), (6, (314135 / 1247972)), (10, (1071 / 623986))]

def x7Wedge7D2K2G2C1 : X7Evidence := .floor [(0, (47337777 / 235405148)), (3, (122400 / 58851287)), (4, (57382487 / 235405148)), (6, (59340887 / 235405148)), (11, (122400 / 58851287))]

def x7Wedge7D2K2G2C2 : X7Evidence := .floor [(0, (11714949 / 59041676)), (3, (856800 / 162364609)), (4, (157223809 / 649458436)), (6, (164078209 / 649458436)), (12, (428400 / 162364609))]

def x7Wedge7D2K2G2C3 : X7Evidence := .floor [(0, (184093317 / 949997708)), (3, (2570400 / 237499427)), (4, (227217827 / 949997708)), (6, (240926627 / 949997708)), (13, (856800 / 237499427))]

def x7Wedge7D2K2G2C4 : X7Evidence := .floor [(0, (27614439 / 150269636)), (3, (856800 / 37567409)), (4, (34997009 / 150269636)), (6, (38424209 / 150269636)), (14, (214200 / 37567409))]

def x7Wedge7D2K2G2C5 : X7Evidence := .floor [(0, (3314439 / 21416516)), (3, (856800 / 5354129)), (4, (4840049 / 21416516)), (6, (4154609 / 21416516)), (14, (42840 / 5354129))]

def x7Wedge7D2K2G2C6 : X7Evidence := .floor [(0, (3314439 / 21416516)), (3, (856800 / 5354129)), (4, (4840049 / 21416516)), (6, (4154609 / 21416516)), (14, (42840 / 5354129))]

def x7Wedge7D2K2G2C7 : X7Evidence := .floor [(0, (3314439 / 21416516)), (3, (856800 / 5354129)), (4, (4840049 / 21416516)), (6, (4154609 / 21416516)), (14, (42840 / 5354129))]

def x7Wedge7D2K2G2 : ℕ → X7Evidence
  | 0 => x7Wedge7D2K2G2C0
  | 1 => x7Wedge7D2K2G2C0
  | 2 => x7Wedge7D2K2G2C0
  | 3 => x7Wedge7D2K2G2C0
  | 4 => x7Wedge7D2K2G2C0
  | 5 => x7Wedge7D2K2G2C1
  | 6 => x7Wedge7D2K2G2C2
  | 7 => x7Wedge7D2K2G2C3
  | 8 => x7Wedge7D2K2G2C4
  | 9 => x7Wedge7D2K2G2C5
  | 10 => x7Wedge7D2K2G2C6
  | 11 => x7Wedge7D2K2G2C7
  | _ => .floor []

def x7Wedge7D2K2G1C0 : X7Evidence := .floor [(0, (253125 / 1247972)), (4, (305567 / 1247972)), (6, (314135 / 1247972)), (10, (1071 / 623986))]

def x7Wedge7D2K2G1C1 : X7Evidence := .floor [(0, (11714949 / 59041676)), (3, (856800 / 162364609)), (4, (157223809 / 649458436)), (6, (164078209 / 649458436)), (11, (428400 / 162364609))]

def x7Wedge7D2K2G1C2 : X7Evidence := .floor [(0, (27614439 / 150269636)), (3, (856800 / 37567409)), (4, (34997009 / 150269636)), (6, (38424209 / 150269636)), (12, (214200 / 37567409))]

def x7Wedge7D2K2G1C3 : X7Evidence := .floor [(0, (3314439 / 21416516)), (3, (856800 / 5354129)), (4, (4840049 / 21416516)), (6, (4154609 / 21416516)), (12, (42840 / 5354129))]

def x7Wedge7D2K2G1C4 : X7Evidence := .floor [(0, (3314439 / 21416516)), (3, (856800 / 5354129)), (4, (4840049 / 21416516)), (6, (4154609 / 21416516)), (12, (42840 / 5354129))]

def x7Wedge7D2K2G1 : ℕ → X7Evidence
  | 0 => x7Wedge7D2K2G1C0
  | 1 => x7Wedge7D2K2G1C0
  | 2 => x7Wedge7D2K2G1C0
  | 3 => x7Wedge7D2K2G1C0
  | 4 => x7Wedge7D2K2G1C0
  | 5 => x7Wedge7D2K2G1C1
  | 6 => x7Wedge7D2K2G1C1
  | 7 => x7Wedge7D2K2G1C2
  | 8 => x7Wedge7D2K2G1C2
  | 9 => x7Wedge7D2K2G1C3
  | 10 => x7Wedge7D2K2G1C3
  | 11 => x7Wedge7D2K2G1C4
  | _ => .floor []

def x7Wedge7D3K1G3C0 : X7Evidence := .floor [(0, (143763 / 187)), (1, (431221 / 561)), (6, (1 / 3)), (10, (1 / 6))]

def x7Wedge7D3K1G3C1 : X7Evidence := .floor [(0, (81888 / 187)), (1, (245596 / 561)), (4, (1 / 9)), (6, (1 / 3)), (11, (1 / 9))]

def x7Wedge7D3K1G3C2 : X7Evidence := .floor [(0, (101901 / 374)), (1, (305567 / 1122)), (4, (1 / 6)), (6, (1 / 3)), (12, (1 / 12))]

def x7Wedge7D3K1G3C3 : X7Evidence := .floor [(0, (32388 / 187)), (1, (97096 / 561)), (4, (1 / 5)), (6, (1 / 3)), (13, (1 / 15))]

def x7Wedge7D3K1G3C4 : X7Evidence := .floor [(0, (20013 / 187)), (1, (59971 / 561)), (4, (2 / 9)), (6, (1 / 3)), (14, (1 / 18))]

def x7Wedge7D3K1G3C5 : X7Evidence := .floor [(0, (78216 / 1309)), (1, (234172 / 3927)), (4, (5 / 21)), (6, (1 / 3)), (15, (1 / 21))]

def x7Wedge7D3K1G3C6 : X7Evidence := .floor [(1, (175495 / 2141048)), (3, (3794500 / 4675671)), (4, (1887817 / 9351342)), (15, (1 / 21)), (16, (338693 / 18702684))]

def x7Wedge7D3K1G3C7 : X7Evidence := .floor [(0, (1033 / 74800)), (3, (2 / 3)), (4, (54778597 / 222750000)), (15, (908903 / 55687500)), (16, (12200179 / 445500000))]

def x7Wedge7D3K1G3C8 : X7Evidence := .floor [(0, (1033 / 74800)), (3, (2 / 3)), (4, (54778597 / 222750000)), (15, (908903 / 55687500)), (16, (12200179 / 445500000))]

def x7Wedge7D3K1G3C9 : X7Evidence := .floor [(0, (1033 / 74800)), (3, (2 / 3)), (4, (54778597 / 222750000)), (15, (908903 / 55687500)), (16, (12200179 / 445500000))]

def x7Wedge7D3K1G3 : ℕ → X7Evidence
  | 0 => x7Wedge7D3K1G3C0
  | 1 => x7Wedge7D3K1G3C0
  | 2 => x7Wedge7D3K1G3C0
  | 3 => x7Wedge7D3K1G3C1
  | 4 => x7Wedge7D3K1G3C2
  | 5 => x7Wedge7D3K1G3C3
  | 6 => x7Wedge7D3K1G3C4
  | 7 => x7Wedge7D3K1G3C5
  | 8 => x7Wedge7D3K1G3C6
  | 9 => x7Wedge7D3K1G3C7
  | 10 => x7Wedge7D3K1G3C8
  | 11 => x7Wedge7D3K1G3C9
  | _ => .floor []

def x7Wedge7D3K1G1C0 : X7Evidence := .floor [(0, (81888 / 187)), (1, (245596 / 561)), (4, (1 / 9)), (6, (1 / 3)), (10, (1 / 9))]

def x7Wedge7D3K1G1C1 : X7Evidence := .floor [(0, (20013 / 187)), (1, (59971 / 561)), (4, (2 / 9)), (6, (1 / 3)), (11, (1 / 18))]

def x7Wedge7D3K1G1C2 : X7Evidence := .floor [(0, (363676 / 3923403)), (3, (1523200 / 35310627)), (4, (79345063 / 317795643)), (6, (1 / 3)), (12, (13293409 / 317795643))]

def x7Wedge7D3K1G1C3 : X7Evidence := .floor [(0, (6273411 / 31121827)), (3, (8758400 / 93365481)), (4, (253509625 / 840289329)), (6, (5942806 / 31121827)), (12, (13293409 / 840289329))]

def x7Wedge7D3K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge7D3K1G1C0
  | 1 => x7Wedge7D3K1G1C0
  | 2 => x7Wedge7D3K1G1C0
  | 3 => x7Wedge7D3K1G1C0
  | 4 => x7Wedge7D3K1G1C1
  | 5 => x7Wedge7D3K1G1C1
  | 6 => x7Wedge7D3K1G1C1
  | 7 => x7Wedge7D3K1G1C2
  | 8 => x7Wedge7D3K1G1C2
  | 9 => x7Wedge7D3K1G1C2
  | 10 => x7Wedge7D3K1G1C3
  | 11 => x7Wedge7D3K1G1C3
  | _ => .floor []

def x7Wedge7D4K1G4C0 : X7Evidence := .floor [(0, (1196973 / 5897452)), (3, (95200 / 39807801)), (4, (39427001 / 159231204)), (6, (1 / 4)), (10, (47600 / 39807801))]

def x7Wedge7D4K1G4C1 : X7Evidence := .floor [(0, (6272757 / 31077068)), (3, (95200 / 23307801)), (4, (69161803 / 279693612)), (6, (1 / 4)), (11, (95200 / 69923403))]

def x7Wedge7D4K1G4C2 : X7Evidence := .floor [(0, (1340919 / 6692356)), (3, (5600 / 885753)), (4, (874553 / 3543012)), (6, (1 / 4)), (12, (1400 / 885753))]

def x7Wedge7D4K1G4C3 : X7Evidence := .floor [(0, (296973 / 1497452)), (3, (95200 / 10107801)), (4, (9955481 / 40431204)), (6, (1 / 4)), (13, (19040 / 10107801))]

def x7Wedge7D4K1G4C4 : X7Evidence := .floor [(0, (253251 / 1296724)), (3, (13600 / 972543)), (4, (2863229 / 11670516)), (6, (1 / 4)), (14, (6800 / 2917629))]

def x7Wedge7D4K1G4C5 : X7Evidence := .floor [(0, (2636433 / 13846492)), (3, (666400 / 31154607)), (4, (30393007 / 124618428)), (6, (1 / 4)), (15, (95200 / 31154607))]

def x7Wedge7D4K1G4C6 : X7Evidence := .floor [(1, (779585 / 17128384)), (3, (7073375 / 9351342)), (4, (13239323 / 74810736)), (15, (1 / 28)), (16, (119737 / 149621472))]

def x7Wedge7D4K1G4C7 : X7Evidence := .floor [(1, (24703 / 598400)), (3, (3 / 4)), (4, (8856391 / 49500000)), (15, (424859 / 12375000)), (16, (119737 / 99000000))]

def x7Wedge7D4K1G4C8 : X7Evidence := .floor [(1, (24703 / 598400)), (3, (3 / 4)), (4, (8856391 / 49500000)), (15, (424859 / 12375000)), (16, (119737 / 99000000))]

def x7Wedge7D4K1G4C9 : X7Evidence := .floor [(1, (24703 / 598400)), (3, (3 / 4)), (4, (8856391 / 49500000)), (15, (424859 / 12375000)), (16, (119737 / 99000000))]

def x7Wedge7D4K1G4 : ℕ → X7Evidence
  | 0 => x7Wedge7D4K1G4C0
  | 1 => x7Wedge7D4K1G4C0
  | 2 => x7Wedge7D4K1G4C0
  | 3 => x7Wedge7D4K1G4C1
  | 4 => x7Wedge7D4K1G4C2
  | 5 => x7Wedge7D4K1G4C3
  | 6 => x7Wedge7D4K1G4C4
  | 7 => x7Wedge7D4K1G4C5
  | 8 => x7Wedge7D4K1G4C6
  | 9 => x7Wedge7D4K1G4C7
  | 10 => x7Wedge7D4K1G4C8
  | 11 => x7Wedge7D4K1G4C9
  | _ => .floor []

def x7Wedge7D4K1G1C0 : X7Evidence := .floor [(0, (1340919 / 6692356)), (3, (5600 / 885753)), (4, (874553 / 3543012)), (6, (1 / 4)), (10, (1400 / 885753))]

def x7Wedge7D4K1G1C1 : X7Evidence := .floor [(0, (2181 / 12044)), (3, (95200 / 2682801)), (4, (2587601 / 10731204)), (6, (1 / 4)), (11, (11900 / 2682801))]

def x7Wedge7D4K1G1C2 : X7Evidence := .floor [(0, (11968317 / 74987308)), (3, (2570400 / 18746827)), (4, (17890027 / 74987308)), (6, (15319627 / 74987308)), (11, (107100 / 18746827))]

def x7Wedge7D4K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge7D4K1G1C0
  | 1 => x7Wedge7D4K1G1C0
  | 2 => x7Wedge7D4K1G1C0
  | 3 => x7Wedge7D4K1G1C0
  | 4 => x7Wedge7D4K1G1C0
  | 5 => x7Wedge7D4K1G1C1
  | 6 => x7Wedge7D4K1G1C1
  | 7 => x7Wedge7D4K1G1C1
  | 8 => x7Wedge7D4K1G1C1
  | 9 => x7Wedge7D4K1G1C2
  | 10 => x7Wedge7D4K1G1C2
  | 11 => x7Wedge7D4K1G1C2
  | _ => .floor []

def x7Wedge7D4K1G2C0 : X7Evidence := .floor [(0, (1196973 / 5897452)), (3, (95200 / 39807801)), (4, (39427001 / 159231204)), (6, (1 / 4)), (10, (47600 / 39807801))]

def x7Wedge7D4K1G2C1 : X7Evidence := .floor [(0, (1340919 / 6692356)), (3, (5600 / 885753)), (4, (874553 / 3543012)), (6, (1 / 4)), (11, (1400 / 885753))]

def x7Wedge7D4K1G2C2 : X7Evidence := .floor [(0, (253251 / 1296724)), (3, (13600 / 972543)), (4, (2863229 / 11670516)), (6, (1 / 4)), (12, (6800 / 2917629))]

def x7Wedge7D4K1G2C3 : X7Evidence := .floor [(0, (2181 / 12044)), (3, (95200 / 2682801)), (4, (2587601 / 10731204)), (6, (1 / 4)), (13, (11900 / 2682801))]

def x7Wedge7D4K1G2C4 : X7Evidence := .floor [(0, (11968317 / 74987308)), (3, (2570400 / 18746827)), (4, (17890027 / 74987308)), (6, (15319627 / 74987308)), (13, (107100 / 18746827))]

def x7Wedge7D4K1G2C5 : X7Evidence := .floor [(0, (11968317 / 74987308)), (3, (2570400 / 18746827)), (4, (17890027 / 74987308)), (6, (15319627 / 74987308)), (13, (107100 / 18746827))]

def x7Wedge7D4K1G2 : ℕ → X7Evidence
  | 0 => x7Wedge7D4K1G2C0
  | 1 => x7Wedge7D4K1G2C0
  | 2 => x7Wedge7D4K1G2C0
  | 3 => x7Wedge7D4K1G2C1
  | 4 => x7Wedge7D4K1G2C1
  | 5 => x7Wedge7D4K1G2C2
  | 6 => x7Wedge7D4K1G2C2
  | 7 => x7Wedge7D4K1G2C3
  | 8 => x7Wedge7D4K1G2C3
  | 9 => x7Wedge7D4K1G2C4
  | 10 => x7Wedge7D4K1G2C4
  | 11 => x7Wedge7D4K1G2C5
  | _ => .floor []

def x7Wedge7D5K1G5C0 : X7Evidence := .floor [(0, (1632627 / 187000)), (1, (6439009 / 748000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge7D5K1G5C1 : X7Evidence := .floor [(0, (1632627 / 187000)), (1, (6439009 / 748000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge7D5K1G5C2 : X7Evidence := .floor [(0, (1632627 / 187000)), (1, (6439009 / 748000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge7D5K1G5C3 : X7Evidence := .floor [(0, (1632627 / 187000)), (1, (6439009 / 748000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge7D5K1G5C4 : X7Evidence := .floor [(0, (1632627 / 187000)), (1, (6439009 / 748000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge7D5K1G5C5 : X7Evidence := .floor [(0, (1632627 / 187000)), (1, (6439009 / 748000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge7D5K1G5C6 : X7Evidence := .floor [(0, (1632627 / 187000)), (1, (6439009 / 748000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge7D5K1G5C7 : X7Evidence := .floor [(0, (1632627 / 187000)), (1, (6439009 / 748000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge7D5K1G5C8 : X7Evidence := .floor [(0, (1632627 / 187000)), (1, (6439009 / 748000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge7D5K1G5C9 : X7Evidence := .floor [(0, (1632627 / 187000)), (1, (6439009 / 748000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge7D5K1G5 : ℕ → X7Evidence
  | 0 => x7Wedge7D5K1G5C0
  | 1 => x7Wedge7D5K1G5C0
  | 2 => x7Wedge7D5K1G5C0
  | 3 => x7Wedge7D5K1G5C1
  | 4 => x7Wedge7D5K1G5C2
  | 5 => x7Wedge7D5K1G5C3
  | 6 => x7Wedge7D5K1G5C4
  | 7 => x7Wedge7D5K1G5C5
  | 8 => x7Wedge7D5K1G5C6
  | 9 => x7Wedge7D5K1G5C7
  | 10 => x7Wedge7D5K1G5C8
  | 11 => x7Wedge7D5K1G5C9
  | _ => .floor []

def x7Wedge7D5K1G1C0 : X7Evidence := .floor [(0, (1632627 / 187000)), (1, (6439009 / 748000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge7D5K1G1C1 : X7Evidence := .floor [(0, (1632627 / 187000)), (1, (6439009 / 748000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge7D5K1G1C2 : X7Evidence := .floor [(0, (1632627 / 187000)), (1, (6439009 / 748000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge7D5K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge7D5K1G1C0
  | 1 => x7Wedge7D5K1G1C0
  | 2 => x7Wedge7D5K1G1C0
  | 3 => x7Wedge7D5K1G1C0
  | 4 => x7Wedge7D5K1G1C0
  | 5 => x7Wedge7D5K1G1C0
  | 6 => x7Wedge7D5K1G1C1
  | 7 => x7Wedge7D5K1G1C1
  | 8 => x7Wedge7D5K1G1C1
  | 9 => x7Wedge7D5K1G1C1
  | 10 => x7Wedge7D5K1G1C1
  | 11 => x7Wedge7D5K1G1C2
  | _ => .floor []

def x7Wedge7Cases : X7Type → ℕ → X7Evidence
  | ⟨1, 1, 0⟩ => x7Wedge7D1K1G1
  | ⟨1, 2, 0⟩ => x7Wedge7D1K2G1
  | ⟨1, 3, 0⟩ => x7Wedge7D1K3G1
  | ⟨1, 4, 0⟩ => x7Wedge7D1K4G1
  | ⟨1, 5, 0⟩ => x7Wedge7D1K5G1
  | ⟨2, 1, 0⟩ => x7Wedge7D2K1G2
  | ⟨2, 1, 1⟩ => x7Wedge7D2K1G1
  | ⟨2, 2, 0⟩ => x7Wedge7D2K2G2
  | ⟨2, 2, 1⟩ => x7Wedge7D2K2G1
  | ⟨3, 1, 0⟩ => x7Wedge7D3K1G3
  | ⟨3, 1, 1⟩ => x7Wedge7D3K1G1
  | ⟨3, 1, 2⟩ => x7Wedge7D3K1G1
  | ⟨4, 1, 0⟩ => x7Wedge7D4K1G4
  | ⟨4, 1, 1⟩ => x7Wedge7D4K1G1
  | ⟨4, 1, 2⟩ => x7Wedge7D4K1G2
  | ⟨4, 1, 3⟩ => x7Wedge7D4K1G1
  | ⟨5, 1, 0⟩ => x7Wedge7D5K1G5
  | ⟨5, 1, 1⟩ => x7Wedge7D5K1G1
  | ⟨5, 1, 2⟩ => x7Wedge7D5K1G1
  | ⟨5, 1, 3⟩ => x7Wedge7D5K1G1
  | ⟨5, 1, 4⟩ => x7Wedge7D5K1G1
  | _ => fun _ => .floor []

theorem x7Wedge7Cases_ok : ∀ ty ∈ x7Types, ∀ q ≤ 11,
    (x7Wedge7Cases ty q).ok x7Wedge7Cell ty q = true := by
  intro ty hty q hq
  simp only [x7Types, List.mem_cons, List.not_mem_nil, or_false] at hty
  rcases hty with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> interval_cases q <;> decide +kernel

def x7Wedge7Strip : X7Strip x7Types := ⟨x7Wedge7Cell, x7Wedge7Cases, x7Wedge7Cases_ok⟩

end Erdos361.Certificates.Row24Signed
