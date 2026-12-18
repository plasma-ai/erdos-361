module

public import Erdos361.Certificates.Row24Signed.X7Checker
import Mathlib.Tactic.IntervalCases

/-! # Donor cuts for the lower packing reduction -/

@[expose] public section

namespace Erdos361.Certificates.Row24Signed

def x7Reduce16Cell : Cell := ⟨(339 / 770), (36989 / 84000), (18 / 77), (-24 / 77), (-1546557 / 4937500), (18711 / 19750), 0⟩

def x7Reduce16D1K2G1C0 : X7Evidence := .floor [(1, (18000 / 47011)), (2, 1), (4, (139121 / 329077)), (6, (173011 / 329077)), (10, (16945 / 658154))]

def x7Reduce16D1K2G1C1 : X7Evidence := .floor [(0, (1218199 / 1659)), (1, (4469600 / 6083)), (2, (5 / 6)), (6, (2 / 3)), (11, (1 / 6))]

def x7Reduce16D1K2G1C2 : X7Evidence := .floor [(0, (906067 / 1659)), (1, (3324800 / 6083)), (2, (2 / 3)), (6, (2 / 3)), (12, (1 / 6))]

def x7Reduce16D1K2G1C3 : X7Evidence := .floor [(0, (593935 / 1659)), (1, (2180000 / 6083)), (2, (1 / 2)), (6, (2 / 3)), (13, (1 / 6))]

def x7Reduce16D1K2G1C4 : X7Evidence := .floor [(0, (281803 / 1659)), (1, (1035200 / 6083)), (2, (1 / 3)), (6, (2 / 3)), (14, (1 / 6))]

def x7Reduce16D1K2G1C5 : X7Evidence := .floor [(1, (5913760 / 1966547)), (3, (7003750 / 1916761)), (5, (6223906 / 5750283)), (14, (838119 / 3833522)), (15, (2813155 / 5750283))]

def x7Reduce16D1K2G1C6 : X7Evidence := .floor [(0, (1007455 / 24335476)), (3, (5171875 / 11859694)), (4, (3655931 / 11859694)), (14, (133929 / 11859694)), (15, (89149 / 1694242))]

def x7Reduce16D1K2G1C7 : X7Evidence := .floor [(0, (1007455 / 24335476)), (3, (5171875 / 11859694)), (4, (3655931 / 11859694)), (14, (133929 / 11859694)), (15, (89149 / 1694242))]

def x7Reduce16D1K2G1 : ℕ → X7Evidence
  | 0 => x7Reduce16D1K2G1C0
  | 1 => x7Reduce16D1K2G1C0
  | 2 => x7Reduce16D1K2G1C0
  | 3 => x7Reduce16D1K2G1C0
  | 4 => x7Reduce16D1K2G1C0
  | 5 => x7Reduce16D1K2G1C1
  | 6 => x7Reduce16D1K2G1C2
  | 7 => x7Reduce16D1K2G1C3
  | 8 => x7Reduce16D1K2G1C4
  | 9 => x7Reduce16D1K2G1C5
  | 10 => x7Reduce16D1K2G1C6
  | 11 => x7Reduce16D1K2G1C7
  | _ => .floor []

def x7Reduce16D1K5G1C0 : X7Evidence := .floor [(0, (448357 / 98750)), (1, (2430624 / 543125)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce16D1K5G1C1 : X7Evidence := .floor [(0, (448357 / 98750)), (1, (2430624 / 543125)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce16D1K5G1 : ℕ → X7Evidence
  | 0 => x7Reduce16D1K5G1C0
  | 1 => x7Reduce16D1K5G1C0
  | 2 => x7Reduce16D1K5G1C0
  | 3 => x7Reduce16D1K5G1C0
  | 4 => x7Reduce16D1K5G1C0
  | 5 => x7Reduce16D1K5G1C0
  | 6 => x7Reduce16D1K5G1C0
  | 7 => x7Reduce16D1K5G1C0
  | 8 => x7Reduce16D1K5G1C0
  | 9 => x7Reduce16D1K5G1C0
  | 10 => x7Reduce16D1K5G1C0
  | 11 => x7Reduce16D1K5G1C1
  | _ => .floor []

def x7Reduce16D2K1G2C0 : X7Evidence := .floor [(0, (2423341 / 1106)), (1, (13329600 / 6083)), (2, (1 / 2)), (6, (1 / 2)), (10, (1 / 4))]

def x7Reduce16D2K1G2C1 : X7Evidence := .floor [(0, (2111209 / 1106)), (1, (11612400 / 6083)), (2, (1 / 4)), (6, (1 / 2)), (11, (1 / 4))]

def x7Reduce16D2K1G2C2 : X7Evidence := .floor [(0, (257011 / 158)), (1, (1413600 / 869)), (6, (1 / 2)), (12, (1 / 4))]

def x7Reduce16D2K1G2C3 : X7Evidence := .floor [(0, (164611 / 158)), (1, (905400 / 869)), (4, (1 / 10)), (6, (1 / 2)), (13, (1 / 5))]

def x7Reduce16D2K1G2C4 : X7Evidence := .floor [(0, (103011 / 158)), (1, (566600 / 869)), (4, (1 / 6)), (6, (1 / 2)), (14, (1 / 6))]

def x7Reduce16D2K1G2C5 : X7Evidence := .floor [(0, (59011 / 158)), (1, (324600 / 869)), (4, (3 / 14)), (6, (1 / 2)), (15, (1 / 7))]

def x7Reduce16D2K1G2C6 : X7Evidence := .floor [(0, (26011 / 158)), (1, (143100 / 869)), (4, (1 / 4)), (6, (1 / 2)), (16, (1 / 8))]

def x7Reduce16D2K1G2C7 : X7Evidence := .floor [(1, (39814210 / 55983587)), (3, (6103750 / 4960571)), (4, (25319995 / 119053704)), (16, (1 / 16)), (17, (2415643 / 29763426))]

def x7Reduce16D2K1G2C8 : X7Evidence := .floor [(1, (8321 / 434500)), (3, (1 / 2)), (4, (89040643 / 231000000)), (16, (2378071 / 154000000)), (17, (2415643 / 57750000))]

def x7Reduce16D2K1G2C9 : X7Evidence := .floor [(1, (8321 / 434500)), (3, (1 / 2)), (4, (89040643 / 231000000)), (16, (2378071 / 154000000)), (17, (2415643 / 57750000))]

def x7Reduce16D2K1G2 : ℕ → X7Evidence
  | 0 => x7Reduce16D2K1G2C0
  | 1 => x7Reduce16D2K1G2C0
  | 2 => x7Reduce16D2K1G2C0
  | 3 => x7Reduce16D2K1G2C1
  | 4 => x7Reduce16D2K1G2C2
  | 5 => x7Reduce16D2K1G2C3
  | 6 => x7Reduce16D2K1G2C4
  | 7 => x7Reduce16D2K1G2C5
  | 8 => x7Reduce16D2K1G2C6
  | 9 => x7Reduce16D2K1G2C7
  | 10 => x7Reduce16D2K1G2C8
  | 11 => x7Reduce16D2K1G2C9
  | _ => .floor []

def x7Reduce16D2K1G1C0 : X7Evidence := .floor [(0, (2423341 / 1106)), (1, (13329600 / 6083)), (2, (1 / 2)), (6, (1 / 2)), (10, (1 / 4))]

def x7Reduce16D2K1G1C1 : X7Evidence := .floor [(0, (257011 / 158)), (1, (1413600 / 869)), (6, (1 / 2)), (11, (1 / 4))]

def x7Reduce16D2K1G1C2 : X7Evidence := .floor [(0, (103011 / 158)), (1, (566600 / 869)), (4, (1 / 6)), (6, (1 / 2)), (12, (1 / 6))]

def x7Reduce16D2K1G1C3 : X7Evidence := .floor [(0, (26011 / 158)), (1, (143100 / 869)), (4, (1 / 4)), (6, (1 / 2)), (13, (1 / 8))]

def x7Reduce16D2K1G1C4 : X7Evidence := .shell [(0, (7786999 / 79000)), (1, (979872 / 9875)), (3, (7 / 4))] [[(1, (284821 / 869000)), (3, (1 / 4))], [(0, (78431507 / 44639108)), (3, (634375 / 282526)), (4, (1024811 / 282526)), (5, (177233 / 282526)), (7, (1235397 / 141263))], [(1, (569221 / 173800)), (3, (5 / 4)), (5, 1), (6, 1)], [(1, (42000 / 82351)), (2, (21693 / 164702)), (4, (437766 / 82351)), (5, (355415 / 82351)), (7, (112680 / 82351))]]

def x7Reduce16D2K1G1C5 : X7Evidence := .floor [(1, (8321 / 434500)), (3, (1 / 2)), (4, (89040643 / 231000000)), (13, (3359357 / 92400000)), (14, (2415643 / 115500000))]

def x7Reduce16D2K1G1 : ℕ → X7Evidence
  | 0 => x7Reduce16D2K1G1C0
  | 1 => x7Reduce16D2K1G1C0
  | 2 => x7Reduce16D2K1G1C0
  | 3 => x7Reduce16D2K1G1C1
  | 4 => x7Reduce16D2K1G1C1
  | 5 => x7Reduce16D2K1G1C2
  | 6 => x7Reduce16D2K1G1C2
  | 7 => x7Reduce16D2K1G1C3
  | 8 => x7Reduce16D2K1G1C3
  | 9 => x7Reduce16D2K1G1C4
  | 10 => x7Reduce16D2K1G1C4
  | 11 => x7Reduce16D2K1G1C5
  | _ => .floor []

def x7Reduce16D2K2G2C0 : X7Evidence := .floor [(0, (175 / 862)), (4, (2327 / 9482)), (6, (2385 / 9482)), (10, (29 / 18964))]

def x7Reduce16D2K2G2C1 : X7Evidence := .floor [(0, (139268591 / 693261656)), (3, (90625 / 48265052)), (4, (2948597 / 12066263)), (6, (3039222 / 12066263)), (11, (90625 / 48265052))]

def x7Reduce16D2K2G2C2 : X7Evidence := .floor [(0, (52862341 / 267649156)), (3, (90625 / 18633802)), (4, (4522513 / 18633802)), (6, (4703763 / 18633802)), (12, (90625 / 37267604))]

def x7Reduce16D2K2G2C3 : X7Evidence := .floor [(0, (72180773 / 377334968)), (3, (271875 / 26270156)), (4, (1573916 / 6567539)), (6, (1664541 / 6567539)), (13, (90625 / 26270156))]

def x7Reduce16D2K2G2C4 : X7Evidence := .floor [(0, (4829608 / 27421453)), (3, (90625 / 3818177)), (4, (1773151 / 7636354)), (6, (1954401 / 7636354)), (14, (90625 / 15272708))]

def x7Reduce16D2K2G2C5 : X7Evidence := .floor [(1, (5806280 / 16371091)), (3, (1013750 / 1186857)), (4, (356095 / 4351809)), (14, (1997857 / 52221708)), (15, (33199 / 1865061))]

def x7Reduce16D2K2G2C6 : X7Evidence := .floor [(1, (173582440 / 778664843)), (3, (148013750 / 206986857)), (4, (10022512 / 68995619)), (14, (24257711 / 827947428)), (15, (165995 / 29569551))]

def x7Reduce16D2K2G2C7 : X7Evidence := .floor [(1, (173582440 / 778664843)), (3, (148013750 / 206986857)), (4, (10022512 / 68995619)), (14, (24257711 / 827947428)), (15, (165995 / 29569551))]

def x7Reduce16D2K2G2 : ℕ → X7Evidence
  | 0 => x7Reduce16D2K2G2C0
  | 1 => x7Reduce16D2K2G2C0
  | 2 => x7Reduce16D2K2G2C0
  | 3 => x7Reduce16D2K2G2C0
  | 4 => x7Reduce16D2K2G2C0
  | 5 => x7Reduce16D2K2G2C1
  | 6 => x7Reduce16D2K2G2C2
  | 7 => x7Reduce16D2K2G2C3
  | 8 => x7Reduce16D2K2G2C4
  | 9 => x7Reduce16D2K2G2C5
  | 10 => x7Reduce16D2K2G2C6
  | 11 => x7Reduce16D2K2G2C7
  | _ => .floor []

def x7Reduce16D2K2G1C0 : X7Evidence := .floor [(0, (175 / 862)), (4, (2327 / 9482)), (6, (2385 / 9482)), (10, (29 / 18964))]

def x7Reduce16D2K2G1C1 : X7Evidence := .floor [(0, (52862341 / 267649156)), (3, (90625 / 18633802)), (4, (4522513 / 18633802)), (6, (4703763 / 18633802)), (11, (90625 / 37267604))]

def x7Reduce16D2K2G1C2 : X7Evidence := .floor [(0, (4829608 / 27421453)), (3, (90625 / 3818177)), (4, (1773151 / 7636354)), (6, (1954401 / 7636354)), (12, (90625 / 15272708))]

def x7Reduce16D2K2G1C3 : X7Evidence := .shell [(0, (7786999 / 79000)), (1, (979872 / 9875)), (3, (7 / 4))] [[(1, (284821 / 869000)), (3, (1 / 4))], [(0, (78431507 / 44639108)), (3, (634375 / 282526)), (4, (1307337 / 282526)), (5, (1024811 / 282526)), (7, (1235397 / 141263))], [(1, (147000 / 143009)), (2, (151851 / 572036)), (5, (108362 / 143009)), (6, (463674 / 143009)), (7, (1065936 / 143009))], [(1, (42000 / 82351)), (2, (21693 / 164702)), (4, (190713 / 82351)), (5, (437766 / 82351)), (7, (112680 / 82351))]]

def x7Reduce16D2K2G1C4 : X7Evidence := .floor [(1, (173582440 / 778664843)), (3, (148013750 / 206986857)), (4, (10022512 / 68995619)), (12, (8860547 / 275982476)), (13, (165995 / 59139102))]

def x7Reduce16D2K2G1 : ℕ → X7Evidence
  | 0 => x7Reduce16D2K2G1C0
  | 1 => x7Reduce16D2K2G1C0
  | 2 => x7Reduce16D2K2G1C0
  | 3 => x7Reduce16D2K2G1C0
  | 4 => x7Reduce16D2K2G1C0
  | 5 => x7Reduce16D2K2G1C1
  | 6 => x7Reduce16D2K2G1C1
  | 7 => x7Reduce16D2K2G1C2
  | 8 => x7Reduce16D2K2G1C2
  | 9 => x7Reduce16D2K2G1C3
  | 10 => x7Reduce16D2K2G1C3
  | 11 => x7Reduce16D2K2G1C4
  | _ => .floor []

def x7Reduce16D3K1G3C0 : X7Evidence := .floor [(0, (357956 / 237)), (1, (1312400 / 869)), (6, (1 / 3)), (10, (1 / 6))]

def x7Reduce16D3K1G3C1 : X7Evidence := .floor [(0, (203956 / 237)), (1, (2243200 / 2607)), (4, (1 / 9)), (6, (1 / 3)), (11, (1 / 9))]

def x7Reduce16D3K1G3C2 : X7Evidence := .floor [(0, (126956 / 237)), (1, (465400 / 869)), (4, (1 / 6)), (6, (1 / 3)), (12, (1 / 12))]

def x7Reduce16D3K1G3C3 : X7Evidence := .floor [(0, (80756 / 237)), (1, (296000 / 869)), (4, (1 / 5)), (6, (1 / 3)), (13, (1 / 15))]

def x7Reduce16D3K1G3C4 : X7Evidence := .floor [(0, (16652 / 79)), (1, (549200 / 2607)), (4, (2 / 9)), (6, (1 / 3)), (14, (1 / 18))]

def x7Reduce16D3K1G3C5 : X7Evidence := .floor [(0, (27956 / 237)), (1, (102400 / 869)), (4, (5 / 21)), (6, (1 / 3)), (15, (1 / 21))]

def x7Reduce16D3K1G3C6 : X7Evidence := .floor [(0, (11456 / 237)), (1, (41900 / 869)), (4, (1 / 4)), (6, (1 / 3)), (16, (1 / 24))]

def x7Reduce16D3K1G3C7 : X7Evidence := .floor [(1, (22662460 / 55983587)), (3, (13498750 / 14881713)), (4, (3900539 / 19842284)), (16, (1 / 24)), (17, (132504 / 4960571))]

def x7Reduce16D3K1G3C8 : X7Evidence := .floor [(1, (19232 / 108625)), (3, (2 / 3)), (4, (304922 / 1203125)), (16, (188981 / 7218750)), (17, (16563 / 1203125))]

def x7Reduce16D3K1G3C9 : X7Evidence := .floor [(1, (19232 / 108625)), (3, (2 / 3)), (4, (304922 / 1203125)), (16, (188981 / 7218750)), (17, (16563 / 1203125))]

def x7Reduce16D3K1G3 : ℕ → X7Evidence
  | 0 => x7Reduce16D3K1G3C0
  | 1 => x7Reduce16D3K1G3C0
  | 2 => x7Reduce16D3K1G3C0
  | 3 => x7Reduce16D3K1G3C1
  | 4 => x7Reduce16D3K1G3C2
  | 5 => x7Reduce16D3K1G3C3
  | 6 => x7Reduce16D3K1G3C4
  | 7 => x7Reduce16D3K1G3C5
  | 8 => x7Reduce16D3K1G3C6
  | 9 => x7Reduce16D3K1G3C7
  | 10 => x7Reduce16D3K1G3C8
  | 11 => x7Reduce16D3K1G3C9
  | _ => .floor []

def x7Reduce16D3K1G1C0 : X7Evidence := .floor [(0, (203956 / 237)), (1, (2243200 / 2607)), (4, (1 / 9)), (6, (1 / 3)), (10, (1 / 9))]

def x7Reduce16D3K1G1C1 : X7Evidence := .floor [(0, (16652 / 79)), (1, (549200 / 2607)), (4, (2 / 9)), (6, (1 / 3)), (11, (1 / 18))]

def x7Reduce16D3K1G1C2 : X7Evidence := .floor [(0, (145513 / 2653926)), (3, (90625 / 1293369)), (4, (315179 / 1293369)), (6, (1 / 3)), (12, (19324 / 431123))]

def x7Reduce16D3K1G1C3 : X7Evidence := .floor [(0, (23427593 / 179973534)), (3, (2084375 / 12529803)), (4, (3712825 / 12529803)), (6, (2089609 / 12529803)), (12, (77296 / 4176601))]

def x7Reduce16D3K1G1 : ℕ → X7Evidence
  | 0 => x7Reduce16D3K1G1C0
  | 1 => x7Reduce16D3K1G1C0
  | 2 => x7Reduce16D3K1G1C0
  | 3 => x7Reduce16D3K1G1C0
  | 4 => x7Reduce16D3K1G1C1
  | 5 => x7Reduce16D3K1G1C1
  | 6 => x7Reduce16D3K1G1C1
  | 7 => x7Reduce16D3K1G1C2
  | 8 => x7Reduce16D3K1G1C2
  | 9 => x7Reduce16D3K1G1C2
  | 10 => x7Reduce16D3K1G1C3
  | 11 => x7Reduce16D3K1G1C3
  | _ => .floor []

def x7Reduce16D4K1G4C0 : X7Evidence := .floor [(0, (17426763 / 86058808)), (3, (90625 / 41940052)), (4, (2598597 / 10485013)), (6, (1 / 4)), (10, (90625 / 83880104))]

def x7Reduce16D4K1G4C1 : X7Evidence := .floor [(0, (30061539 / 149551424)), (3, (271875 / 72882656)), (4, (9019707 / 36441328)), (6, (1 / 4)), (11, (90625 / 72882656))]

def x7Reduce16D4K1G4C2 : X7Evidence := .floor [(0, (143577 / 721507)), (3, (90625 / 15471302)), (4, (3822513 / 15471302)), (6, (1 / 4)), (12, (90625 / 61885208))]

def x7Reduce16D4K1G4C3 : X7Evidence := .floor [(0, (4095513 / 20883808)), (3, (90625 / 10177552)), (4, (1254069 / 5088776)), (6, (1 / 4)), (13, (18125 / 10177552))]

def x7Reduce16D4K1G4C4 : X7Evidence := .floor [(0, (270441 / 1411256)), (3, (9375 / 687764)), (4, (42204 / 171941)), (6, (1 / 4)), (14, (3125 / 1375528))]

def x7Reduce16D4K1G4C5 : X7Evidence := .floor [(0, (10893591 / 59286656)), (3, (90625 / 4127552)), (4, (3520983 / 14446432)), (6, (1 / 4)), (15, (90625 / 28892864))]

def x7Reduce16D4K1G4C6 : X7Evidence := .floor [(0, (1525401 / 9180116)), (3, (90625 / 2236927)), (4, (1073151 / 4473854)), (6, (1 / 4)), (16, (90625 / 17895416))]

def x7Reduce16D4K1G4C7 : X7Evidence := .floor [(1, (15174474 / 63620359)), (3, (1162125 / 1610642)), (4, (1223267 / 6442568)), (6, (30571 / 3221284)), (16, (387375 / 12885136))]

def x7Reduce16D4K1G4C8 : X7Evidence := .floor [(1, (15174474 / 63620359)), (3, (1162125 / 1610642)), (4, (1223267 / 6442568)), (6, (30571 / 3221284)), (16, (387375 / 12885136))]

def x7Reduce16D4K1G4C9 : X7Evidence := .floor [(1, (15174474 / 63620359)), (3, (1162125 / 1610642)), (4, (1223267 / 6442568)), (6, (30571 / 3221284)), (16, (387375 / 12885136))]

def x7Reduce16D4K1G4 : ℕ → X7Evidence
  | 0 => x7Reduce16D4K1G4C0
  | 1 => x7Reduce16D4K1G4C0
  | 2 => x7Reduce16D4K1G4C0
  | 3 => x7Reduce16D4K1G4C1
  | 4 => x7Reduce16D4K1G4C2
  | 5 => x7Reduce16D4K1G4C3
  | 6 => x7Reduce16D4K1G4C4
  | 7 => x7Reduce16D4K1G4C5
  | 8 => x7Reduce16D4K1G4C6
  | 9 => x7Reduce16D4K1G4C7
  | 10 => x7Reduce16D4K1G4C8
  | 11 => x7Reduce16D4K1G4C9
  | _ => .floor []

def x7Reduce16D5K1G5C0 : X7Evidence := .floor [(0, (448357 / 98750)), (1, (2430624 / 543125)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce16D5K1G5C1 : X7Evidence := .floor [(0, (448357 / 98750)), (1, (2430624 / 543125)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce16D5K1G5C2 : X7Evidence := .floor [(0, (448357 / 98750)), (1, (2430624 / 543125)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce16D5K1G5C3 : X7Evidence := .floor [(0, (448357 / 98750)), (1, (2430624 / 543125)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce16D5K1G5C4 : X7Evidence := .floor [(0, (448357 / 98750)), (1, (2430624 / 543125)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce16D5K1G5C5 : X7Evidence := .floor [(0, (448357 / 98750)), (1, (2430624 / 543125)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce16D5K1G5C6 : X7Evidence := .floor [(0, (448357 / 98750)), (1, (2430624 / 543125)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce16D5K1G5C7 : X7Evidence := .floor [(0, (448357 / 98750)), (1, (2430624 / 543125)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce16D5K1G5C8 : X7Evidence := .floor [(0, (448357 / 98750)), (1, (2430624 / 543125)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce16D5K1G5C9 : X7Evidence := .floor [(0, (448357 / 98750)), (1, (2430624 / 543125)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce16D5K1G5 : ℕ → X7Evidence
  | 0 => x7Reduce16D5K1G5C0
  | 1 => x7Reduce16D5K1G5C0
  | 2 => x7Reduce16D5K1G5C0
  | 3 => x7Reduce16D5K1G5C1
  | 4 => x7Reduce16D5K1G5C2
  | 5 => x7Reduce16D5K1G5C3
  | 6 => x7Reduce16D5K1G5C4
  | 7 => x7Reduce16D5K1G5C5
  | 8 => x7Reduce16D5K1G5C6
  | 9 => x7Reduce16D5K1G5C7
  | 10 => x7Reduce16D5K1G5C8
  | 11 => x7Reduce16D5K1G5C9
  | _ => .floor []

def x7Reduce16D5K1G1C0 : X7Evidence := .floor [(0, (448357 / 98750)), (1, (2430624 / 543125)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce16D5K1G1C1 : X7Evidence := .floor [(0, (448357 / 98750)), (1, (2430624 / 543125)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce16D5K1G1C2 : X7Evidence := .floor [(0, (448357 / 98750)), (1, (2430624 / 543125)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce16D5K1G1 : ℕ → X7Evidence
  | 0 => x7Reduce16D5K1G1C0
  | 1 => x7Reduce16D5K1G1C0
  | 2 => x7Reduce16D5K1G1C0
  | 3 => x7Reduce16D5K1G1C0
  | 4 => x7Reduce16D5K1G1C0
  | 5 => x7Reduce16D5K1G1C0
  | 6 => x7Reduce16D5K1G1C1
  | 7 => x7Reduce16D5K1G1C1
  | 8 => x7Reduce16D5K1G1C1
  | 9 => x7Reduce16D5K1G1C1
  | 10 => x7Reduce16D5K1G1C1
  | 11 => x7Reduce16D5K1G1C2
  | _ => .floor []

def x7Reduce16Cases : X7Type → ℕ → X7Evidence
  | ⟨1, 2, 0⟩ => x7Reduce16D1K2G1
  | ⟨1, 5, 0⟩ => x7Reduce16D1K5G1
  | ⟨2, 1, 0⟩ => x7Reduce16D2K1G2
  | ⟨2, 1, 1⟩ => x7Reduce16D2K1G1
  | ⟨2, 2, 0⟩ => x7Reduce16D2K2G2
  | ⟨2, 2, 1⟩ => x7Reduce16D2K2G1
  | ⟨3, 1, 0⟩ => x7Reduce16D3K1G3
  | ⟨3, 1, 1⟩ => x7Reduce16D3K1G1
  | ⟨3, 1, 2⟩ => x7Reduce16D3K1G1
  | ⟨4, 1, 0⟩ => x7Reduce16D4K1G4
  | ⟨5, 1, 0⟩ => x7Reduce16D5K1G5
  | ⟨5, 1, 1⟩ => x7Reduce16D5K1G1
  | ⟨5, 1, 2⟩ => x7Reduce16D5K1G1
  | ⟨5, 1, 3⟩ => x7Reduce16D5K1G1
  | ⟨5, 1, 4⟩ => x7Reduce16D5K1G1
  | _ => fun _ => .floor []

theorem x7Reduce16Cases_ok : ∀ ty ∈ x7NonSurvivors, ∀ q ≤ 11,
    (x7Reduce16Cases ty q).ok x7Reduce16Cell ty q = true := by
  intro ty hty q hq
  simp only [x7NonSurvivors, List.mem_cons, List.not_mem_nil, or_false] at hty
  rcases hty with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> interval_cases q <;> decide +kernel

def x7Reduce16Strip : X7Strip x7NonSurvivors := ⟨x7Reduce16Cell, x7Reduce16Cases, x7Reduce16Cases_ok⟩

end Erdos361.Certificates.Row24Signed
