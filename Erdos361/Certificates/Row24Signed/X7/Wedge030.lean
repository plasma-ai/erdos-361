module

public import Erdos361.Certificates.Row24Signed.X7Checker
import Mathlib.Tactic.IntervalCases

/-! # Donor cuts for the lower packing wedge -/

@[expose] public section

namespace Erdos361.Certificates.Row24Signed

def x7Wedge30Cell : Cell := ⟨(7483 / 16875), (8983 / 20250), (-1 / 8), (1 / 2), (211233 / 4250000), (1539 / 13600), 0⟩

def x7Wedge30D1K1G1C0 : X7Evidence := .floor [(0, (803525 / 374)), (1, (803355 / 374)), (2, 2), (6, 1), (10, (1 / 2))]

def x7Wedge30D1K1G1C1 : X7Evidence := .floor [(0, (2782845 / 1496)), (1, (2782539 / 1496)), (2, (3 / 2)), (6, 1), (11, (1 / 2))]

def x7Wedge30D1K1G1C2 : X7Evidence := .floor [(0, (1175795 / 748)), (1, (1175829 / 748)), (2, 1), (6, 1), (12, (1 / 2))]

def x7Wedge30D1K1G1C3 : X7Evidence := .floor [(0, (1920335 / 1496)), (1, (1920777 / 1496)), (2, (1 / 2)), (6, 1), (13, (1 / 2))]

def x7Wedge30D1K1G1C4 : X7Evidence := .floor [(0, (186135 / 187)), (1, (186237 / 187)), (6, 1), (14, (1 / 2))]

def x7Wedge30D1K1G1C5 : X7Evidence := .floor [(0, (746070 / 1309)), (1, (746784 / 1309)), (4, (1 / 7)), (6, 1), (15, (3 / 7))]

def x7Wedge30D1K1G1C6 : X7Evidence := .floor [(0, (267760 / 865249)), (3, (33476000 / 26110161)), (4, (10281115 / 26110161)), (15, (1 / 7)), (16, (4184500 / 26110161))]

def x7Wedge30D1K1G1C7 : X7Evidence := .floor [(0, (23431615 / 75594376)), (3, (2130500 / 1667523)), (4, (27979121 / 60030828)), (16, (1 / 8)), (17, (2130500 / 15007707))]

def x7Wedge30D1K1G1C8 : X7Evidence := .floor [(0, (10 / 649)), (3, (68000 / 17523)), (4, (29 / 17523)), (17, (1 / 9)), (18, (6800 / 17523))]

def x7Wedge30D1K1G1C9 : X7Evidence := .floor [(0, (5 / 11)), (4, (28909 / 37125)), (17, (791 / 7425)), (18, (17 / 4125))]

def x7Wedge30D1K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge30D1K1G1C0
  | 1 => x7Wedge30D1K1G1C0
  | 2 => x7Wedge30D1K1G1C0
  | 3 => x7Wedge30D1K1G1C1
  | 4 => x7Wedge30D1K1G1C2
  | 5 => x7Wedge30D1K1G1C3
  | 6 => x7Wedge30D1K1G1C4
  | 7 => x7Wedge30D1K1G1C5
  | 8 => x7Wedge30D1K1G1C6
  | 9 => x7Wedge30D1K1G1C7
  | 10 => x7Wedge30D1K1G1C8
  | 11 => x7Wedge30D1K1G1C9
  | _ => .floor []

def x7Wedge30D1K2G1C0 : X7Evidence := .floor [(0, (354375 / 826496)), (2, 1), (4, (349333 / 826496)), (6, (434553 / 826496)), (10, (21305 / 826496))]

def x7Wedge30D1K2G1C1 : X7Evidence := .floor [(0, (555345 / 1496)), (1, (555039 / 1496)), (2, (5 / 6)), (6, (2 / 3)), (11, (1 / 6))]

def x7Wedge30D1K2G1C2 : X7Evidence := .floor [(0, (308695 / 1122)), (1, (102853 / 374)), (2, (2 / 3)), (6, (2 / 3)), (12, (1 / 6))]

def x7Wedge30D1K2G1C3 : X7Evidence := .floor [(0, (803525 / 4488)), (1, (267785 / 1496)), (2, (1 / 2)), (6, (2 / 3)), (13, (1 / 6))]

def x7Wedge30D1K2G1C4 : X7Evidence := .floor [(0, (62045 / 748)), (1, (62079 / 748)), (2, (1 / 3)), (6, (2 / 3)), (14, (1 / 6))]

def x7Wedge30D1K2G1C5 : X7Evidence := .floor [(0, (2285955 / 6314242)), (3, (1118000 / 1367523)), (4, (2907866 / 25071255)), (14, (11808661 / 150427530)), (15, (3723431 / 75213765))]

def x7Wedge30D1K2G1C6 : X7Evidence := .floor [(0, (68270965 / 168322066)), (3, (57818000 / 133667523)), (4, (13262159 / 44555841)), (14, (10584661 / 267335046)), (15, (3723431 / 133667523))]

def x7Wedge30D1K2G1C7 : X7Evidence := .floor [(0, (68270965 / 168322066)), (3, (57818000 / 133667523)), (4, (13262159 / 44555841)), (14, (10584661 / 267335046)), (15, (3723431 / 133667523))]

def x7Wedge30D1K2G1 : ℕ → X7Evidence
  | 0 => x7Wedge30D1K2G1C0
  | 1 => x7Wedge30D1K2G1C0
  | 2 => x7Wedge30D1K2G1C0
  | 3 => x7Wedge30D1K2G1C0
  | 4 => x7Wedge30D1K2G1C0
  | 5 => x7Wedge30D1K2G1C1
  | 6 => x7Wedge30D1K2G1C2
  | 7 => x7Wedge30D1K2G1C3
  | 8 => x7Wedge30D1K2G1C4
  | 9 => x7Wedge30D1K2G1C5
  | 10 => x7Wedge30D1K2G1C6
  | 11 => x7Wedge30D1K2G1C7
  | _ => .floor []

def x7Wedge30D1K3G1C0 : X7Evidence := .floor [(0, (5625 / 20693)), (2, (83180 / 227623)), (4, (61263 / 227623)), (6, (83180 / 227623)), (10, (21917 / 1365738))]

def x7Wedge30D1K3G1C1 : X7Evidence := .floor [(0, (3750 / 14839)), (2, (47648 / 133551)), (4, (31993 / 133551)), (6, (50779 / 133551)), (11, (3131 / 133551))]

def x7Wedge30D1K3G1C2 : X7Evidence := .floor [(0, (16875 / 83996)), (2, (1 / 3)), (4, (20081 / 125994)), (6, (105913 / 251988)), (12, (21917 / 503976))]

def x7Wedge30D1K3G1C3 : X7Evidence := .floor [(0, (7330835 / 19119254)), (3, (9542000 / 15182937)), (4, (754753 / 15182937)), (12, (1803523 / 30365874)), (13, (58265 / 5060979))]

def x7Wedge30D1K3G1C4 : X7Evidence := .floor [(0, (1331720 / 3401003)), (3, (33068000 / 59417523)), (4, (6718477 / 59417523)), (12, (3097046 / 59417523)), (13, (58265 / 19805841))]

def x7Wedge30D1K3G1C5 : X7Evidence := .floor [(0, (1331720 / 3401003)), (3, (33068000 / 59417523)), (4, (6718477 / 59417523)), (12, (3097046 / 59417523)), (13, (58265 / 19805841))]

def x7Wedge30D1K3G1 : ℕ → X7Evidence
  | 0 => x7Wedge30D1K3G1C0
  | 1 => x7Wedge30D1K3G1C0
  | 2 => x7Wedge30D1K3G1C0
  | 3 => x7Wedge30D1K3G1C0
  | 4 => x7Wedge30D1K3G1C0
  | 5 => x7Wedge30D1K3G1C0
  | 6 => x7Wedge30D1K3G1C0
  | 7 => x7Wedge30D1K3G1C1
  | 8 => x7Wedge30D1K3G1C2
  | 9 => x7Wedge30D1K3G1C3
  | 10 => x7Wedge30D1K3G1C4
  | 11 => x7Wedge30D1K3G1C5
  | _ => .floor []

def x7Wedge30D1K4G1C0 : X7Evidence := .floor [(0, (16875 / 83996)), (2, (306 / 20999)), (4, (19469 / 83996)), (6, (21917 / 83996)), (10, (153 / 41998))]

def x7Wedge30D1K4G1C1 : X7Evidence := .floor [(0, (338229 / 1381138)), (3, (91800 / 690569)), (4, (537569 / 2762276)), (6, (537569 / 2762276)), (10, (7650 / 690569))]

def x7Wedge30D1K4G1C2 : X7Evidence := .floor [(0, (338229 / 1381138)), (3, (91800 / 690569)), (4, (537569 / 2762276)), (6, (537569 / 2762276)), (10, (7650 / 690569))]

def x7Wedge30D1K4G1C3 : X7Evidence := .floor [(0, (338229 / 1381138)), (3, (91800 / 690569)), (4, (537569 / 2762276)), (6, (537569 / 2762276)), (10, (7650 / 690569))]

def x7Wedge30D1K4G1 : ℕ → X7Evidence
  | 0 => x7Wedge30D1K4G1C0
  | 1 => x7Wedge30D1K4G1C0
  | 2 => x7Wedge30D1K4G1C0
  | 3 => x7Wedge30D1K4G1C0
  | 4 => x7Wedge30D1K4G1C0
  | 5 => x7Wedge30D1K4G1C0
  | 6 => x7Wedge30D1K4G1C0
  | 7 => x7Wedge30D1K4G1C0
  | 8 => x7Wedge30D1K4G1C0
  | 9 => x7Wedge30D1K4G1C1
  | 10 => x7Wedge30D1K4G1C2
  | 11 => x7Wedge30D1K4G1C3
  | _ => .floor []

def x7Wedge30D1K5G1C0 : X7Evidence := .floor [(0, (9036209 / 748000)), (1, (4431369 / 374000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge30D1K5G1C1 : X7Evidence := .floor [(0, (9036209 / 748000)), (1, (4431369 / 374000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge30D1K5G1 : ℕ → X7Evidence
  | 0 => x7Wedge30D1K5G1C0
  | 1 => x7Wedge30D1K5G1C0
  | 2 => x7Wedge30D1K5G1C0
  | 3 => x7Wedge30D1K5G1C0
  | 4 => x7Wedge30D1K5G1C0
  | 5 => x7Wedge30D1K5G1C0
  | 6 => x7Wedge30D1K5G1C0
  | 7 => x7Wedge30D1K5G1C0
  | 8 => x7Wedge30D1K5G1C0
  | 9 => x7Wedge30D1K5G1C0
  | 10 => x7Wedge30D1K5G1C0
  | 11 => x7Wedge30D1K5G1C1
  | _ => .floor []

def x7Wedge30D2K1G2C0 : X7Evidence := .floor [(0, (1669095 / 1496)), (1, (1668789 / 1496)), (2, (1 / 2)), (6, (1 / 2)), (10, (1 / 4))]

def x7Wedge30D2K1G2C1 : X7Evidence := .floor [(0, (2906935 / 2992)), (1, (2906697 / 2992)), (2, (1 / 4)), (6, (1 / 2)), (11, (1 / 4))]

def x7Wedge30D2K1G2C2 : X7Evidence := .floor [(0, (154730 / 187)), (1, (309477 / 374)), (6, (1 / 2)), (12, (1 / 4))]

def x7Wedge30D2K1G2C3 : X7Evidence := .floor [(0, (198085 / 374)), (1, (99051 / 187)), (4, (1 / 10)), (6, (1 / 2)), (13, (1 / 5))]

def x7Wedge30D2K1G2C4 : X7Evidence := .floor [(0, (123835 / 374)), (1, (61926 / 187)), (4, (1 / 6)), (6, (1 / 2)), (14, (1 / 6))]

def x7Wedge30D2K1G2C5 : X7Evidence := .floor [(0, (495595 / 2618)), (1, (247857 / 1309)), (4, (3 / 14)), (6, (1 / 2)), (15, (1 / 7))]

def x7Wedge30D2K1G2C6 : X7Evidence := .floor [(0, (4841035 / 13843984)), (3, (24194750 / 26110161)), (4, (52321121 / 208881288)), (15, (1 / 14)), (16, (22279339 / 417762576))]

def x7Wedge30D2K1G2C7 : X7Evidence := .floor [(0, (57443855 / 151188752)), (3, (1099250 / 1667523)), (4, (40775305 / 120061656)), (16, (1 / 16)), (17, (530977 / 30015414))]

def x7Wedge30D2K1G2C8 : X7Evidence := .floor [(0, (119071 / 299200)), (3, (1 / 2)), (4, (56218477 / 148500000)), (16, (1531523 / 33000000)), (17, (530977 / 37125000))]

def x7Wedge30D2K1G2C9 : X7Evidence := .floor [(0, (119071 / 299200)), (3, (1 / 2)), (4, (56218477 / 148500000)), (16, (1531523 / 33000000)), (17, (530977 / 37125000))]

def x7Wedge30D2K1G2 : ℕ → X7Evidence
  | 0 => x7Wedge30D2K1G2C0
  | 1 => x7Wedge30D2K1G2C0
  | 2 => x7Wedge30D2K1G2C0
  | 3 => x7Wedge30D2K1G2C1
  | 4 => x7Wedge30D2K1G2C2
  | 5 => x7Wedge30D2K1G2C3
  | 6 => x7Wedge30D2K1G2C4
  | 7 => x7Wedge30D2K1G2C5
  | 8 => x7Wedge30D2K1G2C6
  | 9 => x7Wedge30D2K1G2C7
  | 10 => x7Wedge30D2K1G2C8
  | 11 => x7Wedge30D2K1G2C9
  | _ => .floor []

def x7Wedge30D2K1G1C0 : X7Evidence := .floor [(0, (1669095 / 1496)), (1, (1668789 / 1496)), (2, (1 / 2)), (6, (1 / 2)), (10, (1 / 4))]

def x7Wedge30D2K1G1C1 : X7Evidence := .floor [(0, (154730 / 187)), (1, (309477 / 374)), (6, (1 / 2)), (11, (1 / 4))]

def x7Wedge30D2K1G1C2 : X7Evidence := .floor [(0, (123835 / 374)), (1, (61926 / 187)), (4, (1 / 6)), (6, (1 / 2)), (12, (1 / 6))]

def x7Wedge30D2K1G1C3 : X7Evidence := .floor [(0, (62045 / 748)), (1, (62079 / 748)), (4, (1 / 4)), (6, (1 / 2)), (13, (1 / 8))]

def x7Wedge30D2K1G1C4 : X7Evidence := .shell [(0, (6084133 / 54400)), (1, (3020253 / 27200)), (3, (7 / 4))] [[(1, (71329 / 598400)), (3, (1 / 4))], [(0, (4726701 / 1599523)), (3, (428400 / 1599523)), (4, (29534137 / 6398092)), (5, (10339861 / 6398092)), (7, (21650599 / 3199046))], [(1, (267169 / 119680)), (3, (5 / 4)), (5, 1), (6, 1)], [(1, (10125 / 24818)), (2, (306 / 12409)), (4, (261201 / 49636)), (5, (211565 / 49636)), (7, (36615 / 24818))]]

def x7Wedge30D2K1G1C5 : X7Evidence := .floor [(0, (119071 / 299200)), (3, (1 / 2)), (4, (56218477 / 148500000)), (13, (3181523 / 59400000)), (14, (530977 / 74250000))]

def x7Wedge30D2K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge30D2K1G1C0
  | 1 => x7Wedge30D2K1G1C0
  | 2 => x7Wedge30D2K1G1C0
  | 3 => x7Wedge30D2K1G1C1
  | 4 => x7Wedge30D2K1G1C1
  | 5 => x7Wedge30D2K1G1C2
  | 6 => x7Wedge30D2K1G1C2
  | 7 => x7Wedge30D2K1G1C3
  | 8 => x7Wedge30D2K1G1C3
  | 9 => x7Wedge30D2K1G1C4
  | 10 => x7Wedge30D2K1G1C4
  | 11 => x7Wedge30D2K1G1C5
  | _ => .floor []

def x7Wedge30D2K2G2C0 : X7Evidence := .floor [(0, (84375 / 413248)), (4, (102853 / 413248)), (6, (103465 / 413248)), (10, (153 / 413248))]

def x7Wedge30D2K2G2C1 : X7Evidence := .floor [(0, (27675243 / 135634246)), (3, (30600 / 67817123)), (4, (67449923 / 271268492)), (6, (67939523 / 271268492)), (11, (30600 / 67817123))]

def x7Wedge30D2K2G2C2 : X7Evidence := .floor [(0, (10800243 / 52984646)), (3, (30600 / 26492323)), (4, (26308723 / 105969292)), (6, (26553523 / 105969292)), (12, (15300 / 26492323))]

def x7Wedge30D2K2G2C3 : X7Evidence := .floor [(0, (15525729 / 76304338)), (3, (91800 / 38152169)), (4, (37784969 / 152608676)), (6, (38274569 / 152608676)), (13, (30600 / 38152169))]

def x7Wedge30D2K2G2C4 : X7Evidence := .floor [(0, (2362743 / 11659846)), (3, (30600 / 5829923)), (4, (5738123 / 23319692)), (6, (5860523 / 23319692)), (14, (7650 / 5829923))]

def x7Wedge30D2K2G2C5 : X7Evidence := .floor [(0, (337743 / 1580326)), (3, (30600 / 790163)), (4, (771803 / 3160652)), (6, (747323 / 3160652)), (14, (1530 / 790163))]

def x7Wedge30D2K2G2C6 : X7Evidence := .floor [(0, (337743 / 1580326)), (3, (30600 / 790163)), (4, (771803 / 3160652)), (6, (747323 / 3160652)), (14, (1530 / 790163))]

def x7Wedge30D2K2G2C7 : X7Evidence := .floor [(0, (337743 / 1580326)), (3, (30600 / 790163)), (4, (771803 / 3160652)), (6, (747323 / 3160652)), (14, (1530 / 790163))]

def x7Wedge30D2K2G2 : ℕ → X7Evidence
  | 0 => x7Wedge30D2K2G2C0
  | 1 => x7Wedge30D2K2G2C0
  | 2 => x7Wedge30D2K2G2C0
  | 3 => x7Wedge30D2K2G2C0
  | 4 => x7Wedge30D2K2G2C0
  | 5 => x7Wedge30D2K2G2C1
  | 6 => x7Wedge30D2K2G2C2
  | 7 => x7Wedge30D2K2G2C3
  | 8 => x7Wedge30D2K2G2C4
  | 9 => x7Wedge30D2K2G2C5
  | 10 => x7Wedge30D2K2G2C6
  | 11 => x7Wedge30D2K2G2C7
  | _ => .floor []

def x7Wedge30D2K2G1C0 : X7Evidence := .floor [(0, (84375 / 413248)), (4, (102853 / 413248)), (6, (103465 / 413248)), (10, (153 / 413248))]

def x7Wedge30D2K2G1C1 : X7Evidence := .floor [(0, (10800243 / 52984646)), (3, (30600 / 26492323)), (4, (26308723 / 105969292)), (6, (26553523 / 105969292)), (11, (15300 / 26492323))]

def x7Wedge30D2K2G1C2 : X7Evidence := .floor [(0, (2362743 / 11659846)), (3, (30600 / 5829923)), (4, (5738123 / 23319692)), (6, (5860523 / 23319692)), (12, (7650 / 5829923))]

def x7Wedge30D2K2G1C3 : X7Evidence := .floor [(0, (337743 / 1580326)), (3, (30600 / 790163)), (4, (771803 / 3160652)), (6, (747323 / 3160652)), (12, (1530 / 790163))]

def x7Wedge30D2K2G1C4 : X7Evidence := .floor [(0, (337743 / 1580326)), (3, (30600 / 790163)), (4, (771803 / 3160652)), (6, (747323 / 3160652)), (12, (1530 / 790163))]

def x7Wedge30D2K2G1 : ℕ → X7Evidence
  | 0 => x7Wedge30D2K2G1C0
  | 1 => x7Wedge30D2K2G1C0
  | 2 => x7Wedge30D2K2G1C0
  | 3 => x7Wedge30D2K2G1C0
  | 4 => x7Wedge30D2K2G1C0
  | 5 => x7Wedge30D2K2G1C1
  | 6 => x7Wedge30D2K2G1C1
  | 7 => x7Wedge30D2K2G1C2
  | 8 => x7Wedge30D2K2G1C2
  | 9 => x7Wedge30D2K2G1C3
  | 10 => x7Wedge30D2K2G1C3
  | 11 => x7Wedge30D2K2G1C4
  | _ => .floor []

def x7Wedge30D3K1G3C0 : X7Evidence := .floor [(0, (432785 / 561)), (1, (144239 / 187)), (6, (1 / 3)), (10, (1 / 6))]

def x7Wedge30D3K1G3C1 : X7Evidence := .floor [(0, (247160 / 561)), (1, (82364 / 187)), (4, (1 / 9)), (6, (1 / 3)), (11, (1 / 9))]

def x7Wedge30D3K1G3C2 : X7Evidence := .floor [(0, (308695 / 1122)), (1, (102853 / 374)), (4, (1 / 6)), (6, (1 / 3)), (12, (1 / 12))]

def x7Wedge30D3K1G3C3 : X7Evidence := .floor [(0, (98660 / 561)), (1, (32864 / 187)), (4, (1 / 5)), (6, (1 / 3)), (13, (1 / 15))]

def x7Wedge30D3K1G3C4 : X7Evidence := .floor [(0, (61535 / 561)), (1, (20489 / 187)), (4, (2 / 9)), (6, (1 / 3)), (14, (1 / 18))]

def x7Wedge30D3K1G3C5 : X7Evidence := .floor [(0, (245120 / 3927)), (1, (81548 / 1309)), (4, (5 / 21)), (6, (1 / 3)), (15, (1 / 21))]

def x7Wedge30D3K1G3C6 : X7Evidence := .floor [(0, (1256665 / 3460996)), (3, (21101000 / 26110161)), (4, (10586297 / 52220322)), (15, (1 / 21)), (16, (1847113 / 104440644))]

def x7Wedge30D3K1G3C7 : X7Evidence := .floor [(0, (28357 / 74800)), (3, (2 / 3)), (4, (9103159 / 37125000)), (15, (178091 / 9281250)), (16, (1847113 / 74250000))]

def x7Wedge30D3K1G3C8 : X7Evidence := .floor [(0, (28357 / 74800)), (3, (2 / 3)), (4, (9103159 / 37125000)), (15, (178091 / 9281250)), (16, (1847113 / 74250000))]

def x7Wedge30D3K1G3C9 : X7Evidence := .floor [(0, (28357 / 74800)), (3, (2 / 3)), (4, (9103159 / 37125000)), (15, (178091 / 9281250)), (16, (1847113 / 74250000))]

def x7Wedge30D3K1G3 : ℕ → X7Evidence
  | 0 => x7Wedge30D3K1G3C0
  | 1 => x7Wedge30D3K1G3C0
  | 2 => x7Wedge30D3K1G3C0
  | 3 => x7Wedge30D3K1G3C1
  | 4 => x7Wedge30D3K1G3C2
  | 5 => x7Wedge30D3K1G3C3
  | 6 => x7Wedge30D3K1G3C4
  | 7 => x7Wedge30D3K1G3C5
  | 8 => x7Wedge30D3K1G3C6
  | 9 => x7Wedge30D3K1G3C7
  | 10 => x7Wedge30D3K1G3C8
  | 11 => x7Wedge30D3K1G3C9
  | _ => .floor []

def x7Wedge30D3K1G1C0 : X7Evidence := .floor [(0, (247160 / 561)), (1, (82364 / 187)), (4, (1 / 9)), (6, (1 / 3)), (10, (1 / 9))]

def x7Wedge30D3K1G1C1 : X7Evidence := .floor [(0, (61535 / 561)), (1, (20489 / 187)), (4, (2 / 9)), (6, (1 / 3)), (11, (1 / 18))]

def x7Wedge30D3K1G1C2 : X7Evidence := .floor [(0, (200072 / 1667523)), (3, (54400 / 5002569)), (4, (11563861 / 45023121)), (6, (1 / 3)), (12, (1721923 / 45023121))]

def x7Wedge30D3K1G1C3 : X7Evidence := .floor [(0, (1150414 / 4852969)), (3, (312800 / 14558907)), (4, (40232875 / 131030163)), (6, (1043682 / 4852969)), (12, (1721923 / 131030163))]

def x7Wedge30D3K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge30D3K1G1C0
  | 1 => x7Wedge30D3K1G1C0
  | 2 => x7Wedge30D3K1G1C0
  | 3 => x7Wedge30D3K1G1C0
  | 4 => x7Wedge30D3K1G1C1
  | 5 => x7Wedge30D3K1G1C1
  | 6 => x7Wedge30D3K1G1C1
  | 7 => x7Wedge30D3K1G1C2
  | 8 => x7Wedge30D3K1G1C2
  | 9 => x7Wedge30D3K1G1C2
  | 10 => x7Wedge30D3K1G1C3
  | 11 => x7Wedge30D3K1G1C3
  | _ => .floor []

def x7Wedge30D4K1G4C0 : X7Evidence := .floor [(0, (81819 / 400118)), (3, (3400 / 6601947)), (4, (6588347 / 26407788)), (6, (1 / 4)), (10, (1700 / 6601947))]

def x7Wedge30D4K1G4C1 : X7Evidence := .floor [(0, (1575027 / 7703894)), (3, (3400 / 3851947)), (4, (11528641 / 46223364)), (6, (1 / 4)), (11, (3400 / 11555841))]

def x7Wedge30D4K1G4C2 : X7Evidence := .floor [(0, (337509 / 1651298)), (3, (3400 / 2476947)), (4, (2470147 / 9907788)), (6, (1 / 4)), (12, (850 / 2476947))]

def x7Wedge30D4K1G4C3 : X7Evidence := .floor [(0, (225009 / 1101298)), (3, (3400 / 1651947)), (4, (1646507 / 6607788)), (6, (1 / 4)), (13, (680 / 1651947))]

def x7Wedge30D4K1G4C4 : X7Evidence := .floor [(0, (450027 / 2203894)), (3, (3400 / 1101947)), (4, (3292241 / 13223364)), (6, (1 / 4)), (14, (1700 / 3305841))]

def x7Wedge30D4K1G4C5 : X7Evidence := .floor [(0, (675063 / 3309086)), (3, (23800 / 4963629)), (4, (4936429 / 19854516)), (6, (1 / 4)), (15, (3400 / 4963629))]

def x7Wedge30D4K1G4C6 : X7Evidence := .floor [(0, (680103 / 1941566)), (3, (642600 / 970783)), (4, (725983 / 3883132)), (6, (113983 / 3883132)), (15, (30600 / 970783))]

def x7Wedge30D4K1G4C7 : X7Evidence := .floor [(0, (680103 / 1941566)), (3, (642600 / 970783)), (4, (725983 / 3883132)), (6, (113983 / 3883132)), (15, (30600 / 970783))]

def x7Wedge30D4K1G4C8 : X7Evidence := .floor [(0, (680103 / 1941566)), (3, (642600 / 970783)), (4, (725983 / 3883132)), (6, (113983 / 3883132)), (15, (30600 / 970783))]

def x7Wedge30D4K1G4C9 : X7Evidence := .floor [(0, (680103 / 1941566)), (3, (642600 / 970783)), (4, (725983 / 3883132)), (6, (113983 / 3883132)), (15, (30600 / 970783))]

def x7Wedge30D4K1G4 : ℕ → X7Evidence
  | 0 => x7Wedge30D4K1G4C0
  | 1 => x7Wedge30D4K1G4C0
  | 2 => x7Wedge30D4K1G4C0
  | 3 => x7Wedge30D4K1G4C1
  | 4 => x7Wedge30D4K1G4C2
  | 5 => x7Wedge30D4K1G4C3
  | 6 => x7Wedge30D4K1G4C4
  | 7 => x7Wedge30D4K1G4C5
  | 8 => x7Wedge30D4K1G4C6
  | 9 => x7Wedge30D4K1G4C7
  | 10 => x7Wedge30D4K1G4C8
  | 11 => x7Wedge30D4K1G4C9
  | _ => .floor []

def x7Wedge30D4K1G1C0 : X7Evidence := .floor [(0, (337509 / 1651298)), (3, (3400 / 2476947)), (4, (2470147 / 9907788)), (6, (1 / 4)), (10, (850 / 2476947))]

def x7Wedge30D4K1G1C1 : X7Evidence := .floor [(0, (2961 / 14542)), (3, (3400 / 414447)), (4, (411047 / 1657788)), (6, (1 / 4)), (11, (425 / 414447))]

def x7Wedge30D4K1G1C2 : X7Evidence := .floor [(0, (1181979 / 5580938)), (3, (91800 / 2790469)), (4, (2759869 / 11161876)), (6, (2668069 / 11161876)), (11, (3825 / 2790469))]

def x7Wedge30D4K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge30D4K1G1C0
  | 1 => x7Wedge30D4K1G1C0
  | 2 => x7Wedge30D4K1G1C0
  | 3 => x7Wedge30D4K1G1C0
  | 4 => x7Wedge30D4K1G1C0
  | 5 => x7Wedge30D4K1G1C1
  | 6 => x7Wedge30D4K1G1C1
  | 7 => x7Wedge30D4K1G1C1
  | 8 => x7Wedge30D4K1G1C1
  | 9 => x7Wedge30D4K1G1C2
  | 10 => x7Wedge30D4K1G1C2
  | 11 => x7Wedge30D4K1G1C2
  | _ => .floor []

def x7Wedge30D4K1G2C0 : X7Evidence := .floor [(0, (81819 / 400118)), (3, (3400 / 6601947)), (4, (6588347 / 26407788)), (6, (1 / 4)), (10, (1700 / 6601947))]

def x7Wedge30D4K1G2C1 : X7Evidence := .floor [(0, (337509 / 1651298)), (3, (3400 / 2476947)), (4, (2470147 / 9907788)), (6, (1 / 4)), (11, (850 / 2476947))]

def x7Wedge30D4K1G2C2 : X7Evidence := .floor [(0, (450027 / 2203894)), (3, (3400 / 1101947)), (4, (3292241 / 13223364)), (6, (1 / 4)), (12, (1700 / 3305841))]

def x7Wedge30D4K1G2C3 : X7Evidence := .floor [(0, (2961 / 14542)), (3, (3400 / 414447)), (4, (411047 / 1657788)), (6, (1 / 4)), (13, (425 / 414447))]

def x7Wedge30D4K1G2C4 : X7Evidence := .floor [(0, (1181979 / 5580938)), (3, (91800 / 2790469)), (4, (2759869 / 11161876)), (6, (2668069 / 11161876)), (13, (3825 / 2790469))]

def x7Wedge30D4K1G2C5 : X7Evidence := .floor [(0, (1181979 / 5580938)), (3, (91800 / 2790469)), (4, (2759869 / 11161876)), (6, (2668069 / 11161876)), (13, (3825 / 2790469))]

def x7Wedge30D4K1G2 : ℕ → X7Evidence
  | 0 => x7Wedge30D4K1G2C0
  | 1 => x7Wedge30D4K1G2C0
  | 2 => x7Wedge30D4K1G2C0
  | 3 => x7Wedge30D4K1G2C1
  | 4 => x7Wedge30D4K1G2C1
  | 5 => x7Wedge30D4K1G2C2
  | 6 => x7Wedge30D4K1G2C2
  | 7 => x7Wedge30D4K1G2C3
  | 8 => x7Wedge30D4K1G2C3
  | 9 => x7Wedge30D4K1G2C4
  | 10 => x7Wedge30D4K1G2C4
  | 11 => x7Wedge30D4K1G2C5
  | _ => .floor []

def x7Wedge30D5K1G5C0 : X7Evidence := .floor [(0, (9036209 / 748000)), (1, (4431369 / 374000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge30D5K1G5C1 : X7Evidence := .floor [(0, (9036209 / 748000)), (1, (4431369 / 374000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge30D5K1G5C2 : X7Evidence := .floor [(0, (9036209 / 748000)), (1, (4431369 / 374000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge30D5K1G5C3 : X7Evidence := .floor [(0, (9036209 / 748000)), (1, (4431369 / 374000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge30D5K1G5C4 : X7Evidence := .floor [(0, (9036209 / 748000)), (1, (4431369 / 374000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge30D5K1G5C5 : X7Evidence := .floor [(0, (9036209 / 748000)), (1, (4431369 / 374000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge30D5K1G5C6 : X7Evidence := .floor [(0, (9036209 / 748000)), (1, (4431369 / 374000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge30D5K1G5C7 : X7Evidence := .floor [(0, (9036209 / 748000)), (1, (4431369 / 374000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge30D5K1G5C8 : X7Evidence := .floor [(0, (9036209 / 748000)), (1, (4431369 / 374000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge30D5K1G5C9 : X7Evidence := .floor [(0, (9036209 / 748000)), (1, (4431369 / 374000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge30D5K1G5 : ℕ → X7Evidence
  | 0 => x7Wedge30D5K1G5C0
  | 1 => x7Wedge30D5K1G5C0
  | 2 => x7Wedge30D5K1G5C0
  | 3 => x7Wedge30D5K1G5C1
  | 4 => x7Wedge30D5K1G5C2
  | 5 => x7Wedge30D5K1G5C3
  | 6 => x7Wedge30D5K1G5C4
  | 7 => x7Wedge30D5K1G5C5
  | 8 => x7Wedge30D5K1G5C6
  | 9 => x7Wedge30D5K1G5C7
  | 10 => x7Wedge30D5K1G5C8
  | 11 => x7Wedge30D5K1G5C9
  | _ => .floor []

def x7Wedge30D5K1G1C0 : X7Evidence := .floor [(0, (9036209 / 748000)), (1, (4431369 / 374000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge30D5K1G1C1 : X7Evidence := .floor [(0, (9036209 / 748000)), (1, (4431369 / 374000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge30D5K1G1C2 : X7Evidence := .floor [(0, (9036209 / 748000)), (1, (4431369 / 374000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge30D5K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge30D5K1G1C0
  | 1 => x7Wedge30D5K1G1C0
  | 2 => x7Wedge30D5K1G1C0
  | 3 => x7Wedge30D5K1G1C0
  | 4 => x7Wedge30D5K1G1C0
  | 5 => x7Wedge30D5K1G1C0
  | 6 => x7Wedge30D5K1G1C1
  | 7 => x7Wedge30D5K1G1C1
  | 8 => x7Wedge30D5K1G1C1
  | 9 => x7Wedge30D5K1G1C1
  | 10 => x7Wedge30D5K1G1C1
  | 11 => x7Wedge30D5K1G1C2
  | _ => .floor []

def x7Wedge30Cases : X7Type → ℕ → X7Evidence
  | ⟨1, 1, 0⟩ => x7Wedge30D1K1G1
  | ⟨1, 2, 0⟩ => x7Wedge30D1K2G1
  | ⟨1, 3, 0⟩ => x7Wedge30D1K3G1
  | ⟨1, 4, 0⟩ => x7Wedge30D1K4G1
  | ⟨1, 5, 0⟩ => x7Wedge30D1K5G1
  | ⟨2, 1, 0⟩ => x7Wedge30D2K1G2
  | ⟨2, 1, 1⟩ => x7Wedge30D2K1G1
  | ⟨2, 2, 0⟩ => x7Wedge30D2K2G2
  | ⟨2, 2, 1⟩ => x7Wedge30D2K2G1
  | ⟨3, 1, 0⟩ => x7Wedge30D3K1G3
  | ⟨3, 1, 1⟩ => x7Wedge30D3K1G1
  | ⟨3, 1, 2⟩ => x7Wedge30D3K1G1
  | ⟨4, 1, 0⟩ => x7Wedge30D4K1G4
  | ⟨4, 1, 1⟩ => x7Wedge30D4K1G1
  | ⟨4, 1, 2⟩ => x7Wedge30D4K1G2
  | ⟨4, 1, 3⟩ => x7Wedge30D4K1G1
  | ⟨5, 1, 0⟩ => x7Wedge30D5K1G5
  | ⟨5, 1, 1⟩ => x7Wedge30D5K1G1
  | ⟨5, 1, 2⟩ => x7Wedge30D5K1G1
  | ⟨5, 1, 3⟩ => x7Wedge30D5K1G1
  | ⟨5, 1, 4⟩ => x7Wedge30D5K1G1
  | _ => fun _ => .floor []

theorem x7Wedge30Cases_ok : ∀ ty ∈ x7Types, ∀ q ≤ 11,
    (x7Wedge30Cases ty q).ok x7Wedge30Cell ty q = true := by
  intro ty hty q hq
  simp only [x7Types, List.mem_cons, List.not_mem_nil, or_false] at hty
  rcases hty with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> interval_cases q <;> decide +kernel

def x7Wedge30Strip : X7Strip x7Types := ⟨x7Wedge30Cell, x7Wedge30Cases, x7Wedge30Cases_ok⟩

end Erdos361.Certificates.Row24Signed
