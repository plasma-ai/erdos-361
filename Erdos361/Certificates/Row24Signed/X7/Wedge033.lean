module

public import Erdos361.Certificates.Row24Signed.X7Checker
import Mathlib.Tactic.IntervalCases

/-! # Donor cuts for the lower packing wedge -/

@[expose] public section

namespace Erdos361.Certificates.Row24Signed

def x7Wedge33Cell : Cell := ⟨(14983 / 33750), (22483 / 50625), (-1 / 8), (1 / 2), (422483 / 8500000), (1539 / 13600), 0⟩

def x7Wedge33D1K1G1C0 : X7Evidence := .floor [(0, (804035 / 374)), (1, (803865 / 374)), (2, 2), (6, 1), (10, (1 / 2))]

def x7Wedge33D1K1G1C1 : X7Evidence := .floor [(0, (2783763 / 1496)), (1, (2783457 / 1496)), (2, (3 / 2)), (6, 1), (11, (1 / 2))]

def x7Wedge33D1K1G1C2 : X7Evidence := .floor [(0, (1175693 / 748)), (1, (1175727 / 748)), (2, 1), (6, 1), (12, (1 / 2))]

def x7Wedge33D1K1G1C3 : X7Evidence := .floor [(0, (1919009 / 1496)), (1, (1919451 / 1496)), (2, (1 / 2)), (6, 1), (13, (1 / 2))]

def x7Wedge33D1K1G1C4 : X7Evidence := .floor [(0, (185829 / 187)), (1, (185931 / 187)), (6, 1), (14, (1 / 2))]

def x7Wedge33D1K1G1C5 : X7Evidence := .floor [(0, (743928 / 1309)), (1, (744642 / 1309)), (4, (1 / 7)), (6, 1), (15, (3 / 7))]

def x7Wedge33D1K1G1C6 : X7Evidence := .floor [(0, (3391230 / 10934077)), (3, (66476000 / 52097661)), (4, (2941945 / 7442523)), (15, (1 / 7)), (16, (8309500 / 52097661))]

def x7Wedge33D1K1G1C7 : X7Evidence := .floor [(0, (23425495 / 75197188)), (3, (4193000 / 3317523)), (4, (56029121 / 119430828)), (16, (1 / 8)), (17, (4193000 / 29857707))]

def x7Wedge33D1K1G1C8 : X7Evidence := .floor [(0, (10 / 649)), (3, (68000 / 17523)), (4, (29 / 17523)), (17, (1 / 9)), (18, (6800 / 17523))]

def x7Wedge33D1K1G1C9 : X7Evidence := .floor [(0, (5 / 11)), (4, (28892 / 37125)), (17, (808 / 7425)), (18, (17 / 8250))]

def x7Wedge33D1K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge33D1K1G1C0
  | 1 => x7Wedge33D1K1G1C0
  | 2 => x7Wedge33D1K1G1C0
  | 3 => x7Wedge33D1K1G1C1
  | 4 => x7Wedge33D1K1G1C2
  | 5 => x7Wedge33D1K1G1C3
  | 6 => x7Wedge33D1K1G1C4
  | 7 => x7Wedge33D1K1G1C5
  | 8 => x7Wedge33D1K1G1C6
  | 9 => x7Wedge33D1K1G1C7
  | 10 => x7Wedge33D1K1G1C8
  | 11 => x7Wedge33D1K1G1C9
  | _ => .floor []

def x7Wedge33D1K2G1C0 : X7Evidence := .floor [(0, (50625 / 117964)), (2, 1), (4, (49997 / 117964)), (6, (61977 / 117964)), (10, (2995 / 117964))]

def x7Wedge33D1K2G1C1 : X7Evidence := .floor [(0, (556263 / 1496)), (1, (555957 / 1496)), (2, (5 / 6)), (6, (2 / 3)), (11, (1 / 6))]

def x7Wedge33D1K2G1C2 : X7Evidence := .floor [(0, (309103 / 1122)), (1, (102989 / 374)), (2, (2 / 3)), (6, (2 / 3)), (12, (1 / 6))]

def x7Wedge33D1K2G1C3 : X7Evidence := .floor [(0, (804035 / 4488)), (1, (267955 / 1496)), (2, (1 / 2)), (6, (2 / 3)), (13, (1 / 6))]

def x7Wedge33D1K2G1C4 : X7Evidence := .floor [(0, (61943 / 748)), (1, (61977 / 748)), (2, (1 / 3)), (6, (2 / 3)), (14, (1 / 6))]

def x7Wedge33D1K2G1C5 : X7Evidence := .floor [(0, (6855995 / 18821363)), (3, (2168000 / 2717523)), (4, (6207866 / 49821255)), (14, (23358661 / 298927530)), (15, (7023431 / 149463765))]

def x7Wedge33D1K2G1C6 : X7Evidence := .floor [(0, (68270795 / 168311033)), (3, (115568000 / 267317523)), (4, (26462159 / 89105841)), (14, (22134661 / 534635046)), (15, (7023431 / 267317523))]

def x7Wedge33D1K2G1C7 : X7Evidence := .floor [(0, (68270795 / 168311033)), (3, (115568000 / 267317523)), (4, (26462159 / 89105841)), (14, (22134661 / 534635046)), (15, (7023431 / 267317523))]

def x7Wedge33D1K2G1 : ℕ → X7Evidence
  | 0 => x7Wedge33D1K2G1C0
  | 1 => x7Wedge33D1K2G1C0
  | 2 => x7Wedge33D1K2G1C0
  | 3 => x7Wedge33D1K2G1C0
  | 4 => x7Wedge33D1K2G1C0
  | 5 => x7Wedge33D1K2G1C1
  | 6 => x7Wedge33D1K2G1C2
  | 7 => x7Wedge33D1K2G1C3
  | 8 => x7Wedge33D1K2G1C4
  | 9 => x7Wedge33D1K2G1C5
  | 10 => x7Wedge33D1K2G1C6
  | 11 => x7Wedge33D1K2G1C7
  | _ => .floor []

def x7Wedge33D1K3G1C0 : X7Evidence := .floor [(0, (5625 / 20659)), (2, (82840 / 227249)), (4, (61569 / 227249)), (6, (82840 / 227249)), (10, (21271 / 1363494))]

def x7Wedge33D1K3G1C1 : X7Evidence := .floor [(0, (26250 / 103499)), (2, (331768 / 931491)), (4, (225413 / 931491)), (6, (353039 / 931491)), (11, (21271 / 931491))]

def x7Wedge33D1K3G1C2 : X7Evidence := .floor [(0, (16875 / 83248)), (2, (1 / 3)), (4, (20353 / 124872)), (6, (104519 / 249744)), (12, (21271 / 499488))]

def x7Wedge33D1K3G1C3 : X7Evidence := .floor [(0, (2442535 / 6303209)), (3, (17792000 / 30032937)), (4, (2404753 / 30032937)), (12, (3453523 / 60065874)), (13, (58265 / 10010979))]

def x7Wedge33D1K3G1C4 : X7Evidence := .floor [(0, (9765890 / 24937011)), (3, (66068000 / 118817523)), (4, (13318477 / 118817523)), (12, (6397046 / 118817523)), (13, (58265 / 39605841))]

def x7Wedge33D1K3G1C5 : X7Evidence := .floor [(0, (9765890 / 24937011)), (3, (66068000 / 118817523)), (4, (13318477 / 118817523)), (12, (6397046 / 118817523)), (13, (58265 / 39605841))]

def x7Wedge33D1K3G1 : ℕ → X7Evidence
  | 0 => x7Wedge33D1K3G1C0
  | 1 => x7Wedge33D1K3G1C0
  | 2 => x7Wedge33D1K3G1C0
  | 3 => x7Wedge33D1K3G1C0
  | 4 => x7Wedge33D1K3G1C0
  | 5 => x7Wedge33D1K3G1C0
  | 6 => x7Wedge33D1K3G1C0
  | 7 => x7Wedge33D1K3G1C1
  | 8 => x7Wedge33D1K3G1C2
  | 9 => x7Wedge33D1K3G1C3
  | 10 => x7Wedge33D1K3G1C4
  | 11 => x7Wedge33D1K3G1C5
  | _ => .floor []

def x7Wedge33D1K4G1C0 : X7Evidence := .floor [(0, (16875 / 83248)), (2, (153 / 20812)), (4, (20047 / 83248)), (6, (21271 / 83248)), (10, (153 / 83248))]

def x7Wedge33D1K4G1C1 : X7Evidence := .floor [(0, (23301 / 104522)), (3, (91800 / 1515569)), (4, (1362569 / 6062276)), (6, (1362569 / 6062276)), (10, (7650 / 1515569))]

def x7Wedge33D1K4G1C2 : X7Evidence := .floor [(0, (23301 / 104522)), (3, (91800 / 1515569)), (4, (1362569 / 6062276)), (6, (1362569 / 6062276)), (10, (7650 / 1515569))]

def x7Wedge33D1K4G1C3 : X7Evidence := .floor [(0, (23301 / 104522)), (3, (91800 / 1515569)), (4, (1362569 / 6062276)), (6, (1362569 / 6062276)), (10, (7650 / 1515569))]

def x7Wedge33D1K4G1 : ℕ → X7Evidence
  | 0 => x7Wedge33D1K4G1C0
  | 1 => x7Wedge33D1K4G1C0
  | 2 => x7Wedge33D1K4G1C0
  | 3 => x7Wedge33D1K4G1C0
  | 4 => x7Wedge33D1K4G1C0
  | 5 => x7Wedge33D1K4G1C0
  | 6 => x7Wedge33D1K4G1C0
  | 7 => x7Wedge33D1K4G1C0
  | 8 => x7Wedge33D1K4G1C0
  | 9 => x7Wedge33D1K4G1C1
  | 10 => x7Wedge33D1K4G1C2
  | 11 => x7Wedge33D1K4G1C3
  | _ => .floor []

def x7Wedge33D1K5G1C0 : X7Evidence := .floor [(0, (238871 / 18700)), (1, (9381369 / 748000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge33D1K5G1C1 : X7Evidence := .floor [(0, (238871 / 18700)), (1, (9381369 / 748000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge33D1K5G1 : ℕ → X7Evidence
  | 0 => x7Wedge33D1K5G1C0
  | 1 => x7Wedge33D1K5G1C0
  | 2 => x7Wedge33D1K5G1C0
  | 3 => x7Wedge33D1K5G1C0
  | 4 => x7Wedge33D1K5G1C0
  | 5 => x7Wedge33D1K5G1C0
  | 6 => x7Wedge33D1K5G1C0
  | 7 => x7Wedge33D1K5G1C0
  | 8 => x7Wedge33D1K5G1C0
  | 9 => x7Wedge33D1K5G1C0
  | 10 => x7Wedge33D1K5G1C0
  | 11 => x7Wedge33D1K5G1C1
  | _ => .floor []

def x7Wedge33D2K1G2C0 : X7Evidence := .floor [(0, (1670013 / 1496)), (1, (1669707 / 1496)), (2, (1 / 2)), (6, (1 / 2)), (10, (1 / 4))]

def x7Wedge33D2K1G2C1 : X7Evidence := .floor [(0, (2907649 / 2992)), (1, (2907411 / 2992)), (2, (1 / 4)), (6, (1 / 2)), (11, (1 / 4))]

def x7Wedge33D2K1G2C2 : X7Evidence := .floor [(0, (309409 / 374)), (1, (154713 / 187)), (6, (1 / 2)), (12, (1 / 4))]

def x7Wedge33D2K1G2C3 : X7Evidence := .floor [(0, (99017 / 187)), (1, (198051 / 374)), (4, (1 / 10)), (6, (1 / 2)), (13, (1 / 5))]

def x7Wedge33D2K1G2C4 : X7Evidence := .floor [(0, (61892 / 187)), (1, (123801 / 374)), (4, (1 / 6)), (6, (1 / 2)), (14, (1 / 6))]

def x7Wedge33D2K1G2C5 : X7Evidence := .floor [(0, (247619 / 1309)), (1, (495357 / 2618)), (4, (3 / 14)), (6, (1 / 2)), (15, (1 / 7))]

def x7Wedge33D2K1G2C6 : X7Evidence := .floor [(0, (30656715 / 87472616)), (3, (47913500 / 52097661)), (4, (15017303 / 59540184)), (15, (1 / 14)), (16, (43729339 / 833562576))]

def x7Wedge33D2K1G2C7 : X7Evidence := .floor [(0, (57431615 / 150394376)), (3, (2130500 / 3317523)), (4, (82025305 / 238861656)), (16, (1 / 16)), (17, (943477 / 59715414))]

def x7Wedge33D2K1G2C8 : X7Evidence := .floor [(0, (119071 / 299200)), (3, (1 / 2)), (4, (112318477 / 297000000)), (16, (3181523 / 66000000)), (17, (943477 / 74250000))]

def x7Wedge33D2K1G2C9 : X7Evidence := .floor [(0, (119071 / 299200)), (3, (1 / 2)), (4, (112318477 / 297000000)), (16, (3181523 / 66000000)), (17, (943477 / 74250000))]

def x7Wedge33D2K1G2 : ℕ → X7Evidence
  | 0 => x7Wedge33D2K1G2C0
  | 1 => x7Wedge33D2K1G2C0
  | 2 => x7Wedge33D2K1G2C0
  | 3 => x7Wedge33D2K1G2C1
  | 4 => x7Wedge33D2K1G2C2
  | 5 => x7Wedge33D2K1G2C3
  | 6 => x7Wedge33D2K1G2C4
  | 7 => x7Wedge33D2K1G2C5
  | 8 => x7Wedge33D2K1G2C6
  | 9 => x7Wedge33D2K1G2C7
  | 10 => x7Wedge33D2K1G2C8
  | 11 => x7Wedge33D2K1G2C9
  | _ => .floor []

def x7Wedge33D2K1G1C0 : X7Evidence := .floor [(0, (1670013 / 1496)), (1, (1669707 / 1496)), (2, (1 / 2)), (6, (1 / 2)), (10, (1 / 4))]

def x7Wedge33D2K1G1C1 : X7Evidence := .floor [(0, (309409 / 374)), (1, (154713 / 187)), (6, (1 / 2)), (11, (1 / 4))]

def x7Wedge33D2K1G1C2 : X7Evidence := .floor [(0, (61892 / 187)), (1, (123801 / 374)), (4, (1 / 6)), (6, (1 / 2)), (12, (1 / 6))]

def x7Wedge33D2K1G1C3 : X7Evidence := .floor [(0, (61943 / 748)), (1, (61977 / 748)), (4, (1 / 4)), (6, (1 / 2)), (13, (1 / 8))]

def x7Wedge33D2K1G1C4 : X7Evidence := .shell [(0, (155347 / 1360)), (1, (6170253 / 54400)), (3, (7 / 4))] [[(1, (71329 / 598400)), (3, (1 / 4))], [(0, (9451701 / 3249523)), (3, (428400 / 3249523)), (4, (60884137 / 12998092)), (5, (21889861 / 12998092)), (7, (43100599 / 6499046))], [(1, (267169 / 119680)), (3, (5 / 4)), (5, 1), (6, 1)], [(1, (50625 / 123886)), (2, (612 / 61943)), (4, (1302027 / 247772)), (5, (1054255 / 247772)), (7, (184605 / 123886))]]

def x7Wedge33D2K1G1C5 : X7Evidence := .floor [(0, (119071 / 299200)), (3, (1 / 2)), (4, (112318477 / 297000000)), (13, (6481523 / 118800000)), (14, (943477 / 148500000))]

def x7Wedge33D2K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge33D2K1G1C0
  | 1 => x7Wedge33D2K1G1C0
  | 2 => x7Wedge33D2K1G1C0
  | 3 => x7Wedge33D2K1G1C1
  | 4 => x7Wedge33D2K1G1C1
  | 5 => x7Wedge33D2K1G1C2
  | 6 => x7Wedge33D2K1G1C2
  | 7 => x7Wedge33D2K1G1C3
  | 8 => x7Wedge33D2K1G1C3
  | 9 => x7Wedge33D2K1G1C4
  | 10 => x7Wedge33D2K1G1C4
  | 11 => x7Wedge33D2K1G1C5
  | _ => .floor []

def x7Wedge33D2K2G2C0 : X7Evidence := .floor [(0, (84375 / 412874)), (4, (102989 / 412874)), (6, (103295 / 412874)), (10, (153 / 825748))]

def x7Wedge33D2K2G2C1 : X7Evidence := .floor [(0, (55350243 / 270934246)), (3, (30600 / 135467123)), (4, (135099923 / 541868492)), (6, (135589523 / 541868492)), (11, (30600 / 135467123))]

def x7Wedge33D2K2G2C2 : X7Evidence := .floor [(0, (21600243 / 105784646)), (3, (30600 / 52892323)), (4, (52708723 / 211569292)), (6, (52953523 / 211569292)), (12, (15300 / 52892323))]

def x7Wedge33D2K2G2C3 : X7Evidence := .floor [(0, (31050729 / 152204338)), (3, (91800 / 76102169)), (4, (75734969 / 304408676)), (6, (76224569 / 304408676)), (13, (30600 / 76102169))]

def x7Wedge33D2K2G2C4 : X7Evidence := .floor [(0, (4725243 / 23209846)), (3, (30600 / 11604923)), (4, (11513123 / 46419692)), (6, (11635523 / 46419692)), (14, (7650 / 11604923))]

def x7Wedge33D2K2G2C5 : X7Evidence := .floor [(0, (675243 / 3230326)), (3, (30600 / 1615163)), (4, (1596803 / 6460652)), (6, (1572323 / 6460652)), (14, (1530 / 1615163))]

def x7Wedge33D2K2G2C6 : X7Evidence := .floor [(0, (675243 / 3230326)), (3, (30600 / 1615163)), (4, (1596803 / 6460652)), (6, (1572323 / 6460652)), (14, (1530 / 1615163))]

def x7Wedge33D2K2G2C7 : X7Evidence := .floor [(0, (675243 / 3230326)), (3, (30600 / 1615163)), (4, (1596803 / 6460652)), (6, (1572323 / 6460652)), (14, (1530 / 1615163))]

def x7Wedge33D2K2G2 : ℕ → X7Evidence
  | 0 => x7Wedge33D2K2G2C0
  | 1 => x7Wedge33D2K2G2C0
  | 2 => x7Wedge33D2K2G2C0
  | 3 => x7Wedge33D2K2G2C0
  | 4 => x7Wedge33D2K2G2C0
  | 5 => x7Wedge33D2K2G2C1
  | 6 => x7Wedge33D2K2G2C2
  | 7 => x7Wedge33D2K2G2C3
  | 8 => x7Wedge33D2K2G2C4
  | 9 => x7Wedge33D2K2G2C5
  | 10 => x7Wedge33D2K2G2C6
  | 11 => x7Wedge33D2K2G2C7
  | _ => .floor []

def x7Wedge33D2K2G1C0 : X7Evidence := .floor [(0, (84375 / 412874)), (4, (102989 / 412874)), (6, (103295 / 412874)), (10, (153 / 825748))]

def x7Wedge33D2K2G1C1 : X7Evidence := .floor [(0, (21600243 / 105784646)), (3, (30600 / 52892323)), (4, (52708723 / 211569292)), (6, (52953523 / 211569292)), (11, (15300 / 52892323))]

def x7Wedge33D2K2G1C2 : X7Evidence := .floor [(0, (4725243 / 23209846)), (3, (30600 / 11604923)), (4, (11513123 / 46419692)), (6, (11635523 / 46419692)), (12, (7650 / 11604923))]

def x7Wedge33D2K2G1C3 : X7Evidence := .floor [(0, (675243 / 3230326)), (3, (30600 / 1615163)), (4, (1596803 / 6460652)), (6, (1572323 / 6460652)), (12, (1530 / 1615163))]

def x7Wedge33D2K2G1C4 : X7Evidence := .floor [(0, (675243 / 3230326)), (3, (30600 / 1615163)), (4, (1596803 / 6460652)), (6, (1572323 / 6460652)), (12, (1530 / 1615163))]

def x7Wedge33D2K2G1 : ℕ → X7Evidence
  | 0 => x7Wedge33D2K2G1C0
  | 1 => x7Wedge33D2K2G1C0
  | 2 => x7Wedge33D2K2G1C0
  | 3 => x7Wedge33D2K2G1C0
  | 4 => x7Wedge33D2K2G1C0
  | 5 => x7Wedge33D2K2G1C1
  | 6 => x7Wedge33D2K2G1C1
  | 7 => x7Wedge33D2K2G1C2
  | 8 => x7Wedge33D2K2G1C2
  | 9 => x7Wedge33D2K2G1C3
  | 10 => x7Wedge33D2K2G1C3
  | 11 => x7Wedge33D2K2G1C4
  | _ => .floor []

def x7Wedge33D3K1G3C0 : X7Evidence := .floor [(0, (432989 / 561)), (1, (144307 / 187)), (6, (1 / 3)), (10, (1 / 6))]

def x7Wedge33D3K1G3C1 : X7Evidence := .floor [(0, (247364 / 561)), (1, (82432 / 187)), (4, (1 / 9)), (6, (1 / 3)), (11, (1 / 9))]

def x7Wedge33D3K1G3C2 : X7Evidence := .floor [(0, (309103 / 1122)), (1, (102989 / 374)), (4, (1 / 6)), (6, (1 / 3)), (12, (1 / 12))]

def x7Wedge33D3K1G3C3 : X7Evidence := .floor [(0, (98864 / 561)), (1, (32932 / 187)), (4, (1 / 5)), (6, (1 / 3)), (13, (1 / 15))]

def x7Wedge33D3K1G3C4 : X7Evidence := .floor [(0, (61739 / 561)), (1, (20557 / 187)), (4, (2 / 9)), (6, (1 / 3)), (14, (1 / 18))]

def x7Wedge33D3K1G3C5 : X7Evidence := .floor [(0, (246548 / 3927)), (1, (82024 / 1309)), (4, (5 / 21)), (6, (1 / 3)), (15, (1 / 21))]

def x7Wedge33D3K1G3C6 : X7Evidence := .floor [(0, (7958085 / 21868154)), (3, (41726000 / 52097661)), (4, (3044471 / 14885046)), (15, (1 / 21)), (16, (3497113 / 208390644))]

def x7Wedge33D3K1G3C7 : X7Evidence := .floor [(0, (28357 / 74800)), (3, (2 / 3)), (4, (18178159 / 74250000)), (15, (384341 / 18562500)), (16, (3497113 / 148500000))]

def x7Wedge33D3K1G3C8 : X7Evidence := .floor [(0, (28357 / 74800)), (3, (2 / 3)), (4, (18178159 / 74250000)), (15, (384341 / 18562500)), (16, (3497113 / 148500000))]

def x7Wedge33D3K1G3C9 : X7Evidence := .floor [(0, (28357 / 74800)), (3, (2 / 3)), (4, (18178159 / 74250000)), (15, (384341 / 18562500)), (16, (3497113 / 148500000))]

def x7Wedge33D3K1G3 : ℕ → X7Evidence
  | 0 => x7Wedge33D3K1G3C0
  | 1 => x7Wedge33D3K1G3C0
  | 2 => x7Wedge33D3K1G3C0
  | 3 => x7Wedge33D3K1G3C1
  | 4 => x7Wedge33D3K1G3C2
  | 5 => x7Wedge33D3K1G3C3
  | 6 => x7Wedge33D3K1G3C4
  | 7 => x7Wedge33D3K1G3C5
  | 8 => x7Wedge33D3K1G3C6
  | 9 => x7Wedge33D3K1G3C7
  | 10 => x7Wedge33D3K1G3C8
  | 11 => x7Wedge33D3K1G3C9
  | _ => .floor []

def x7Wedge33D3K1G1C0 : X7Evidence := .floor [(0, (247364 / 561)), (1, (82432 / 187)), (4, (1 / 9)), (6, (1 / 3)), (10, (1 / 9))]

def x7Wedge33D3K1G1C1 : X7Evidence := .floor [(0, (61739 / 561)), (1, (20557 / 187)), (4, (2 / 9)), (6, (1 / 3)), (11, (1 / 18))]

def x7Wedge33D3K1G1C2 : X7Evidence := .floor [(0, (400072 / 3317523)), (3, (54400 / 9952569)), (4, (23113861 / 89573121)), (6, (1 / 3)), (12, (3371923 / 89573121))]

def x7Wedge33D3K1G1C3 : X7Evidence := .floor [(0, (2300414 / 9802969)), (3, (312800 / 29408907)), (4, (81482875 / 264680163)), (6, (2143682 / 9802969)), (12, (3371923 / 264680163))]

def x7Wedge33D3K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge33D3K1G1C0
  | 1 => x7Wedge33D3K1G1C0
  | 2 => x7Wedge33D3K1G1C0
  | 3 => x7Wedge33D3K1G1C0
  | 4 => x7Wedge33D3K1G1C1
  | 5 => x7Wedge33D3K1G1C1
  | 6 => x7Wedge33D3K1G1C1
  | 7 => x7Wedge33D3K1G1C2
  | 8 => x7Wedge33D3K1G1C2
  | 9 => x7Wedge33D3K1G1C2
  | 10 => x7Wedge33D3K1G1C3
  | 11 => x7Wedge33D3K1G1C3
  | _ => .floor []

def x7Wedge33D4K1G4C0 : X7Evidence := .floor [(0, (66667 / 325974)), (3, (3400 / 13201947)), (4, (13188347 / 52807788)), (6, (1 / 4)), (10, (1700 / 13201947))]

def x7Wedge33D4K1G4C1 : X7Evidence := .floor [(0, (3150027 / 15403894)), (3, (3400 / 7701947)), (4, (23078641 / 92423364)), (6, (1 / 4)), (11, (3400 / 23105841))]

def x7Wedge33D4K1G4C2 : X7Evidence := .floor [(0, (675009 / 3301298)), (3, (200 / 291291)), (4, (290891 / 1165164)), (6, (1 / 4)), (12, (50 / 291291))]

def x7Wedge33D4K1G4C3 : X7Evidence := .floor [(0, (150003 / 733766)), (3, (3400 / 3301947)), (4, (3296507 / 13207788)), (6, (1 / 4)), (13, (680 / 3301947))]

def x7Wedge33D4K1G4C4 : X7Evidence := .floor [(0, (900027 / 4403894)), (3, (3400 / 2201947)), (4, (6592241 / 26423364)), (6, (1 / 4)), (14, (1700 / 6605841))]

def x7Wedge33D4K1G4C5 : X7Evidence := .floor [(0, (122733 / 600826)), (3, (23800 / 9913629)), (4, (9886429 / 39654516)), (6, (1 / 4)), (15, (3400 / 9913629))]

def x7Wedge33D4K1G4C6 : X7Evidence := .floor [(0, (1355103 / 5241566)), (3, (642600 / 2620783)), (4, (2375983 / 10483132)), (6, (1763983 / 10483132)), (15, (30600 / 2620783))]

def x7Wedge33D4K1G4C7 : X7Evidence := .floor [(0, (1355103 / 5241566)), (3, (642600 / 2620783)), (4, (2375983 / 10483132)), (6, (1763983 / 10483132)), (15, (30600 / 2620783))]

def x7Wedge33D4K1G4C8 : X7Evidence := .floor [(0, (1355103 / 5241566)), (3, (642600 / 2620783)), (4, (2375983 / 10483132)), (6, (1763983 / 10483132)), (15, (30600 / 2620783))]

def x7Wedge33D4K1G4C9 : X7Evidence := .floor [(0, (1355103 / 5241566)), (3, (642600 / 2620783)), (4, (2375983 / 10483132)), (6, (1763983 / 10483132)), (15, (30600 / 2620783))]

def x7Wedge33D4K1G4 : ℕ → X7Evidence
  | 0 => x7Wedge33D4K1G4C0
  | 1 => x7Wedge33D4K1G4C0
  | 2 => x7Wedge33D4K1G4C0
  | 3 => x7Wedge33D4K1G4C1
  | 4 => x7Wedge33D4K1G4C2
  | 5 => x7Wedge33D4K1G4C3
  | 6 => x7Wedge33D4K1G4C4
  | 7 => x7Wedge33D4K1G4C5
  | 8 => x7Wedge33D4K1G4C6
  | 9 => x7Wedge33D4K1G4C7
  | 10 => x7Wedge33D4K1G4C8
  | 11 => x7Wedge33D4K1G4C9
  | _ => .floor []

def x7Wedge33D4K1G1C0 : X7Evidence := .floor [(0, (675009 / 3301298)), (3, (200 / 291291)), (4, (290891 / 1165164)), (6, (1 / 4)), (10, (50 / 291291))]

def x7Wedge33D4K1G1C1 : X7Evidence := .floor [(0, (37503 / 183766)), (3, (3400 / 826947)), (4, (823547 / 3307788)), (6, (1 / 4)), (11, (425 / 826947))]

def x7Wedge33D4K1G1C2 : X7Evidence := .floor [(0, (214839 / 1032358)), (3, (91800 / 5677969)), (4, (5647369 / 22711876)), (6, (5555569 / 22711876)), (11, (3825 / 5677969))]

def x7Wedge33D4K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge33D4K1G1C0
  | 1 => x7Wedge33D4K1G1C0
  | 2 => x7Wedge33D4K1G1C0
  | 3 => x7Wedge33D4K1G1C0
  | 4 => x7Wedge33D4K1G1C0
  | 5 => x7Wedge33D4K1G1C1
  | 6 => x7Wedge33D4K1G1C1
  | 7 => x7Wedge33D4K1G1C1
  | 8 => x7Wedge33D4K1G1C1
  | 9 => x7Wedge33D4K1G1C2
  | 10 => x7Wedge33D4K1G1C2
  | 11 => x7Wedge33D4K1G1C2
  | _ => .floor []

def x7Wedge33D4K1G2C0 : X7Evidence := .floor [(0, (66667 / 325974)), (3, (3400 / 13201947)), (4, (13188347 / 52807788)), (6, (1 / 4)), (10, (1700 / 13201947))]

def x7Wedge33D4K1G2C1 : X7Evidence := .floor [(0, (675009 / 3301298)), (3, (200 / 291291)), (4, (290891 / 1165164)), (6, (1 / 4)), (11, (50 / 291291))]

def x7Wedge33D4K1G2C2 : X7Evidence := .floor [(0, (900027 / 4403894)), (3, (3400 / 2201947)), (4, (6592241 / 26423364)), (6, (1 / 4)), (12, (1700 / 6605841))]

def x7Wedge33D4K1G2C3 : X7Evidence := .floor [(0, (37503 / 183766)), (3, (3400 / 826947)), (4, (823547 / 3307788)), (6, (1 / 4)), (13, (425 / 826947))]

def x7Wedge33D4K1G2C4 : X7Evidence := .floor [(0, (214839 / 1032358)), (3, (91800 / 5677969)), (4, (5647369 / 22711876)), (6, (5555569 / 22711876)), (13, (3825 / 5677969))]

def x7Wedge33D4K1G2C5 : X7Evidence := .floor [(0, (214839 / 1032358)), (3, (91800 / 5677969)), (4, (5647369 / 22711876)), (6, (5555569 / 22711876)), (13, (3825 / 5677969))]

def x7Wedge33D4K1G2 : ℕ → X7Evidence
  | 0 => x7Wedge33D4K1G2C0
  | 1 => x7Wedge33D4K1G2C0
  | 2 => x7Wedge33D4K1G2C0
  | 3 => x7Wedge33D4K1G2C1
  | 4 => x7Wedge33D4K1G2C1
  | 5 => x7Wedge33D4K1G2C2
  | 6 => x7Wedge33D4K1G2C2
  | 7 => x7Wedge33D4K1G2C3
  | 8 => x7Wedge33D4K1G2C3
  | 9 => x7Wedge33D4K1G2C4
  | 10 => x7Wedge33D4K1G2C4
  | 11 => x7Wedge33D4K1G2C5
  | _ => .floor []

def x7Wedge33D5K1G5C0 : X7Evidence := .floor [(0, (238871 / 18700)), (1, (9381369 / 748000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge33D5K1G5C1 : X7Evidence := .floor [(0, (238871 / 18700)), (1, (9381369 / 748000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge33D5K1G5C2 : X7Evidence := .floor [(0, (238871 / 18700)), (1, (9381369 / 748000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge33D5K1G5C3 : X7Evidence := .floor [(0, (238871 / 18700)), (1, (9381369 / 748000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge33D5K1G5C4 : X7Evidence := .floor [(0, (238871 / 18700)), (1, (9381369 / 748000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge33D5K1G5C5 : X7Evidence := .floor [(0, (238871 / 18700)), (1, (9381369 / 748000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge33D5K1G5C6 : X7Evidence := .floor [(0, (238871 / 18700)), (1, (9381369 / 748000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge33D5K1G5C7 : X7Evidence := .floor [(0, (238871 / 18700)), (1, (9381369 / 748000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge33D5K1G5C8 : X7Evidence := .floor [(0, (238871 / 18700)), (1, (9381369 / 748000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge33D5K1G5C9 : X7Evidence := .floor [(0, (238871 / 18700)), (1, (9381369 / 748000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge33D5K1G5 : ℕ → X7Evidence
  | 0 => x7Wedge33D5K1G5C0
  | 1 => x7Wedge33D5K1G5C0
  | 2 => x7Wedge33D5K1G5C0
  | 3 => x7Wedge33D5K1G5C1
  | 4 => x7Wedge33D5K1G5C2
  | 5 => x7Wedge33D5K1G5C3
  | 6 => x7Wedge33D5K1G5C4
  | 7 => x7Wedge33D5K1G5C5
  | 8 => x7Wedge33D5K1G5C6
  | 9 => x7Wedge33D5K1G5C7
  | 10 => x7Wedge33D5K1G5C8
  | 11 => x7Wedge33D5K1G5C9
  | _ => .floor []

def x7Wedge33D5K1G1C0 : X7Evidence := .floor [(0, (238871 / 18700)), (1, (9381369 / 748000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge33D5K1G1C1 : X7Evidence := .floor [(0, (238871 / 18700)), (1, (9381369 / 748000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge33D5K1G1C2 : X7Evidence := .floor [(0, (238871 / 18700)), (1, (9381369 / 748000)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge33D5K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge33D5K1G1C0
  | 1 => x7Wedge33D5K1G1C0
  | 2 => x7Wedge33D5K1G1C0
  | 3 => x7Wedge33D5K1G1C0
  | 4 => x7Wedge33D5K1G1C0
  | 5 => x7Wedge33D5K1G1C0
  | 6 => x7Wedge33D5K1G1C1
  | 7 => x7Wedge33D5K1G1C1
  | 8 => x7Wedge33D5K1G1C1
  | 9 => x7Wedge33D5K1G1C1
  | 10 => x7Wedge33D5K1G1C1
  | 11 => x7Wedge33D5K1G1C2
  | _ => .floor []

def x7Wedge33Cases : X7Type → ℕ → X7Evidence
  | ⟨1, 1, 0⟩ => x7Wedge33D1K1G1
  | ⟨1, 2, 0⟩ => x7Wedge33D1K2G1
  | ⟨1, 3, 0⟩ => x7Wedge33D1K3G1
  | ⟨1, 4, 0⟩ => x7Wedge33D1K4G1
  | ⟨1, 5, 0⟩ => x7Wedge33D1K5G1
  | ⟨2, 1, 0⟩ => x7Wedge33D2K1G2
  | ⟨2, 1, 1⟩ => x7Wedge33D2K1G1
  | ⟨2, 2, 0⟩ => x7Wedge33D2K2G2
  | ⟨2, 2, 1⟩ => x7Wedge33D2K2G1
  | ⟨3, 1, 0⟩ => x7Wedge33D3K1G3
  | ⟨3, 1, 1⟩ => x7Wedge33D3K1G1
  | ⟨3, 1, 2⟩ => x7Wedge33D3K1G1
  | ⟨4, 1, 0⟩ => x7Wedge33D4K1G4
  | ⟨4, 1, 1⟩ => x7Wedge33D4K1G1
  | ⟨4, 1, 2⟩ => x7Wedge33D4K1G2
  | ⟨4, 1, 3⟩ => x7Wedge33D4K1G1
  | ⟨5, 1, 0⟩ => x7Wedge33D5K1G5
  | ⟨5, 1, 1⟩ => x7Wedge33D5K1G1
  | ⟨5, 1, 2⟩ => x7Wedge33D5K1G1
  | ⟨5, 1, 3⟩ => x7Wedge33D5K1G1
  | ⟨5, 1, 4⟩ => x7Wedge33D5K1G1
  | _ => fun _ => .floor []

theorem x7Wedge33Cases_ok : ∀ ty ∈ x7Types, ∀ q ≤ 11,
    (x7Wedge33Cases ty q).ok x7Wedge33Cell ty q = true := by
  intro ty hty q hq
  simp only [x7Types, List.mem_cons, List.not_mem_nil, or_false] at hty
  rcases hty with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> interval_cases q <;> decide +kernel

def x7Wedge33Strip : X7Strip x7Types := ⟨x7Wedge33Cell, x7Wedge33Cases, x7Wedge33Cases_ok⟩

end Erdos361.Certificates.Row24Signed
