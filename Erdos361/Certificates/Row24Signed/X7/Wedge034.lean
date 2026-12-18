module

public import Erdos361.Certificates.Row24Signed.X7Checker
import Mathlib.Tactic.IntervalCases

/-! # Donor cuts for the lower packing wedge -/

@[expose] public section

namespace Erdos361.Certificates.Row24Signed

def x7Wedge34Cell : Cell := ⟨(22483 / 50625), (44983 / 101250), (-1 / 8), (1 / 2), (4 / 85), (81 / 680), 0⟩

def x7Wedge34D1K1G1C0 : X7Evidence := .floor [(0, (804205 / 374)), (1, (804035 / 374)), (2, 2), (6, 1), (10, (1 / 2))]

def x7Wedge34D1K1G1C1 : X7Evidence := .floor [(0, (2784069 / 1496)), (1, (2783763 / 1496)), (2, (3 / 2)), (6, 1), (11, (1 / 2))]

def x7Wedge34D1K1G1C2 : X7Evidence := .floor [(0, (1175659 / 748)), (1, (1175693 / 748)), (2, 1), (6, 1), (12, (1 / 2))]

def x7Wedge34D1K1G1C3 : X7Evidence := .floor [(0, (1918567 / 1496)), (1, (1919009 / 1496)), (2, (1 / 2)), (6, 1), (13, (1 / 2))]

def x7Wedge34D1K1G1C4 : X7Evidence := .floor [(0, (185727 / 187)), (1, (185829 / 187)), (6, 1), (14, (1 / 2))]

def x7Wedge34D1K1G1C5 : X7Evidence := .floor [(0, (743214 / 1309)), (1, (743928 / 1309)), (4, (1 / 7)), (6, 1), (15, (3 / 7))]

def x7Wedge34D1K1G1C6 : X7Evidence := .floor [(0, (248125 / 819434)), (3, (2486900 / 1952181)), (4, (772690 / 1952181)), (15, (1 / 7)), (16, (621725 / 3904362))]

def x7Wedge34D1K1G1C7 : X7Evidence := .floor [(0, (1143125 / 3753464)), (3, (312775 / 248391)), (4, (4204357 / 8942076)), (16, (1 / 8)), (17, (312775 / 2235519))]

def x7Wedge34D1K1G1C8 : X7Evidence := .floor [(3, (3400 / 891)), (4, (13 / 891)), (17, (1 / 9)), (18, (340 / 891))]

def x7Wedge34D1K1G1C9 : X7Evidence := .floor [(0, (5 / 11)), (4, (86659 / 111375)), (17, (2441 / 22275)), (18, (17 / 12375))]

def x7Wedge34D1K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge34D1K1G1C0
  | 1 => x7Wedge34D1K1G1C0
  | 2 => x7Wedge34D1K1G1C0
  | 3 => x7Wedge34D1K1G1C1
  | 4 => x7Wedge34D1K1G1C2
  | 5 => x7Wedge34D1K1G1C3
  | 6 => x7Wedge34D1K1G1C4
  | 7 => x7Wedge34D1K1G1C5
  | 8 => x7Wedge34D1K1G1C6
  | 9 => x7Wedge34D1K1G1C7
  | 10 => x7Wedge34D1K1G1C8
  | 11 => x7Wedge34D1K1G1C9
  | _ => .floor []

def x7Wedge34D1K2G1C0 : X7Evidence := .floor [(0, (1063125 / 2476496)), (2, 1), (4, (1050583 / 2476496)), (6, (1300803 / 2476496)), (10, (62555 / 2476496))]

def x7Wedge34D1K2G1C1 : X7Evidence := .floor [(0, (556569 / 1496)), (1, (556263 / 1496)), (2, (5 / 6)), (6, (2 / 3)), (11, (1 / 6))]

def x7Wedge34D1K2G1C2 : X7Evidence := .floor [(0, (309239 / 1122)), (1, (309103 / 1122)), (2, (2 / 3)), (6, (2 / 3)), (12, (1 / 6))]

def x7Wedge34D1K2G1C3 : X7Evidence := .floor [(0, (804205 / 4488)), (1, (804035 / 4488)), (2, (1 / 2)), (6, (2 / 3)), (13, (1 / 6))]

def x7Wedge34D1K2G1C4 : X7Evidence := .floor [(0, (61909 / 748)), (1, (61943 / 748)), (2, (1 / 3)), (6, (2 / 3)), (14, (1 / 6))]

def x7Wedge34D1K2G1C5 : X7Evidence := .floor [(0, (338375 / 939114)), (3, (160900 / 203391)), (4, (475522 / 3728835)), (14, (1745537 / 22373010)), (15, (516127 / 11186505))]

def x7Wedge34D1K2G1C6 : X7Evidence := .floor [(0, (3391875 / 8415374)), (3, (8665900 / 20048391)), (4, (1983103 / 6682797)), (14, (1684337 / 40096782)), (15, (516127 / 20048391))]

def x7Wedge34D1K2G1C7 : X7Evidence := .floor [(0, (3391875 / 8415374)), (3, (8665900 / 20048391)), (4, (1983103 / 6682797)), (14, (1684337 / 40096782)), (15, (516127 / 20048391))]

def x7Wedge34D1K2G1 : ℕ → X7Evidence
  | 0 => x7Wedge34D1K2G1C0
  | 1 => x7Wedge34D1K2G1C0
  | 2 => x7Wedge34D1K2G1C0
  | 3 => x7Wedge34D1K2G1C0
  | 4 => x7Wedge34D1K2G1C0
  | 5 => x7Wedge34D1K2G1C1
  | 6 => x7Wedge34D1K2G1C2
  | 7 => x7Wedge34D1K2G1C3
  | 8 => x7Wedge34D1K2G1C4
  | 9 => x7Wedge34D1K2G1C5
  | 10 => x7Wedge34D1K2G1C6
  | 11 => x7Wedge34D1K2G1C7
  | _ => .floor []

def x7Wedge34D1K3G1C0 : X7Evidence := .floor [(0, (16875 / 61943)), (2, (248180 / 681373)), (4, (185013 / 681373)), (6, (248180 / 681373)), (10, (63167 / 4088238))]

def x7Wedge34D1K3G1C1 : X7Evidence := .floor [(0, (78750 / 310123)), (2, (993536 / 2791107)), (4, (677701 / 2791107)), (6, (1056703 / 2791107)), (11, (63167 / 2791107))]

def x7Wedge34D1K3G1C2 : X7Evidence := .floor [(0, (50625 / 248996)), (2, (1 / 3)), (4, (61331 / 373494)), (6, (312163 / 746988)), (12, (63167 / 1493976))]

def x7Wedge34D1K3G1C3 : X7Evidence := .floor [(0, (363125 / 942106)), (3, (1302100 / 2244429)), (4, (202901 / 2244429)), (12, (255191 / 4488858)), (13, (2905 / 748143))]

def x7Wedge34D1K3G1C4 : X7Evidence := .floor [(0, (726250 / 1870187)), (3, (4953400 / 8910891)), (4, (995909 / 8910891)), (12, (484882 / 8910891)), (13, (2905 / 2970297))]

def x7Wedge34D1K3G1C5 : X7Evidence := .floor [(0, (726250 / 1870187)), (3, (4953400 / 8910891)), (4, (995909 / 8910891)), (12, (484882 / 8910891)), (13, (2905 / 2970297))]

def x7Wedge34D1K3G1 : ℕ → X7Evidence
  | 0 => x7Wedge34D1K3G1C0
  | 1 => x7Wedge34D1K3G1C0
  | 2 => x7Wedge34D1K3G1C0
  | 3 => x7Wedge34D1K3G1C0
  | 4 => x7Wedge34D1K3G1C0
  | 5 => x7Wedge34D1K3G1C0
  | 6 => x7Wedge34D1K3G1C0
  | 7 => x7Wedge34D1K3G1C1
  | 8 => x7Wedge34D1K3G1C2
  | 9 => x7Wedge34D1K3G1C3
  | 10 => x7Wedge34D1K3G1C4
  | 11 => x7Wedge34D1K3G1C5
  | _ => .floor []

def x7Wedge34D1K4G1C0 : X7Evidence := .floor [(0, (50625 / 248996)), (2, (306 / 62249)), (4, (60719 / 248996)), (6, (63167 / 248996)), (10, (153 / 124498))]

def x7Wedge34D1K4G1C1 : X7Evidence := .floor [(0, (50625 / 234146)), (3, (4590 / 117073)), (4, (109423 / 468292)), (6, (109423 / 468292)), (10, (765 / 234146))]

def x7Wedge34D1K4G1C2 : X7Evidence := .floor [(0, (50625 / 234146)), (3, (4590 / 117073)), (4, (109423 / 468292)), (6, (109423 / 468292)), (10, (765 / 234146))]

def x7Wedge34D1K4G1C3 : X7Evidence := .floor [(0, (50625 / 234146)), (3, (4590 / 117073)), (4, (109423 / 468292)), (6, (109423 / 468292)), (10, (765 / 234146))]

def x7Wedge34D1K4G1 : ℕ → X7Evidence
  | 0 => x7Wedge34D1K4G1C0
  | 1 => x7Wedge34D1K4G1C0
  | 2 => x7Wedge34D1K4G1C0
  | 3 => x7Wedge34D1K4G1C0
  | 4 => x7Wedge34D1K4G1C0
  | 5 => x7Wedge34D1K4G1C0
  | 6 => x7Wedge34D1K4G1C0
  | 7 => x7Wedge34D1K4G1C0
  | 8 => x7Wedge34D1K4G1C0
  | 9 => x7Wedge34D1K4G1C1
  | 10 => x7Wedge34D1K4G1C2
  | 11 => x7Wedge34D1K4G1C3
  | _ => .floor []

def x7Wedge34D1K5G1C0 : X7Evidence := .floor [(0, (486371 / 37400)), (1, (238871 / 18700)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge34D1K5G1C1 : X7Evidence := .floor [(0, (486371 / 37400)), (1, (238871 / 18700)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge34D1K5G1 : ℕ → X7Evidence
  | 0 => x7Wedge34D1K5G1C0
  | 1 => x7Wedge34D1K5G1C0
  | 2 => x7Wedge34D1K5G1C0
  | 3 => x7Wedge34D1K5G1C0
  | 4 => x7Wedge34D1K5G1C0
  | 5 => x7Wedge34D1K5G1C0
  | 6 => x7Wedge34D1K5G1C0
  | 7 => x7Wedge34D1K5G1C0
  | 8 => x7Wedge34D1K5G1C0
  | 9 => x7Wedge34D1K5G1C0
  | 10 => x7Wedge34D1K5G1C0
  | 11 => x7Wedge34D1K5G1C1
  | _ => .floor []

def x7Wedge34D2K1G2C0 : X7Evidence := .floor [(0, (1670319 / 1496)), (1, (1670013 / 1496)), (2, (1 / 2)), (6, (1 / 2)), (10, (1 / 4))]

def x7Wedge34D2K1G2C1 : X7Evidence := .floor [(0, (2907887 / 2992)), (1, (2907649 / 2992)), (2, (1 / 4)), (6, (1 / 2)), (11, (1 / 4))]

def x7Wedge34D2K1G2C2 : X7Evidence := .floor [(0, (154696 / 187)), (1, (309409 / 374)), (6, (1 / 2)), (12, (1 / 4))]

def x7Wedge34D2K1G2C3 : X7Evidence := .floor [(0, (198017 / 374)), (1, (99017 / 187)), (4, (1 / 10)), (6, (1 / 2)), (13, (1 / 5))]

def x7Wedge34D2K1G2C4 : X7Evidence := .floor [(0, (123767 / 374)), (1, (61892 / 187)), (4, (1 / 6)), (6, (1 / 2)), (14, (1 / 6))]

def x7Wedge34D2K1G2C5 : X7Evidence := .floor [(0, (495119 / 2618)), (1, (247619 / 1309)), (4, (3 / 14)), (6, (1 / 2)), (15, (1 / 7))]

def x7Wedge34D2K1G2C6 : X7Evidence := .floor [(0, (4526875 / 13110944)), (3, (7163225 / 7808724)), (4, (7896457 / 31234896)), (15, (1 / 14)), (16, (3258863 / 62469792))]

def x7Wedge34D2K1G2C7 : X7Evidence := .floor [(0, (2843125 / 7506928)), (3, (316175 / 496782)), (4, (6164285 / 17884152)), (16, (1 / 16)), (17, (33892 / 2235519))]

def x7Wedge34D2K1G2C8 : X7Evidence := .floor [(0, (5909 / 14960)), (3, (1 / 2)), (4, (8420909 / 22275000)), (16, (241591 / 4950000)), (17, (33892 / 2784375))]

def x7Wedge34D2K1G2C9 : X7Evidence := .floor [(0, (5909 / 14960)), (3, (1 / 2)), (4, (8420909 / 22275000)), (16, (241591 / 4950000)), (17, (33892 / 2784375))]

def x7Wedge34D2K1G2 : ℕ → X7Evidence
  | 0 => x7Wedge34D2K1G2C0
  | 1 => x7Wedge34D2K1G2C0
  | 2 => x7Wedge34D2K1G2C0
  | 3 => x7Wedge34D2K1G2C1
  | 4 => x7Wedge34D2K1G2C2
  | 5 => x7Wedge34D2K1G2C3
  | 6 => x7Wedge34D2K1G2C4
  | 7 => x7Wedge34D2K1G2C5
  | 8 => x7Wedge34D2K1G2C6
  | 9 => x7Wedge34D2K1G2C7
  | 10 => x7Wedge34D2K1G2C8
  | 11 => x7Wedge34D2K1G2C9
  | _ => .floor []

def x7Wedge34D2K1G1C0 : X7Evidence := .floor [(0, (1670319 / 1496)), (1, (1670013 / 1496)), (2, (1 / 2)), (6, (1 / 2)), (10, (1 / 4))]

def x7Wedge34D2K1G1C1 : X7Evidence := .floor [(0, (154696 / 187)), (1, (309409 / 374)), (6, (1 / 2)), (11, (1 / 4))]

def x7Wedge34D2K1G1C2 : X7Evidence := .floor [(0, (123767 / 374)), (1, (61892 / 187)), (4, (1 / 6)), (6, (1 / 2)), (12, (1 / 6))]

def x7Wedge34D2K1G1C3 : X7Evidence := .floor [(0, (61909 / 748)), (1, (61943 / 748)), (4, (1 / 4)), (6, (1 / 2)), (13, (1 / 8))]

def x7Wedge34D2K1G1C4 : X7Evidence := .shell [(0, (312847 / 2720)), (1, (155347 / 1360)), (3, (7 / 4))] [[(1, (3611 / 29920)), (3, (1 / 4))], [(0, (708750 / 244991)), (3, (21420 / 244991)), (4, (4611989 / 979964)), (5, (1672097 / 979964)), (7, (3227723 / 489982))], [(1, (13403 / 5984)), (3, (5 / 4)), (5, 1), (6, 1)], [(1, (50625 / 123818)), (2, (306 / 61909)), (4, (1300701 / 247636)), (5, (1053065 / 247636)), (7, (185115 / 123818))]]

def x7Wedge34D2K1G1C5 : X7Evidence := .floor [(0, (5909 / 14960)), (3, (1 / 2)), (4, (8420909 / 22275000)), (13, (489091 / 8910000)), (14, (16946 / 2784375))]

def x7Wedge34D2K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge34D2K1G1C0
  | 1 => x7Wedge34D2K1G1C0
  | 2 => x7Wedge34D2K1G1C0
  | 3 => x7Wedge34D2K1G1C1
  | 4 => x7Wedge34D2K1G1C1
  | 5 => x7Wedge34D2K1G1C2
  | 6 => x7Wedge34D2K1G1C2
  | 7 => x7Wedge34D2K1G1C3
  | 8 => x7Wedge34D2K1G1C3
  | 9 => x7Wedge34D2K1G1C4
  | 10 => x7Wedge34D2K1G1C4
  | 11 => x7Wedge34D2K1G1C5
  | _ => .floor []

def x7Wedge34D2K2G2C0 : X7Evidence := .floor [(0, (253125 / 1238248)), (4, (309103 / 1238248)), (6, (309715 / 1238248)), (10, (153 / 1238248))]

def x7Wedge34D2K2G2C1 : X7Evidence := .floor [(0, (2075625 / 10155871)), (3, (1530 / 10155871)), (4, (10137511 / 40623484)), (6, (10161991 / 40623484)), (11, (1530 / 10155871))]

def x7Wedge34D2K2G2C2 : X7Evidence := .floor [(0, (810000 / 3964631)), (3, (1530 / 3964631)), (4, (3955451 / 15858524)), (6, (3967691 / 15858524)), (12, (765 / 3964631))]

def x7Wedge34D2K2G2C3 : X7Evidence := .floor [(0, (1164375 / 5702653)), (3, (4590 / 5702653)), (4, (5684293 / 22810612)), (6, (5708773 / 22810612)), (13, (1530 / 5702653))]

def x7Wedge34D2K2G2C4 : X7Evidence := .floor [(0, (354375 / 1738022)), (3, (1530 / 869011)), (4, (864421 / 3476044)), (6, (870541 / 3476044)), (14, (765 / 1738022))]

def x7Wedge34D2K2G2C5 : X7Evidence := .floor [(0, (50625 / 244046)), (3, (1530 / 122023)), (4, (121105 / 488092)), (6, (119881 / 488092)), (14, (153 / 244046))]

def x7Wedge34D2K2G2C6 : X7Evidence := .floor [(0, (50625 / 244046)), (3, (1530 / 122023)), (4, (121105 / 488092)), (6, (119881 / 488092)), (14, (153 / 244046))]

def x7Wedge34D2K2G2C7 : X7Evidence := .floor [(0, (50625 / 244046)), (3, (1530 / 122023)), (4, (121105 / 488092)), (6, (119881 / 488092)), (14, (153 / 244046))]

def x7Wedge34D2K2G2 : ℕ → X7Evidence
  | 0 => x7Wedge34D2K2G2C0
  | 1 => x7Wedge34D2K2G2C0
  | 2 => x7Wedge34D2K2G2C0
  | 3 => x7Wedge34D2K2G2C0
  | 4 => x7Wedge34D2K2G2C0
  | 5 => x7Wedge34D2K2G2C1
  | 6 => x7Wedge34D2K2G2C2
  | 7 => x7Wedge34D2K2G2C3
  | 8 => x7Wedge34D2K2G2C4
  | 9 => x7Wedge34D2K2G2C5
  | 10 => x7Wedge34D2K2G2C6
  | 11 => x7Wedge34D2K2G2C7
  | _ => .floor []

def x7Wedge34D2K2G1C0 : X7Evidence := .floor [(0, (253125 / 1238248)), (4, (309103 / 1238248)), (6, (309715 / 1238248)), (10, (153 / 1238248))]

def x7Wedge34D2K2G1C1 : X7Evidence := .floor [(0, (810000 / 3964631)), (3, (1530 / 3964631)), (4, (3955451 / 15858524)), (6, (3967691 / 15858524)), (11, (765 / 3964631))]

def x7Wedge34D2K2G1C2 : X7Evidence := .floor [(0, (354375 / 1738022)), (3, (1530 / 869011)), (4, (864421 / 3476044)), (6, (870541 / 3476044)), (12, (765 / 1738022))]

def x7Wedge34D2K2G1C3 : X7Evidence := .floor [(0, (50625 / 244046)), (3, (1530 / 122023)), (4, (121105 / 488092)), (6, (119881 / 488092)), (12, (153 / 244046))]

def x7Wedge34D2K2G1C4 : X7Evidence := .floor [(0, (50625 / 244046)), (3, (1530 / 122023)), (4, (121105 / 488092)), (6, (119881 / 488092)), (12, (153 / 244046))]

def x7Wedge34D2K2G1 : ℕ → X7Evidence
  | 0 => x7Wedge34D2K2G1C0
  | 1 => x7Wedge34D2K2G1C0
  | 2 => x7Wedge34D2K2G1C0
  | 3 => x7Wedge34D2K2G1C0
  | 4 => x7Wedge34D2K2G1C0
  | 5 => x7Wedge34D2K2G1C1
  | 6 => x7Wedge34D2K2G1C1
  | 7 => x7Wedge34D2K2G1C2
  | 8 => x7Wedge34D2K2G1C2
  | 9 => x7Wedge34D2K2G1C3
  | 10 => x7Wedge34D2K2G1C3
  | 11 => x7Wedge34D2K2G1C4
  | _ => .floor []

def x7Wedge34D3K1G3C0 : X7Evidence := .floor [(0, (433057 / 561)), (1, (432989 / 561)), (6, (1 / 3)), (10, (1 / 6))]

def x7Wedge34D3K1G3C1 : X7Evidence := .floor [(0, (247432 / 561)), (1, (247364 / 561)), (4, (1 / 9)), (6, (1 / 3)), (11, (1 / 9))]

def x7Wedge34D3K1G3C2 : X7Evidence := .floor [(0, (309239 / 1122)), (1, (309103 / 1122)), (4, (1 / 6)), (6, (1 / 3)), (12, (1 / 12))]

def x7Wedge34D3K1G3C3 : X7Evidence := .floor [(0, (98932 / 561)), (1, (98864 / 561)), (4, (1 / 5)), (6, (1 / 3)), (13, (1 / 15))]

def x7Wedge34D3K1G3C4 : X7Evidence := .floor [(0, (61807 / 561)), (1, (61739 / 561)), (4, (2 / 9)), (6, (1 / 3)), (14, (1 / 18))]

def x7Wedge34D3K1G3C5 : X7Evidence := .floor [(0, (247024 / 3927)), (1, (246548 / 3927)), (4, (5 / 21)), (6, (1 / 3)), (15, (1 / 21))]

def x7Wedge34D3K1G3C6 : X7Evidence := .floor [(0, (1178125 / 3277736)), (3, (1558775 / 1952181)), (4, (1601899 / 7808724)), (15, (1 / 21)), (16, (257321 / 15617448))]

def x7Wedge34D3K1G3C7 : X7Evidence := .floor [(0, (1403 / 3740)), (3, (2 / 3)), (4, (1362653 / 5568750)), (15, (59069 / 2784375)), (16, (257321 / 11137500))]

def x7Wedge34D3K1G3C8 : X7Evidence := .floor [(0, (1403 / 3740)), (3, (2 / 3)), (4, (1362653 / 5568750)), (15, (59069 / 2784375)), (16, (257321 / 11137500))]

def x7Wedge34D3K1G3C9 : X7Evidence := .floor [(0, (1403 / 3740)), (3, (2 / 3)), (4, (1362653 / 5568750)), (15, (59069 / 2784375)), (16, (257321 / 11137500))]

def x7Wedge34D3K1G3 : ℕ → X7Evidence
  | 0 => x7Wedge34D3K1G3C0
  | 1 => x7Wedge34D3K1G3C0
  | 2 => x7Wedge34D3K1G3C0
  | 3 => x7Wedge34D3K1G3C1
  | 4 => x7Wedge34D3K1G3C2
  | 5 => x7Wedge34D3K1G3C3
  | 6 => x7Wedge34D3K1G3C4
  | 7 => x7Wedge34D3K1G3C5
  | 8 => x7Wedge34D3K1G3C6
  | 9 => x7Wedge34D3K1G3C7
  | 10 => x7Wedge34D3K1G3C8
  | 11 => x7Wedge34D3K1G3C9
  | _ => .floor []

def x7Wedge34D3K1G1C0 : X7Evidence := .floor [(0, (247432 / 561)), (1, (247364 / 561)), (4, (1 / 9)), (6, (1 / 3)), (10, (1 / 9))]

def x7Wedge34D3K1G1C1 : X7Evidence := .floor [(0, (61807 / 561)), (1, (61739 / 561)), (4, (2 / 9)), (6, (1 / 3)), (11, (1 / 18))]

def x7Wedge34D3K1G1C2 : X7Evidence := .floor [(0, (10000 / 82797)), (3, (2720 / 745173)), (4, (1733297 / 6706557)), (6, (1 / 3)), (12, (251111 / 6706557))]

def x7Wedge34D3K1G1C3 : X7Evidence := .floor [(0, (172500 / 737693)), (3, (15640 / 2213079)), (4, (6137015 / 19917711)), (6, (162194 / 737693)), (12, (251111 / 19917711))]

def x7Wedge34D3K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge34D3K1G1C0
  | 1 => x7Wedge34D3K1G1C0
  | 2 => x7Wedge34D3K1G1C0
  | 3 => x7Wedge34D3K1G1C0
  | 4 => x7Wedge34D3K1G1C1
  | 5 => x7Wedge34D3K1G1C1
  | 6 => x7Wedge34D3K1G1C1
  | 7 => x7Wedge34D3K1G1C2
  | 8 => x7Wedge34D3K1G1C2
  | 9 => x7Wedge34D3K1G1C2
  | 10 => x7Wedge34D3K1G1C3
  | 11 => x7Wedge34D3K1G1C3
  | _ => .floor []

def x7Wedge34D4K1G4C0 : X7Evidence := .floor [(0, (22500 / 110011)), (3, (170 / 990099)), (4, (989419 / 3960396)), (6, (1 / 4)), (10, (85 / 990099))]

def x7Wedge34D4K1G4C1 : X7Evidence := .floor [(0, (39375 / 192533)), (3, (170 / 577599)), (4, (1731437 / 6931188)), (6, (1 / 4)), (11, (170 / 1732797))]

def x7Wedge34D4K1G4C2 : X7Evidence := .floor [(0, (16875 / 82522)), (3, (170 / 371349)), (4, (371009 / 1485396)), (6, (1 / 4)), (12, (85 / 742698))]

def x7Wedge34D4K1G4C3 : X7Evidence := .floor [(0, (5625 / 27511)), (3, (170 / 247599)), (4, (247327 / 990396)), (6, (1 / 4)), (13, (34 / 247599))]

def x7Wedge34D4K1G4C4 : X7Evidence := .floor [(0, (11250 / 55033)), (3, (170 / 165099)), (4, (494617 / 1981188)), (6, (1 / 4)), (14, (85 / 495297))]

def x7Wedge34D4K1G4C5 : X7Evidence := .floor [(0, (16875 / 82577)), (3, (1190 / 743193)), (4, (741833 / 2972772)), (6, (1 / 4)), (15, (170 / 743193))]

def x7Wedge34D4K1G4C6 : X7Evidence := .floor [(0, (50625 / 213851)), (3, (32130 / 213851)), (4, (201611 / 855404)), (6, (171011 / 855404)), (15, (1530 / 213851))]

def x7Wedge34D4K1G4C7 : X7Evidence := .floor [(0, (50625 / 213851)), (3, (32130 / 213851)), (4, (201611 / 855404)), (6, (171011 / 855404)), (15, (1530 / 213851))]

def x7Wedge34D4K1G4C8 : X7Evidence := .floor [(0, (50625 / 213851)), (3, (32130 / 213851)), (4, (201611 / 855404)), (6, (171011 / 855404)), (15, (1530 / 213851))]

def x7Wedge34D4K1G4C9 : X7Evidence := .floor [(0, (50625 / 213851)), (3, (32130 / 213851)), (4, (201611 / 855404)), (6, (171011 / 855404)), (15, (1530 / 213851))]

def x7Wedge34D4K1G4 : ℕ → X7Evidence
  | 0 => x7Wedge34D4K1G4C0
  | 1 => x7Wedge34D4K1G4C0
  | 2 => x7Wedge34D4K1G4C0
  | 3 => x7Wedge34D4K1G4C1
  | 4 => x7Wedge34D4K1G4C2
  | 5 => x7Wedge34D4K1G4C3
  | 6 => x7Wedge34D4K1G4C4
  | 7 => x7Wedge34D4K1G4C5
  | 8 => x7Wedge34D4K1G4C6
  | 9 => x7Wedge34D4K1G4C7
  | 10 => x7Wedge34D4K1G4C8
  | 11 => x7Wedge34D4K1G4C9
  | _ => .floor []

def x7Wedge34D4K1G1C0 : X7Evidence := .floor [(0, (16875 / 82522)), (3, (170 / 371349)), (4, (371009 / 1485396)), (6, (1 / 4)), (10, (85 / 742698))]

def x7Wedge34D4K1G1C1 : X7Evidence := .floor [(0, (5625 / 27544)), (3, (85 / 30987)), (4, (15451 / 61974)), (6, (1 / 4)), (11, (85 / 247896))]

def x7Wedge34D4K1G1C2 : X7Evidence := .floor [(0, (354375 / 1713272)), (3, (2295 / 214159)), (4, (106697 / 428318)), (6, (211099 / 856636)), (11, (765 / 1713272))]

def x7Wedge34D4K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge34D4K1G1C0
  | 1 => x7Wedge34D4K1G1C0
  | 2 => x7Wedge34D4K1G1C0
  | 3 => x7Wedge34D4K1G1C0
  | 4 => x7Wedge34D4K1G1C0
  | 5 => x7Wedge34D4K1G1C1
  | 6 => x7Wedge34D4K1G1C1
  | 7 => x7Wedge34D4K1G1C1
  | 8 => x7Wedge34D4K1G1C1
  | 9 => x7Wedge34D4K1G1C2
  | 10 => x7Wedge34D4K1G1C2
  | 11 => x7Wedge34D4K1G1C2
  | _ => .floor []

def x7Wedge34D4K1G2C0 : X7Evidence := .floor [(0, (22500 / 110011)), (3, (170 / 990099)), (4, (989419 / 3960396)), (6, (1 / 4)), (10, (85 / 990099))]

def x7Wedge34D4K1G2C1 : X7Evidence := .floor [(0, (16875 / 82522)), (3, (170 / 371349)), (4, (371009 / 1485396)), (6, (1 / 4)), (11, (85 / 742698))]

def x7Wedge34D4K1G2C2 : X7Evidence := .floor [(0, (11250 / 55033)), (3, (170 / 165099)), (4, (494617 / 1981188)), (6, (1 / 4)), (12, (85 / 495297))]

def x7Wedge34D4K1G2C3 : X7Evidence := .floor [(0, (5625 / 27544)), (3, (85 / 30987)), (4, (15451 / 61974)), (6, (1 / 4)), (13, (85 / 247896))]

def x7Wedge34D4K1G2C4 : X7Evidence := .floor [(0, (354375 / 1713272)), (3, (2295 / 214159)), (4, (106697 / 428318)), (6, (211099 / 856636)), (13, (765 / 1713272))]

def x7Wedge34D4K1G2C5 : X7Evidence := .floor [(0, (354375 / 1713272)), (3, (2295 / 214159)), (4, (106697 / 428318)), (6, (211099 / 856636)), (13, (765 / 1713272))]

def x7Wedge34D4K1G2 : ℕ → X7Evidence
  | 0 => x7Wedge34D4K1G2C0
  | 1 => x7Wedge34D4K1G2C0
  | 2 => x7Wedge34D4K1G2C0
  | 3 => x7Wedge34D4K1G2C1
  | 4 => x7Wedge34D4K1G2C1
  | 5 => x7Wedge34D4K1G2C2
  | 6 => x7Wedge34D4K1G2C2
  | 7 => x7Wedge34D4K1G2C3
  | 8 => x7Wedge34D4K1G2C3
  | 9 => x7Wedge34D4K1G2C4
  | 10 => x7Wedge34D4K1G2C4
  | 11 => x7Wedge34D4K1G2C5
  | _ => .floor []

def x7Wedge34D5K1G5C0 : X7Evidence := .floor [(0, (486371 / 37400)), (1, (238871 / 18700)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge34D5K1G5C1 : X7Evidence := .floor [(0, (486371 / 37400)), (1, (238871 / 18700)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge34D5K1G5C2 : X7Evidence := .floor [(0, (486371 / 37400)), (1, (238871 / 18700)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge34D5K1G5C3 : X7Evidence := .floor [(0, (486371 / 37400)), (1, (238871 / 18700)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge34D5K1G5C4 : X7Evidence := .floor [(0, (486371 / 37400)), (1, (238871 / 18700)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge34D5K1G5C5 : X7Evidence := .floor [(0, (486371 / 37400)), (1, (238871 / 18700)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge34D5K1G5C6 : X7Evidence := .floor [(0, (486371 / 37400)), (1, (238871 / 18700)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge34D5K1G5C7 : X7Evidence := .floor [(0, (486371 / 37400)), (1, (238871 / 18700)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge34D5K1G5C8 : X7Evidence := .floor [(0, (486371 / 37400)), (1, (238871 / 18700)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge34D5K1G5C9 : X7Evidence := .floor [(0, (486371 / 37400)), (1, (238871 / 18700)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge34D5K1G5 : ℕ → X7Evidence
  | 0 => x7Wedge34D5K1G5C0
  | 1 => x7Wedge34D5K1G5C0
  | 2 => x7Wedge34D5K1G5C0
  | 3 => x7Wedge34D5K1G5C1
  | 4 => x7Wedge34D5K1G5C2
  | 5 => x7Wedge34D5K1G5C3
  | 6 => x7Wedge34D5K1G5C4
  | 7 => x7Wedge34D5K1G5C5
  | 8 => x7Wedge34D5K1G5C6
  | 9 => x7Wedge34D5K1G5C7
  | 10 => x7Wedge34D5K1G5C8
  | 11 => x7Wedge34D5K1G5C9
  | _ => .floor []

def x7Wedge34D5K1G1C0 : X7Evidence := .floor [(0, (486371 / 37400)), (1, (238871 / 18700)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge34D5K1G1C1 : X7Evidence := .floor [(0, (486371 / 37400)), (1, (238871 / 18700)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge34D5K1G1C2 : X7Evidence := .floor [(0, (486371 / 37400)), (1, (238871 / 18700)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Wedge34D5K1G1 : ℕ → X7Evidence
  | 0 => x7Wedge34D5K1G1C0
  | 1 => x7Wedge34D5K1G1C0
  | 2 => x7Wedge34D5K1G1C0
  | 3 => x7Wedge34D5K1G1C0
  | 4 => x7Wedge34D5K1G1C0
  | 5 => x7Wedge34D5K1G1C0
  | 6 => x7Wedge34D5K1G1C1
  | 7 => x7Wedge34D5K1G1C1
  | 8 => x7Wedge34D5K1G1C1
  | 9 => x7Wedge34D5K1G1C1
  | 10 => x7Wedge34D5K1G1C1
  | 11 => x7Wedge34D5K1G1C2
  | _ => .floor []

def x7Wedge34Cases : X7Type → ℕ → X7Evidence
  | ⟨1, 1, 0⟩ => x7Wedge34D1K1G1
  | ⟨1, 2, 0⟩ => x7Wedge34D1K2G1
  | ⟨1, 3, 0⟩ => x7Wedge34D1K3G1
  | ⟨1, 4, 0⟩ => x7Wedge34D1K4G1
  | ⟨1, 5, 0⟩ => x7Wedge34D1K5G1
  | ⟨2, 1, 0⟩ => x7Wedge34D2K1G2
  | ⟨2, 1, 1⟩ => x7Wedge34D2K1G1
  | ⟨2, 2, 0⟩ => x7Wedge34D2K2G2
  | ⟨2, 2, 1⟩ => x7Wedge34D2K2G1
  | ⟨3, 1, 0⟩ => x7Wedge34D3K1G3
  | ⟨3, 1, 1⟩ => x7Wedge34D3K1G1
  | ⟨3, 1, 2⟩ => x7Wedge34D3K1G1
  | ⟨4, 1, 0⟩ => x7Wedge34D4K1G4
  | ⟨4, 1, 1⟩ => x7Wedge34D4K1G1
  | ⟨4, 1, 2⟩ => x7Wedge34D4K1G2
  | ⟨4, 1, 3⟩ => x7Wedge34D4K1G1
  | ⟨5, 1, 0⟩ => x7Wedge34D5K1G5
  | ⟨5, 1, 1⟩ => x7Wedge34D5K1G1
  | ⟨5, 1, 2⟩ => x7Wedge34D5K1G1
  | ⟨5, 1, 3⟩ => x7Wedge34D5K1G1
  | ⟨5, 1, 4⟩ => x7Wedge34D5K1G1
  | _ => fun _ => .floor []

theorem x7Wedge34Cases_ok : ∀ ty ∈ x7Types, ∀ q ≤ 11,
    (x7Wedge34Cases ty q).ok x7Wedge34Cell ty q = true := by
  intro ty hty q hq
  simp only [x7Types, List.mem_cons, List.not_mem_nil, or_false] at hty
  rcases hty with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> interval_cases q <;> decide +kernel

def x7Wedge34Strip : X7Strip x7Types := ⟨x7Wedge34Cell, x7Wedge34Cases, x7Wedge34Cases_ok⟩

end Erdos361.Certificates.Row24Signed
