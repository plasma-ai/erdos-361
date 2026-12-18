module

public import Erdos361.Certificates.Row24Signed.X7Checker
import Mathlib.Tactic.IntervalCases

/-! # Donor cuts for the lower packing reduction -/

@[expose] public section

namespace Erdos361.Certificates.Row24Signed

def x7Reduce19Cell : Cell := ⟨(61741 / 140000), (1297 / 2940), (18 / 77), (-24 / 77), (-241808709 / 439000000), (16317 / 10975), 0⟩

def x7Reduce19D1K2G1C0 : X7Evidence := .floor [(1, (630 / 1643)), (2, 1), (4, (4843 / 11501)), (6, (6053 / 11501)), (10, (605 / 23002))]

def x7Reduce19D1K2G1C1 : X7Evidence := .floor [(0, (42377000 / 101409)), (1, (2020231 / 4829)), (2, (5 / 6)), (6, (2 / 3)), (11, (1 / 6))]

def x7Reduce19D1K2G1C2 : X7Evidence := .floor [(0, (31481000 / 101409)), (1, (1501123 / 4829)), (2, (2 / 3)), (6, (2 / 3)), (12, (1 / 6))]

def x7Reduce19D1K2G1C3 : X7Evidence := .floor [(0, (20585000 / 101409)), (1, (982015 / 4829)), (2, (1 / 2)), (6, (2 / 3)), (13, (1 / 6))]

def x7Reduce19D1K2G1C4 : X7Evidence := .floor [(0, (9689000 / 101409)), (1, (462907 / 4829)), (2, (1 / 3)), (6, (2 / 3)), (14, (1 / 6))]

def x7Reduce19D1K2G1C5 : X7Evidence := .floor [(1, (196 / 485)), (2, (203 / 2425)), (5, (1207 / 7275)), (6, (2019 / 2425)), (15, (1816 / 7275))]

def x7Reduce19D1K2G1C6 : X7Evidence := .floor [(0, (542447339 / 7881246714)), (3, (1840675 / 8976363)), (4, (2051509 / 5984242)), (6, (1451467 / 17952726)), (15, (470306 / 8976363))]

def x7Reduce19D1K2G1C7 : X7Evidence := .floor [(0, (542447339 / 7881246714)), (3, (1840675 / 8976363)), (4, (2051509 / 5984242)), (6, (1451467 / 17952726)), (15, (470306 / 8976363))]

def x7Reduce19D1K2G1 : ℕ → X7Evidence
  | 0 => x7Reduce19D1K2G1C0
  | 1 => x7Reduce19D1K2G1C0
  | 2 => x7Reduce19D1K2G1C0
  | 3 => x7Reduce19D1K2G1C0
  | 4 => x7Reduce19D1K2G1C0
  | 5 => x7Reduce19D1K2G1C1
  | 6 => x7Reduce19D1K2G1C2
  | 7 => x7Reduce19D1K2G1C3
  | 8 => x7Reduce19D1K2G1C4
  | 9 => x7Reduce19D1K2G1C5
  | 10 => x7Reduce19D1K2G1C6
  | 11 => x7Reduce19D1K2G1C7
  | _ => .floor []

def x7Reduce19D1K5G1C0 : X7Evidence := .floor [(0, (3003427 / 1207250)), (1, (3055101 / 1207250)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce19D1K5G1C1 : X7Evidence := .floor [(0, (3003427 / 1207250)), (1, (3055101 / 1207250)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce19D1K5G1 : ℕ → X7Evidence
  | 0 => x7Reduce19D1K5G1C0
  | 1 => x7Reduce19D1K5G1C0
  | 2 => x7Reduce19D1K5G1C0
  | 3 => x7Reduce19D1K5G1C0
  | 4 => x7Reduce19D1K5G1C0
  | 5 => x7Reduce19D1K5G1C0
  | 6 => x7Reduce19D1K5G1C0
  | 7 => x7Reduce19D1K5G1C0
  | 8 => x7Reduce19D1K5G1C0
  | 9 => x7Reduce19D1K5G1C0
  | 10 => x7Reduce19D1K5G1C0
  | 11 => x7Reduce19D1K5G1C1
  | _ => .floor []

def x7Reduce19D2K1G2C0 : X7Evidence := .floor [(0, (42371500 / 33803)), (1, (12108087 / 9658)), (2, (1 / 2)), (6, (1 / 2)), (10, (1 / 4))]

def x7Reduce19D2K1G2C1 : X7Evidence := .floor [(0, (36923500 / 33803)), (1, (10550763 / 9658)), (2, (1 / 4)), (6, (1 / 2)), (11, (1 / 4))]

def x7Reduce19D2K1G2C2 : X7Evidence := .floor [(0, (4496500 / 4829)), (1, (8993439 / 9658)), (6, (1 / 2)), (12, (1 / 4))]

def x7Reduce19D2K1G2C3 : X7Evidence := .floor [(0, (2879500 / 4829)), (1, (5759439 / 9658)), (4, (1 / 10)), (6, (1 / 2)), (13, (1 / 5))]

def x7Reduce19D2K1G2C4 : X7Evidence := .floor [(0, (1801500 / 4829)), (1, (3603439 / 9658)), (4, (1 / 6)), (6, (1 / 2)), (14, (1 / 6))]

def x7Reduce19D2K1G2C5 : X7Evidence := .floor [(0, (1031500 / 4829)), (1, (2063439 / 9658)), (4, (3 / 14)), (6, (1 / 2)), (15, (1 / 7))]

def x7Reduce19D2K1G2C6 : X7Evidence := .floor [(0, (454000 / 4829)), (1, (908439 / 9658)), (4, (1 / 4)), (6, (1 / 2)), (16, (1 / 8))]

def x7Reduce19D2K1G2C7 : X7Evidence := .floor [(1, (425925595 / 262596191)), (3, (40937500 / 29310281)), (4, (123619945 / 703446744)), (16, (1 / 16)), (17, (17521573 / 175861686))]

def x7Reduce19D2K1G2C8 : X7Evidence := .floor [(1, (69737 / 241450)), (3, (1 / 2)), (4, (623896573 / 1617000000)), (16, (14810281 / 1078000000)), (17, (17521573 / 404250000))]

def x7Reduce19D2K1G2C9 : X7Evidence := .floor [(1, (69737 / 241450)), (3, (1 / 2)), (4, (623896573 / 1617000000)), (16, (14810281 / 1078000000)), (17, (17521573 / 404250000))]

def x7Reduce19D2K1G2 : ℕ → X7Evidence
  | 0 => x7Reduce19D2K1G2C0
  | 1 => x7Reduce19D2K1G2C0
  | 2 => x7Reduce19D2K1G2C0
  | 3 => x7Reduce19D2K1G2C1
  | 4 => x7Reduce19D2K1G2C2
  | 5 => x7Reduce19D2K1G2C3
  | 6 => x7Reduce19D2K1G2C4
  | 7 => x7Reduce19D2K1G2C5
  | 8 => x7Reduce19D2K1G2C6
  | 9 => x7Reduce19D2K1G2C7
  | 10 => x7Reduce19D2K1G2C8
  | 11 => x7Reduce19D2K1G2C9
  | _ => .floor []

def x7Reduce19D2K1G1C0 : X7Evidence := .floor [(0, (42371500 / 33803)), (1, (12108087 / 9658)), (2, (1 / 2)), (6, (1 / 2)), (10, (1 / 4))]

def x7Reduce19D2K1G1C1 : X7Evidence := .floor [(0, (4496500 / 4829)), (1, (8993439 / 9658)), (6, (1 / 2)), (11, (1 / 4))]

def x7Reduce19D2K1G1C2 : X7Evidence := .floor [(0, (1801500 / 4829)), (1, (3603439 / 9658)), (4, (1 / 6)), (6, (1 / 2)), (12, (1 / 6))]

def x7Reduce19D2K1G1C3 : X7Evidence := .floor [(0, (454000 / 4829)), (1, (908439 / 9658)), (4, (1 / 4)), (6, (1 / 2)), (13, (1 / 8))]

def x7Reduce19D2K1G1C4 : X7Evidence := .shell [(0, (4283999 / 87800)), (1, (4424637 / 87800)), (3, (7 / 4))] [[(1, (223387 / 482900)), (3, (1 / 4))], [(0, (223360669 / 317863218)), (3, (757925 / 362031)), (4, (5362739 / 1448124)), (5, (1018367 / 1448124)), (7, (6222253 / 724062))], [(1, (381427 / 96580)), (3, (5 / 4)), (5, 1), (6, 1)], [(1, (1470 / 3023)), (2, (609 / 6046)), (4, (16023 / 3023)), (5, (13000 / 3023)), (7, (4230 / 3023))]]

def x7Reduce19D2K1G1C5 : X7Evidence := .floor [(1, (69737 / 241450)), (3, (1 / 2)), (4, (623896573 / 1617000000)), (13, (22903427 / 646800000)), (14, (17521573 / 808500000))]

def x7Reduce19D2K1G1 : ℕ → X7Evidence
  | 0 => x7Reduce19D2K1G1C0
  | 1 => x7Reduce19D2K1G1C0
  | 2 => x7Reduce19D2K1G1C0
  | 3 => x7Reduce19D2K1G1C1
  | 4 => x7Reduce19D2K1G1C1
  | 5 => x7Reduce19D2K1G1C2
  | 6 => x7Reduce19D2K1G1C2
  | 7 => x7Reduce19D2K1G1C3
  | 8 => x7Reduce19D2K1G1C3
  | 9 => x7Reduce19D2K1G1C4
  | 10 => x7Reduce19D2K1G1C4
  | 11 => x7Reduce19D2K1G1C5
  | _ => .floor []

def x7Reduce19D2K2G2C0 : X7Evidence := .floor [(0, (175000 / 860849)), (4, (211964 / 860849)), (6, (216295 / 860849)), (10, (4331 / 3443396))]

def x7Reduce19D2K2G2C1 : X7Evidence := .floor [(0, (12323908667 / 61405969636)), (3, (108275 / 69938462)), (4, (34319581 / 139876924)), (6, (35185781 / 139876924)), (11, (108275 / 69938462))]

def x7Reduce19D2K2G2C2 : X7Evidence := .floor [(0, (4641408667 / 23614698536)), (3, (108275 / 26896012)), (4, (13123181 / 53792024)), (6, (13556281 / 53792024)), (12, (108275 / 53792024))]

def x7Reduce19D2K2G2C3 : X7Evidence := .floor [(0, (6241726001 / 33052824508)), (3, (324825 / 37645586)), (4, (18173143 / 75291172)), (6, (19039343 / 75291172)), (13, (108275 / 37645586))]

def x7Reduce19D2K2G2C4 : X7Evidence := .floor [(0, (72741697 / 429005726)), (3, (108275 / 5374787)), (4, (2524981 / 10749574)), (6, (2741531 / 10749574)), (14, (108275 / 21499148))]

def x7Reduce19D2K2G2C5 : X7Evidence := .floor [(0, (31908667 / 939935876)), (3, (108275 / 1070542)), (4, (405341 / 2141084)), (6, (578581 / 2141084)), (15, (21655 / 1070542))]

def x7Reduce19D2K2G2C6 : X7Evidence := .floor [(0, (733899341 / 15762493428)), (3, (2490325 / 17952726)), (4, (2775571 / 11968484)), (6, (7243963 / 35905452)), (15, (108275 / 17952726))]

def x7Reduce19D2K2G2C7 : X7Evidence := .floor [(0, (733899341 / 15762493428)), (3, (2490325 / 17952726)), (4, (2775571 / 11968484)), (6, (7243963 / 35905452)), (15, (108275 / 17952726))]

def x7Reduce19D2K2G2 : ℕ → X7Evidence
  | 0 => x7Reduce19D2K2G2C0
  | 1 => x7Reduce19D2K2G2C0
  | 2 => x7Reduce19D2K2G2C0
  | 3 => x7Reduce19D2K2G2C0
  | 4 => x7Reduce19D2K2G2C0
  | 5 => x7Reduce19D2K2G2C1
  | 6 => x7Reduce19D2K2G2C2
  | 7 => x7Reduce19D2K2G2C3
  | 8 => x7Reduce19D2K2G2C4
  | 9 => x7Reduce19D2K2G2C5
  | 10 => x7Reduce19D2K2G2C6
  | 11 => x7Reduce19D2K2G2C7
  | _ => .floor []

def x7Reduce19D2K2G1C0 : X7Evidence := .floor [(0, (175000 / 860849)), (4, (211964 / 860849)), (6, (216295 / 860849)), (10, (4331 / 3443396))]

def x7Reduce19D2K2G1C1 : X7Evidence := .floor [(0, (4641408667 / 23614698536)), (3, (108275 / 26896012)), (4, (13123181 / 53792024)), (6, (13556281 / 53792024)), (11, (108275 / 53792024))]

def x7Reduce19D2K2G1C2 : X7Evidence := .floor [(0, (72741697 / 429005726)), (3, (108275 / 5374787)), (4, (2524981 / 10749574)), (6, (2741531 / 10749574)), (12, (108275 / 21499148))]

def x7Reduce19D2K2G1C3 : X7Evidence := .shell [(0, (4283999 / 87800)), (1, (4424637 / 87800)), (3, (7 / 4))] [[(1, (223387 / 482900)), (3, (1 / 4))], [(0, (223360669 / 317863218)), (3, (757925 / 362031)), (4, (6810863 / 1448124)), (5, (5362739 / 1448124)), (7, (6222253 / 724062))], [(1, (5145 / 5437)), (2, (4263 / 21748)), (5, (3931 / 5437)), (6, (17817 / 5437)), (7, (41658 / 5437))], [(1, (1470 / 3023)), (2, (609 / 6046)), (4, (6954 / 3023)), (5, (16023 / 3023)), (7, (4230 / 3023))]]

def x7Reduce19D2K2G1C4 : X7Evidence := .floor [(0, (177392061 / 1493737888)), (3, (1407575 / 18714256)), (4, (9032303 / 37428512)), (6, (8382653 / 37428512)), (13, (108275 / 37428512))]

def x7Reduce19D2K2G1 : ℕ → X7Evidence
  | 0 => x7Reduce19D2K2G1C0
  | 1 => x7Reduce19D2K2G1C0
  | 2 => x7Reduce19D2K2G1C0
  | 3 => x7Reduce19D2K2G1C0
  | 4 => x7Reduce19D2K2G1C0
  | 5 => x7Reduce19D2K2G1C1
  | 6 => x7Reduce19D2K2G1C1
  | 7 => x7Reduce19D2K2G1C2
  | 8 => x7Reduce19D2K2G1C2
  | 9 => x7Reduce19D2K2G1C3
  | 10 => x7Reduce19D2K2G1C3
  | 11 => x7Reduce19D2K2G1C4
  | _ => .floor []

def x7Reduce19D3K1G3C0 : X7Evidence := .floor [(0, (12538000 / 14487)), (1, (4178748 / 4829)), (6, (1 / 3)), (10, (1 / 6))]

def x7Reduce19D3K1G3C1 : X7Evidence := .floor [(0, (7148000 / 14487)), (1, (7146244 / 14487)), (4, (1 / 9)), (6, (1 / 3)), (11, (1 / 9))]

def x7Reduce19D3K1G3C2 : X7Evidence := .floor [(0, (4453000 / 14487)), (1, (1483748 / 4829)), (4, (1 / 6)), (6, (1 / 3)), (12, (1 / 12))]

def x7Reduce19D3K1G3C3 : X7Evidence := .floor [(0, (2836000 / 14487)), (1, (944748 / 4829)), (4, (1 / 5)), (6, (1 / 3)), (13, (1 / 15))]

def x7Reduce19D3K1G3C4 : X7Evidence := .floor [(0, (586000 / 4829)), (1, (1756244 / 14487)), (4, (2 / 9)), (6, (1 / 3)), (14, (1 / 18))]

def x7Reduce19D3K1G3C5 : X7Evidence := .floor [(0, (988000 / 14487)), (1, (328748 / 4829)), (4, (5 / 21)), (6, (1 / 3)), (15, (1 / 21))]

def x7Reduce19D3K1G3C6 : X7Evidence := .floor [(0, (410500 / 14487)), (1, (136248 / 4829)), (4, (1 / 4)), (6, (1 / 3)), (16, (1 / 24))]

def x7Reduce19D3K1G3C7 : X7Evidence := .floor [(1, (276353095 / 262596191)), (3, (89125000 / 87930843)), (4, (20271929 / 117241124)), (16, (1 / 24)), (17, (1129794 / 29310281))]

def x7Reduce19D3K1G3C8 : X7Evidence := .floor [(1, (64783 / 120725)), (3, (2 / 3)), (4, (34252397 / 134750000)), (16, (18435281 / 808500000)), (17, (564897 / 33687500))]

def x7Reduce19D3K1G3C9 : X7Evidence := .floor [(1, (64783 / 120725)), (3, (2 / 3)), (4, (34252397 / 134750000)), (16, (18435281 / 808500000)), (17, (564897 / 33687500))]

def x7Reduce19D3K1G3 : ℕ → X7Evidence
  | 0 => x7Reduce19D3K1G3C0
  | 1 => x7Reduce19D3K1G3C0
  | 2 => x7Reduce19D3K1G3C0
  | 3 => x7Reduce19D3K1G3C1
  | 4 => x7Reduce19D3K1G3C2
  | 5 => x7Reduce19D3K1G3C3
  | 6 => x7Reduce19D3K1G3C4
  | 7 => x7Reduce19D3K1G3C5
  | 8 => x7Reduce19D3K1G3C6
  | 9 => x7Reduce19D3K1G3C7
  | 10 => x7Reduce19D3K1G3C8
  | 11 => x7Reduce19D3K1G3C9
  | _ => .floor []

def x7Reduce19D3K1G1C0 : X7Evidence := .floor [(0, (7148000 / 14487)), (1, (7146244 / 14487)), (4, (1 / 9)), (6, (1 / 3)), (10, (1 / 9))]

def x7Reduce19D3K1G1C1 : X7Evidence := .floor [(0, (586000 / 4829)), (1, (1756244 / 14487)), (4, (2 / 9)), (6, (1 / 3)), (11, (1 / 18))]

def x7Reduce19D3K1G1C2 : X7Evidence := .floor [(0, (18233524 / 816733599)), (3, (866200 / 13023087)), (4, (1061289 / 4341029)), (6, (1 / 3)), (12, (578581 / 13023087))]

def x7Reduce19D3K1G1C3 : X7Evidence := .floor [(0, (733899341 / 14014245729)), (3, (4980650 / 31923111)), (4, (9483875 / 31923111)), (6, (5433808 / 31923111)), (12, (578581 / 31923111))]

def x7Reduce19D3K1G1 : ℕ → X7Evidence
  | 0 => x7Reduce19D3K1G1C0
  | 1 => x7Reduce19D3K1G1C0
  | 2 => x7Reduce19D3K1G1C0
  | 3 => x7Reduce19D3K1G1C0
  | 4 => x7Reduce19D3K1G1C1
  | 5 => x7Reduce19D3K1G1C1
  | 6 => x7Reduce19D3K1G1C1
  | 7 => x7Reduce19D3K1G1C2
  | 8 => x7Reduce19D3K1G1C2
  | 9 => x7Reduce19D3K1G1C2
  | 10 => x7Reduce19D3K1G1C3
  | 11 => x7Reduce19D3K1G1C3
  | _ => .floor []

def x7Reduce19D4K1G4C0 : X7Evidence := .floor [(0, (1541058381 / 7632775348)), (3, (108275 / 60853562)), (4, (30210231 / 121707124)), (6, (1 / 4)), (10, (108275 / 121707124))]

def x7Reduce19D4K1G4C1 : X7Evidence := .floor [(0, (2647675143 / 13240326044)), (3, (324825 / 105560686)), (4, (52347243 / 211121372)), (6, (1 / 4)), (11, (108275 / 105560686))]

def x7Reduce19D4K1G4C2 : X7Evidence := .floor [(0, (553308381 / 2803775348)), (3, (108275 / 22353562)), (4, (5534253 / 22353562)), (6, (1 / 4)), (12, (108275 / 89414248))]

def x7Reduce19D4K1G4C3 : X7Evidence := .floor [(0, (32341671 / 167088668)), (3, (108275 / 14653562)), (4, (7240161 / 29307124)), (6, (1 / 4)), (13, (21655 / 14653562))]

def x7Reduce19D4K1G4C4 : X7Evidence := .floor [(0, (672175143 / 3582326044)), (3, (324825 / 28560686)), (4, (14063793 / 57121372)), (6, (1 / 4)), (14, (108275 / 57121372))]

def x7Reduce19D4K1G4C5 : X7Evidence := .floor [(0, (909908667 / 5139427436)), (3, (108275 / 5853562)), (4, (20054367 / 81949868)), (6, (1 / 4)), (15, (108275 / 40974934))]

def x7Reduce19D4K1G4C6 : X7Evidence := .floor [(0, (8490483 / 55610764)), (3, (108275 / 3103562)), (4, (2995287 / 12414248)), (6, (1 / 4)), (16, (108275 / 24828496))]

def x7Reduce19D4K1G4C7 : X7Evidence := .floor [(1, (201566845 / 262596191)), (3, (24093750 / 29310281)), (4, (241274777 / 1406893488)), (16, (1 / 32)), (17, (2814719 / 351723372))]

def x7Reduce19D4K1G4C8 : X7Evidence := .floor [(1, (318961 / 482900)), (3, (3 / 4)), (4, (609189719 / 3234000000)), (16, (58930843 / 2156000000)), (17, (2814719 / 808500000))]

def x7Reduce19D4K1G4C9 : X7Evidence := .floor [(1, (318961 / 482900)), (3, (3 / 4)), (4, (609189719 / 3234000000)), (16, (58930843 / 2156000000)), (17, (2814719 / 808500000))]

def x7Reduce19D4K1G4 : ℕ → X7Evidence
  | 0 => x7Reduce19D4K1G4C0
  | 1 => x7Reduce19D4K1G4C0
  | 2 => x7Reduce19D4K1G4C0
  | 3 => x7Reduce19D4K1G4C1
  | 4 => x7Reduce19D4K1G4C2
  | 5 => x7Reduce19D4K1G4C3
  | 6 => x7Reduce19D4K1G4C4
  | 7 => x7Reduce19D4K1G4C5
  | 8 => x7Reduce19D4K1G4C6
  | 9 => x7Reduce19D4K1G4C7
  | 10 => x7Reduce19D4K1G4C8
  | 11 => x7Reduce19D4K1G4C9
  | _ => .floor []

def x7Reduce19D5K1G5C0 : X7Evidence := .floor [(0, (3003427 / 1207250)), (1, (3055101 / 1207250)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce19D5K1G5C1 : X7Evidence := .floor [(0, (3003427 / 1207250)), (1, (3055101 / 1207250)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce19D5K1G5C2 : X7Evidence := .floor [(0, (3003427 / 1207250)), (1, (3055101 / 1207250)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce19D5K1G5C3 : X7Evidence := .floor [(0, (3003427 / 1207250)), (1, (3055101 / 1207250)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce19D5K1G5C4 : X7Evidence := .floor [(0, (3003427 / 1207250)), (1, (3055101 / 1207250)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce19D5K1G5C5 : X7Evidence := .floor [(0, (3003427 / 1207250)), (1, (3055101 / 1207250)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce19D5K1G5C6 : X7Evidence := .floor [(0, (3003427 / 1207250)), (1, (3055101 / 1207250)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce19D5K1G5C7 : X7Evidence := .floor [(0, (3003427 / 1207250)), (1, (3055101 / 1207250)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce19D5K1G5C8 : X7Evidence := .floor [(0, (3003427 / 1207250)), (1, (3055101 / 1207250)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce19D5K1G5C9 : X7Evidence := .floor [(0, (3003427 / 1207250)), (1, (3055101 / 1207250)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce19D5K1G5 : ℕ → X7Evidence
  | 0 => x7Reduce19D5K1G5C0
  | 1 => x7Reduce19D5K1G5C0
  | 2 => x7Reduce19D5K1G5C0
  | 3 => x7Reduce19D5K1G5C1
  | 4 => x7Reduce19D5K1G5C2
  | 5 => x7Reduce19D5K1G5C3
  | 6 => x7Reduce19D5K1G5C4
  | 7 => x7Reduce19D5K1G5C5
  | 8 => x7Reduce19D5K1G5C6
  | 9 => x7Reduce19D5K1G5C7
  | 10 => x7Reduce19D5K1G5C8
  | 11 => x7Reduce19D5K1G5C9
  | _ => .floor []

def x7Reduce19D5K1G1C0 : X7Evidence := .floor [(0, (3003427 / 1207250)), (1, (3055101 / 1207250)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce19D5K1G1C1 : X7Evidence := .floor [(0, (3003427 / 1207250)), (1, (3055101 / 1207250)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce19D5K1G1C2 : X7Evidence := .floor [(0, (3003427 / 1207250)), (1, (3055101 / 1207250)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce19D5K1G1 : ℕ → X7Evidence
  | 0 => x7Reduce19D5K1G1C0
  | 1 => x7Reduce19D5K1G1C0
  | 2 => x7Reduce19D5K1G1C0
  | 3 => x7Reduce19D5K1G1C0
  | 4 => x7Reduce19D5K1G1C0
  | 5 => x7Reduce19D5K1G1C0
  | 6 => x7Reduce19D5K1G1C1
  | 7 => x7Reduce19D5K1G1C1
  | 8 => x7Reduce19D5K1G1C1
  | 9 => x7Reduce19D5K1G1C1
  | 10 => x7Reduce19D5K1G1C1
  | 11 => x7Reduce19D5K1G1C2
  | _ => .floor []

def x7Reduce19Cases : X7Type → ℕ → X7Evidence
  | ⟨1, 2, 0⟩ => x7Reduce19D1K2G1
  | ⟨1, 5, 0⟩ => x7Reduce19D1K5G1
  | ⟨2, 1, 0⟩ => x7Reduce19D2K1G2
  | ⟨2, 1, 1⟩ => x7Reduce19D2K1G1
  | ⟨2, 2, 0⟩ => x7Reduce19D2K2G2
  | ⟨2, 2, 1⟩ => x7Reduce19D2K2G1
  | ⟨3, 1, 0⟩ => x7Reduce19D3K1G3
  | ⟨3, 1, 1⟩ => x7Reduce19D3K1G1
  | ⟨3, 1, 2⟩ => x7Reduce19D3K1G1
  | ⟨4, 1, 0⟩ => x7Reduce19D4K1G4
  | ⟨5, 1, 0⟩ => x7Reduce19D5K1G5
  | ⟨5, 1, 1⟩ => x7Reduce19D5K1G1
  | ⟨5, 1, 2⟩ => x7Reduce19D5K1G1
  | ⟨5, 1, 3⟩ => x7Reduce19D5K1G1
  | ⟨5, 1, 4⟩ => x7Reduce19D5K1G1
  | _ => fun _ => .floor []

theorem x7Reduce19Cases_ok : ∀ ty ∈ x7NonSurvivors, ∀ q ≤ 11,
    (x7Reduce19Cases ty q).ok x7Reduce19Cell ty q = true := by
  intro ty hty q hq
  simp only [x7NonSurvivors, List.mem_cons, List.not_mem_nil, or_false] at hty
  rcases hty with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> interval_cases q <;> decide +kernel

def x7Reduce19Strip : X7Strip x7NonSurvivors := ⟨x7Reduce19Cell, x7Reduce19Cases, x7Reduce19Cases_ok⟩

end Erdos361.Certificates.Row24Signed
