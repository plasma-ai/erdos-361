module

public import Erdos361.Certificates.Row24Signed.X7Checker
import Mathlib.Tactic.IntervalCases

/-! # Donor cuts for the lower packing reduction -/

@[expose] public section

namespace Erdos361.Certificates.Row24Signed

def x7Reduce15Cell : Cell := ⟨(2641 / 6000), (339 / 770), (18 / 77), (-24 / 77), (-209886 / 671875), (5082 / 5375), 0⟩

def x7Reduce15D1K2G1C0 : X7Evidence := .floor [(1, (165 / 431)), (2, 1), (4, (1276 / 3017)), (6, (1586 / 3017)), (10, (155 / 6034))]

def x7Reduce15D1K2G1C1 : X7Evidence := .floor [(0, (2234800 / 3311)), (1, (87131 / 129)), (2, (5 / 6)), (6, (2 / 3)), (11, (1 / 6))]

def x7Reduce15D1K2G1C2 : X7Evidence := .floor [(0, (1662400 / 3311)), (1, (64823 / 129)), (2, (2 / 3)), (6, (2 / 3)), (12, (1 / 6))]

def x7Reduce15D1K2G1C3 : X7Evidence := .floor [(0, (1090000 / 3311)), (1, (42515 / 129)), (2, (1 / 2)), (6, (2 / 3)), (13, (1 / 6))]

def x7Reduce15D1K2G1C4 : X7Evidence := .floor [(0, (517600 / 3311)), (1, (20207 / 129)), (2, (1 / 3)), (6, (2 / 3)), (14, (1 / 6))]

def x7Reduce15D1K2G1C5 : X7Evidence := .floor [(1, (551955 / 195349)), (3, (3640625 / 1049433)), (5, (351402 / 349811)), (14, (438457 / 2098866)), (15, (482780 / 1049433))]

def x7Reduce15D1K2G1C6 : X7Evidence := .floor [(0, (2237440 / 52988771)), (3, (293125 / 672162)), (4, (69071 / 224054)), (14, (7567 / 672162)), (15, (35389 / 672162))]

def x7Reduce15D1K2G1C7 : X7Evidence := .floor [(0, (2237440 / 52988771)), (3, (293125 / 672162)), (4, (69071 / 224054)), (14, (7567 / 672162)), (15, (35389 / 672162))]

def x7Reduce15D1K2G1 : ℕ → X7Evidence
  | 0 => x7Reduce15D1K2G1C0
  | 1 => x7Reduce15D1K2G1C0
  | 2 => x7Reduce15D1K2G1C0
  | 3 => x7Reduce15D1K2G1C0
  | 4 => x7Reduce15D1K2G1C0
  | 5 => x7Reduce15D1K2G1C1
  | 6 => x7Reduce15D1K2G1C2
  | 7 => x7Reduce15D1K2G1C3
  | 8 => x7Reduce15D1K2G1C4
  | 9 => x7Reduce15D1K2G1C5
  | 10 => x7Reduce15D1K2G1C6
  | 11 => x7Reduce15D1K2G1C7
  | _ => .floor []

def x7Reduce15D1K5G1C0 : X7Evidence := .floor [(0, (1215312 / 295625)), (1, (108724 / 26875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce15D1K5G1C1 : X7Evidence := .floor [(0, (1215312 / 295625)), (1, (108724 / 26875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce15D1K5G1 : ℕ → X7Evidence
  | 0 => x7Reduce15D1K5G1C0
  | 1 => x7Reduce15D1K5G1C0
  | 2 => x7Reduce15D1K5G1C0
  | 3 => x7Reduce15D1K5G1C0
  | 4 => x7Reduce15D1K5G1C0
  | 5 => x7Reduce15D1K5G1C0
  | 6 => x7Reduce15D1K5G1C0
  | 7 => x7Reduce15D1K5G1C0
  | 8 => x7Reduce15D1K5G1C0
  | 9 => x7Reduce15D1K5G1C0
  | 10 => x7Reduce15D1K5G1C0
  | 11 => x7Reduce15D1K5G1C1
  | _ => .floor []

def x7Reduce15D2K1G2C0 : X7Evidence := .floor [(0, (6664800 / 3311)), (1, (173129 / 86)), (2, (1 / 2)), (6, (1 / 2)), (10, (1 / 4))]

def x7Reduce15D2K1G2C1 : X7Evidence := .floor [(0, (5806200 / 3311)), (1, (150821 / 86)), (2, (1 / 4)), (6, (1 / 2)), (11, (1 / 4))]

def x7Reduce15D2K1G2C2 : X7Evidence := .floor [(0, (706800 / 473)), (1, (128513 / 86)), (6, (1 / 2)), (12, (1 / 4))]

def x7Reduce15D2K1G2C3 : X7Evidence := .floor [(0, (452700 / 473)), (1, (82313 / 86)), (4, (1 / 10)), (6, (1 / 2)), (13, (1 / 5))]

def x7Reduce15D2K1G2C4 : X7Evidence := .floor [(0, (283300 / 473)), (1, (51513 / 86)), (4, (1 / 6)), (6, (1 / 2)), (14, (1 / 6))]

def x7Reduce15D2K1G2C5 : X7Evidence := .floor [(0, (162300 / 473)), (1, (29513 / 86)), (4, (3 / 14)), (6, (1 / 2)), (15, (1 / 7))]

def x7Reduce15D2K1G2C6 : X7Evidence := .floor [(0, (71550 / 473)), (1, (13013 / 86)), (4, (1 / 4)), (6, (1 / 2)), (16, (1 / 8))]

def x7Reduce15D2K1G2C7 : X7Evidence := .floor [(1, (2699915 / 3852112)), (3, (16859375 / 13795936)), (4, (1479915 / 6897968)), (16, (1 / 16)), (17, (1106823 / 13795936))]

def x7Reduce15D2K1G2C8 : X7Evidence := .floor [(1, (1076 / 59125)), (3, (1 / 2)), (4, (10202487 / 26468750)), (16, (409121 / 26468750)), (17, (1106823 / 26468750))]

def x7Reduce15D2K1G2C9 : X7Evidence := .floor [(1, (1076 / 59125)), (3, (1 / 2)), (4, (10202487 / 26468750)), (16, (409121 / 26468750)), (17, (1106823 / 26468750))]

def x7Reduce15D2K1G2 : ℕ → X7Evidence
  | 0 => x7Reduce15D2K1G2C0
  | 1 => x7Reduce15D2K1G2C0
  | 2 => x7Reduce15D2K1G2C0
  | 3 => x7Reduce15D2K1G2C1
  | 4 => x7Reduce15D2K1G2C2
  | 5 => x7Reduce15D2K1G2C3
  | 6 => x7Reduce15D2K1G2C4
  | 7 => x7Reduce15D2K1G2C5
  | 8 => x7Reduce15D2K1G2C6
  | 9 => x7Reduce15D2K1G2C7
  | 10 => x7Reduce15D2K1G2C8
  | 11 => x7Reduce15D2K1G2C9
  | _ => .floor []

def x7Reduce15D2K1G1C0 : X7Evidence := .floor [(0, (6664800 / 3311)), (1, (173129 / 86)), (2, (1 / 2)), (6, (1 / 2)), (10, (1 / 4))]

def x7Reduce15D2K1G1C1 : X7Evidence := .floor [(0, (706800 / 473)), (1, (128513 / 86)), (6, (1 / 2)), (11, (1 / 4))]

def x7Reduce15D2K1G1C2 : X7Evidence := .floor [(0, (283300 / 473)), (1, (51513 / 86)), (4, (1 / 6)), (6, (1 / 2)), (12, (1 / 6))]

def x7Reduce15D2K1G1C3 : X7Evidence := .floor [(0, (71550 / 473)), (1, (13013 / 86)), (4, (1 / 4)), (6, (1 / 2)), (13, (1 / 8))]

def x7Reduce15D2K1G1C4 : X7Evidence := .shell [(0, (489936 / 5375)), (1, (986909 / 10750)), (3, (7 / 4))] [[(1, (38701 / 118250)), (3, (1 / 4))], [(0, (3334632 / 1909501)), (3, (18375 / 8074)), (4, (14582 / 4037)), (5, (2471 / 4037)), (7, (35428 / 4037))], [(1, (77401 / 23650)), (3, (5 / 4)), (5, 1), (6, 1)], [(1, (385 / 751)), (2, (203 / 1502)), (4, (7987 / 1502)), (5, (6485 / 1502)), (7, (1025 / 751))]]

def x7Reduce15D2K1G1C5 : X7Evidence := .floor [(1, (1076 / 59125)), (3, (1 / 2)), (4, (10202487 / 26468750)), (13, (385013 / 10587500)), (14, (1106823 / 52937500))]

def x7Reduce15D2K1G1 : ℕ → X7Evidence
  | 0 => x7Reduce15D2K1G1C0
  | 1 => x7Reduce15D2K1G1C0
  | 2 => x7Reduce15D2K1G1C0
  | 3 => x7Reduce15D2K1G1C1
  | 4 => x7Reduce15D2K1G1C1
  | 5 => x7Reduce15D2K1G1C2
  | 6 => x7Reduce15D2K1G1C2
  | 7 => x7Reduce15D2K1G1C3
  | 8 => x7Reduce15D2K1G1C3
  | 9 => x7Reduce15D2K1G1C4
  | 10 => x7Reduce15D2K1G1C4
  | 11 => x7Reduce15D2K1G1C5
  | _ => .floor []

def x7Reduce15D2K2G2C0 : X7Evidence := .floor [(0, (7500 / 36949)), (4, (824 / 3359)), (6, (845 / 3359)), (10, (21 / 13436))]

def x7Reduce15D2K2G2C1 : X7Evidence := .floor [(0, (32488188 / 161783501)), (3, (2625 / 1368148)), (4, (167081 / 684074)), (6, (172331 / 684074)), (11, (2625 / 1368148))]

def x7Reduce15D2K2G2C2 : X7Evidence := .floor [(0, (24663876 / 124966127)), (3, (2625 / 528398)), (4, (64081 / 264199)), (6, (66706 / 264199)), (12, (2625 / 1056796))]

def x7Reduce15D2K2G2C3 : X7Evidence := .floor [(0, (2405652 / 12592679)), (3, (1125 / 106492)), (4, (12749 / 53246)), (6, (13499 / 53246)), (13, (375 / 106492))]

def x7Reduce15D2K2G2C4 : X7Evidence := .floor [(0, (9015252 / 51331379)), (3, (2625 / 108523)), (4, (25162 / 108523)), (6, (27787 / 108523)), (14, (2625 / 434092))]

def x7Reduce15D2K2G2C5 : X7Evidence := .floor [(1, (98305 / 282854)), (3, (78125 / 92092)), (4, (21365 / 253253)), (14, (9662 / 253253)), (15, (2469 / 144716))]

def x7Reduce15D2K2G2C6 : X7Evidence := .floor [(1, (2934515 / 13245892)), (3, (33921875 / 47438776)), (4, (6888073 / 47438776)), (14, (698981 / 23719388)), (15, (37035 / 6776968))]

def x7Reduce15D2K2G2C7 : X7Evidence := .floor [(1, (2934515 / 13245892)), (3, (33921875 / 47438776)), (4, (6888073 / 47438776)), (14, (698981 / 23719388)), (15, (37035 / 6776968))]

def x7Reduce15D2K2G2 : ℕ → X7Evidence
  | 0 => x7Reduce15D2K2G2C0
  | 1 => x7Reduce15D2K2G2C0
  | 2 => x7Reduce15D2K2G2C0
  | 3 => x7Reduce15D2K2G2C0
  | 4 => x7Reduce15D2K2G2C0
  | 5 => x7Reduce15D2K2G2C1
  | 6 => x7Reduce15D2K2G2C2
  | 7 => x7Reduce15D2K2G2C3
  | 8 => x7Reduce15D2K2G2C4
  | 9 => x7Reduce15D2K2G2C5
  | 10 => x7Reduce15D2K2G2C6
  | 11 => x7Reduce15D2K2G2C7
  | _ => .floor []

def x7Reduce15D2K2G1C0 : X7Evidence := .floor [(0, (7500 / 36949)), (4, (824 / 3359)), (6, (845 / 3359)), (10, (21 / 13436))]

def x7Reduce15D2K2G1C1 : X7Evidence := .floor [(0, (24663876 / 124966127)), (3, (2625 / 528398)), (4, (64081 / 264199)), (6, (66706 / 264199)), (11, (2625 / 1056796))]

def x7Reduce15D2K2G1C2 : X7Evidence := .floor [(0, (9015252 / 51331379)), (3, (2625 / 108523)), (4, (25162 / 108523)), (6, (27787 / 108523)), (12, (2625 / 434092))]

def x7Reduce15D2K2G1C3 : X7Evidence := .shell [(0, (489936 / 5375)), (1, (986909 / 10750)), (3, (7 / 4))] [[(1, (38701 / 118250)), (3, (1 / 4))], [(0, (3334632 / 1909501)), (3, (18375 / 8074)), (4, (18619 / 4037)), (5, (14582 / 4037)), (7, (35428 / 4037))], [(1, (2695 / 2598)), (2, (1421 / 5196)), (5, (1979 / 2598)), (6, (8413 / 2598)), (7, (3217 / 433))], [(1, (385 / 751)), (2, (203 / 1502)), (4, (3481 / 1502)), (5, (7987 / 1502)), (7, (1025 / 751))]]

def x7Reduce15D2K2G1C4 : X7Evidence := .floor [(1, (2934515 / 13245892)), (3, (33921875 / 47438776)), (4, (6888073 / 47438776)), (12, (3055169 / 94877552)), (13, (37035 / 13553936))]

def x7Reduce15D2K2G1 : ℕ → X7Evidence
  | 0 => x7Reduce15D2K2G1C0
  | 1 => x7Reduce15D2K2G1C0
  | 2 => x7Reduce15D2K2G1C0
  | 3 => x7Reduce15D2K2G1C0
  | 4 => x7Reduce15D2K2G1C0
  | 5 => x7Reduce15D2K2G1C1
  | 6 => x7Reduce15D2K2G1C1
  | 7 => x7Reduce15D2K2G1C2
  | 8 => x7Reduce15D2K2G1C2
  | 9 => x7Reduce15D2K2G1C3
  | 10 => x7Reduce15D2K2G1C3
  | 11 => x7Reduce15D2K2G1C4
  | _ => .floor []

def x7Reduce15D3K1G3C0 : X7Evidence := .floor [(0, (656200 / 473)), (1, (178948 / 129)), (6, (1 / 3)), (10, (1 / 6))]

def x7Reduce15D3K1G3C1 : X7Evidence := .floor [(0, (1121600 / 1419)), (1, (101948 / 129)), (4, (1 / 9)), (6, (1 / 3)), (11, (1 / 9))]

def x7Reduce15D3K1G3C2 : X7Evidence := .floor [(0, (232700 / 473)), (1, (63448 / 129)), (4, (1 / 6)), (6, (1 / 3)), (12, (1 / 12))]

def x7Reduce15D3K1G3C3 : X7Evidence := .floor [(0, (148000 / 473)), (1, (40348 / 129)), (4, (1 / 5)), (6, (1 / 3)), (13, (1 / 15))]

def x7Reduce15D3K1G3C4 : X7Evidence := .floor [(0, (274600 / 1419)), (1, (8316 / 43)), (4, (2 / 9)), (6, (1 / 3)), (14, (1 / 18))]

def x7Reduce15D3K1G3C5 : X7Evidence := .floor [(0, (51200 / 473)), (1, (13948 / 129)), (4, (5 / 21)), (6, (1 / 3)), (15, (1 / 21))]

def x7Reduce15D3K1G3C6 : X7Evidence := .floor [(0, (20950 / 473)), (1, (5698 / 129)), (4, (1 / 4)), (6, (1 / 3)), (16, (1 / 24))]

def x7Reduce15D3K1G3C7 : X7Evidence := .floor [(1, (767645 / 1926056)), (3, (18671875 / 20693904)), (4, (2044967 / 10346952)), (16, (1 / 24)), (17, (541771 / 20693904))]

def x7Reduce15D3K1G3C8 : X7Evidence := .floor [(1, (10393 / 59125)), (3, (2 / 3)), (4, (10061224 / 39703125)), (16, (2089609 / 79406250)), (17, (541771 / 39703125))]

def x7Reduce15D3K1G3C9 : X7Evidence := .floor [(1, (10393 / 59125)), (3, (2 / 3)), (4, (10061224 / 39703125)), (16, (2089609 / 79406250)), (17, (541771 / 39703125))]

def x7Reduce15D3K1G3 : ℕ → X7Evidence
  | 0 => x7Reduce15D3K1G3C0
  | 1 => x7Reduce15D3K1G3C0
  | 2 => x7Reduce15D3K1G3C0
  | 3 => x7Reduce15D3K1G3C1
  | 4 => x7Reduce15D3K1G3C2
  | 5 => x7Reduce15D3K1G3C3
  | 6 => x7Reduce15D3K1G3C4
  | 7 => x7Reduce15D3K1G3C5
  | 8 => x7Reduce15D3K1G3C6
  | 9 => x7Reduce15D3K1G3C7
  | 10 => x7Reduce15D3K1G3C8
  | 11 => x7Reduce15D3K1G3C9
  | _ => .floor []

def x7Reduce15D3K1G1C0 : X7Evidence := .floor [(0, (1121600 / 1419)), (1, (101948 / 129)), (4, (1 / 9)), (6, (1 / 3)), (10, (1 / 9))]

def x7Reduce15D3K1G1C1 : X7Evidence := .floor [(0, (274600 / 1419)), (1, (8316 / 43)), (4, (2 / 9)), (6, (1 / 3)), (11, (1 / 18))]

def x7Reduce15D3K1G1C2 : X7Evidence := .floor [(0, (635168 / 11696817)), (3, (1750 / 24729)), (4, (18067 / 74187)), (6, (1 / 3)), (12, (3331 / 74187))]

def x7Reduce15D3K1G1C3 : X7Evidence := .floor [(0, (7304432 / 56523027)), (3, (20125 / 119499)), (4, (106175 / 358497)), (6, (19847 / 119499)), (12, (6662 / 358497))]

def x7Reduce15D3K1G1 : ℕ → X7Evidence
  | 0 => x7Reduce15D3K1G1C0
  | 1 => x7Reduce15D3K1G1C0
  | 2 => x7Reduce15D3K1G1C0
  | 3 => x7Reduce15D3K1G1C0
  | 4 => x7Reduce15D3K1G1C1
  | 5 => x7Reduce15D3K1G1C1
  | 6 => x7Reduce15D3K1G1C1
  | 7 => x7Reduce15D3K1G1C2
  | 8 => x7Reduce15D3K1G1C2
  | 9 => x7Reduce15D3K1G1C2
  | 10 => x7Reduce15D3K1G1C3
  | 11 => x7Reduce15D3K1G1C3
  | _ => .floor []

def x7Reduce15D4K1G4C0 : X7Evidence := .floor [(0, (1580941 / 7808757)), (3, (875 / 396216)), (4, (98179 / 396216)), (6, (1 / 4)), (10, (875 / 792432))]

def x7Reduce15D4K1G4C1 : X7Evidence := .floor [(0, (8181594 / 40716313)), (3, (2625 / 688648)), (4, (42603 / 172162)), (6, (1 / 4)), (11, (875 / 688648))]

def x7Reduce15D4K1G4C2 : X7Evidence := .floor [(0, (70179 / 352858)), (3, (125 / 20888)), (4, (10319 / 41776)), (6, (1 / 4)), (12, (125 / 83552))]

def x7Reduce15D4K1G4C3 : X7Evidence := .floor [(0, (371566 / 1896257)), (3, (875 / 96216)), (4, (2963 / 12027)), (6, (1 / 4)), (13, (175 / 96216))]

def x7Reduce15D4K1G4C4 : X7Evidence := .floor [(0, (2134719 / 11153813)), (3, (2625 / 188648)), (4, (46287 / 188648)), (6, (1 / 4)), (14, (875 / 377296))]

def x7Reduce15D4K1G4C5 : X7Evidence := .floor [(0, (2965386 / 16171397)), (3, (6125 / 273512)), (4, (16657 / 68378)), (6, (1 / 4)), (15, (875 / 273512))]

def x7Reduce15D4K1G4C6 : X7Evidence := .floor [(0, (276889 / 1672528)), (3, (875 / 21216)), (4, (20341 / 84864)), (6, (1 / 4)), (16, (875 / 169728))]

def x7Reduce15D4K1G4C7 : X7Evidence := .floor [(1, (1368493 / 6032212)), (3, (271875 / 385781)), (4, (73789 / 385781)), (6, (23281 / 1543124)), (16, (90625 / 3086248))]

def x7Reduce15D4K1G4C8 : X7Evidence := .floor [(1, (1368493 / 6032212)), (3, (271875 / 385781)), (4, (73789 / 385781)), (6, (23281 / 1543124)), (16, (90625 / 3086248))]

def x7Reduce15D4K1G4C9 : X7Evidence := .floor [(1, (1368493 / 6032212)), (3, (271875 / 385781)), (4, (73789 / 385781)), (6, (23281 / 1543124)), (16, (90625 / 3086248))]

def x7Reduce15D4K1G4 : ℕ → X7Evidence
  | 0 => x7Reduce15D4K1G4C0
  | 1 => x7Reduce15D4K1G4C0
  | 2 => x7Reduce15D4K1G4C0
  | 3 => x7Reduce15D4K1G4C1
  | 4 => x7Reduce15D4K1G4C2
  | 5 => x7Reduce15D4K1G4C3
  | 6 => x7Reduce15D4K1G4C4
  | 7 => x7Reduce15D4K1G4C5
  | 8 => x7Reduce15D4K1G4C6
  | 9 => x7Reduce15D4K1G4C7
  | 10 => x7Reduce15D4K1G4C8
  | 11 => x7Reduce15D4K1G4C9
  | _ => .floor []

def x7Reduce15D5K1G5C0 : X7Evidence := .floor [(0, (1215312 / 295625)), (1, (108724 / 26875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce15D5K1G5C1 : X7Evidence := .floor [(0, (1215312 / 295625)), (1, (108724 / 26875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce15D5K1G5C2 : X7Evidence := .floor [(0, (1215312 / 295625)), (1, (108724 / 26875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce15D5K1G5C3 : X7Evidence := .floor [(0, (1215312 / 295625)), (1, (108724 / 26875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce15D5K1G5C4 : X7Evidence := .floor [(0, (1215312 / 295625)), (1, (108724 / 26875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce15D5K1G5C5 : X7Evidence := .floor [(0, (1215312 / 295625)), (1, (108724 / 26875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce15D5K1G5C6 : X7Evidence := .floor [(0, (1215312 / 295625)), (1, (108724 / 26875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce15D5K1G5C7 : X7Evidence := .floor [(0, (1215312 / 295625)), (1, (108724 / 26875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce15D5K1G5C8 : X7Evidence := .floor [(0, (1215312 / 295625)), (1, (108724 / 26875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce15D5K1G5C9 : X7Evidence := .floor [(0, (1215312 / 295625)), (1, (108724 / 26875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce15D5K1G5 : ℕ → X7Evidence
  | 0 => x7Reduce15D5K1G5C0
  | 1 => x7Reduce15D5K1G5C0
  | 2 => x7Reduce15D5K1G5C0
  | 3 => x7Reduce15D5K1G5C1
  | 4 => x7Reduce15D5K1G5C2
  | 5 => x7Reduce15D5K1G5C3
  | 6 => x7Reduce15D5K1G5C4
  | 7 => x7Reduce15D5K1G5C5
  | 8 => x7Reduce15D5K1G5C6
  | 9 => x7Reduce15D5K1G5C7
  | 10 => x7Reduce15D5K1G5C8
  | 11 => x7Reduce15D5K1G5C9
  | _ => .floor []

def x7Reduce15D5K1G1C0 : X7Evidence := .floor [(0, (1215312 / 295625)), (1, (108724 / 26875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce15D5K1G1C1 : X7Evidence := .floor [(0, (1215312 / 295625)), (1, (108724 / 26875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce15D5K1G1C2 : X7Evidence := .floor [(0, (1215312 / 295625)), (1, (108724 / 26875)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce15D5K1G1 : ℕ → X7Evidence
  | 0 => x7Reduce15D5K1G1C0
  | 1 => x7Reduce15D5K1G1C0
  | 2 => x7Reduce15D5K1G1C0
  | 3 => x7Reduce15D5K1G1C0
  | 4 => x7Reduce15D5K1G1C0
  | 5 => x7Reduce15D5K1G1C0
  | 6 => x7Reduce15D5K1G1C1
  | 7 => x7Reduce15D5K1G1C1
  | 8 => x7Reduce15D5K1G1C1
  | 9 => x7Reduce15D5K1G1C1
  | 10 => x7Reduce15D5K1G1C1
  | 11 => x7Reduce15D5K1G1C2
  | _ => .floor []

def x7Reduce15Cases : X7Type → ℕ → X7Evidence
  | ⟨1, 2, 0⟩ => x7Reduce15D1K2G1
  | ⟨1, 5, 0⟩ => x7Reduce15D1K5G1
  | ⟨2, 1, 0⟩ => x7Reduce15D2K1G2
  | ⟨2, 1, 1⟩ => x7Reduce15D2K1G1
  | ⟨2, 2, 0⟩ => x7Reduce15D2K2G2
  | ⟨2, 2, 1⟩ => x7Reduce15D2K2G1
  | ⟨3, 1, 0⟩ => x7Reduce15D3K1G3
  | ⟨3, 1, 1⟩ => x7Reduce15D3K1G1
  | ⟨3, 1, 2⟩ => x7Reduce15D3K1G1
  | ⟨4, 1, 0⟩ => x7Reduce15D4K1G4
  | ⟨5, 1, 0⟩ => x7Reduce15D5K1G5
  | ⟨5, 1, 1⟩ => x7Reduce15D5K1G1
  | ⟨5, 1, 2⟩ => x7Reduce15D5K1G1
  | ⟨5, 1, 3⟩ => x7Reduce15D5K1G1
  | ⟨5, 1, 4⟩ => x7Reduce15D5K1G1
  | _ => fun _ => .floor []

theorem x7Reduce15Cases_ok : ∀ ty ∈ x7NonSurvivors, ∀ q ≤ 11,
    (x7Reduce15Cases ty q).ok x7Reduce15Cell ty q = true := by
  intro ty hty q hq
  simp only [x7NonSurvivors, List.mem_cons, List.not_mem_nil, or_false] at hty
  rcases hty with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> interval_cases q <;> decide +kernel

def x7Reduce15Strip : X7Strip x7NonSurvivors := ⟨x7Reduce15Cell, x7Reduce15Cases, x7Reduce15Cases_ok⟩

end Erdos361.Certificates.Row24Signed
