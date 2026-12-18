module

public import Erdos361.Certificates.Row24Signed.X7Checker
import Mathlib.Tactic.IntervalCases

/-! # Donor cuts for the lower packing reduction -/

@[expose] public section

namespace Erdos361.Certificates.Row24Signed

def x7Reduce1Cell : Cell := ⟨(13187 / 30240), (6599 / 15120), (18 / 77), (-24 / 77), (-1725291 / 5500000), (13041 / 13750), 0⟩

def x7Reduce1D1K2G1C0 : X7Evidence := .floor [(1, (3240 / 8521)), (2, 1), (4, (25691 / 59647)), (6, (31201 / 59647)), (10, (2755 / 119294))]

def x7Reduce1D1K2G1C1 : X7Evidence := .floor [(0, (41038 / 231)), (1, (41147 / 231)), (2, (5 / 6)), (6, (2 / 3)), (11, (1 / 6))]

def x7Reduce1D1K2G1C2 : X7Evidence := .floor [(0, (30694 / 231)), (1, (30791 / 231)), (2, (2 / 3)), (6, (2 / 3)), (12, (1 / 6))]

def x7Reduce1D1K2G1C3 : X7Evidence := .floor [(0, (1850 / 21)), (1, (20435 / 231)), (2, (1 / 2)), (6, (2 / 3)), (13, (1 / 6))]

def x7Reduce1D1K2G1C4 : X7Evidence := .floor [(0, (10006 / 231)), (1, (10079 / 231)), (2, (1 / 3)), (6, (2 / 3)), (14, (1 / 6))]

def x7Reduce1D1K2G1C5 : X7Evidence := .floor [(1, (412105 / 524084)), (3, (5890625 / 4502358)), (5, (213278 / 2251179)), (14, (214258 / 2251179)), (15, (178385 / 1500786))]

def x7Reduce1D1K2G1C6 : X7Evidence := .floor [(0, (403610 / 9901067)), (3, (74218750 / 170118333)), (4, (17512639 / 56706111)), (14, (3328331 / 340236666)), (15, (1310893 / 24302619))]

def x7Reduce1D1K2G1C7 : X7Evidence := .floor [(0, (403610 / 9901067)), (3, (74218750 / 170118333)), (4, (17512639 / 56706111)), (14, (3328331 / 340236666)), (15, (1310893 / 24302619))]

def x7Reduce1D1K2G1 : ℕ → X7Evidence
  | 0 => x7Reduce1D1K2G1C0
  | 1 => x7Reduce1D1K2G1C0
  | 2 => x7Reduce1D1K2G1C0
  | 3 => x7Reduce1D1K2G1C0
  | 4 => x7Reduce1D1K2G1C0
  | 5 => x7Reduce1D1K2G1C1
  | 6 => x7Reduce1D1K2G1C2
  | 7 => x7Reduce1D1K2G1C3
  | 8 => x7Reduce1D1K2G1C4
  | 9 => x7Reduce1D1K2G1C5
  | 10 => x7Reduce1D1K2G1C6
  | 11 => x7Reduce1D1K2G1C7
  | _ => .floor []

def x7Reduce1D1K5G1C0 : X7Evidence := .floor [(0, (5824 / 15625)), (1, (105833 / 343750)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce1D1K5G1C1 : X7Evidence := .floor [(0, (5824 / 15625)), (1, (105833 / 343750)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce1D1K5G1 : ℕ → X7Evidence
  | 0 => x7Reduce1D1K5G1C0
  | 1 => x7Reduce1D1K5G1C0
  | 2 => x7Reduce1D1K5G1C0
  | 3 => x7Reduce1D1K5G1C0
  | 4 => x7Reduce1D1K5G1C0
  | 5 => x7Reduce1D1K5G1C0
  | 6 => x7Reduce1D1K5G1C0
  | 7 => x7Reduce1D1K5G1C0
  | 8 => x7Reduce1D1K5G1C0
  | 9 => x7Reduce1D1K5G1C0
  | 10 => x7Reduce1D1K5G1C0
  | 11 => x7Reduce1D1K5G1C1
  | _ => .floor []

def x7Reduce1D2K1G2C0 : X7Evidence := .floor [(0, (39821 / 77)), (1, (7243 / 14)), (2, (1 / 2)), (6, (1 / 2)), (10, (1 / 4))]

def x7Reduce1D2K1G2C1 : X7Evidence := .floor [(0, (34649 / 77)), (1, (69317 / 154)), (2, (1 / 4)), (6, (1 / 2)), (11, (1 / 4))]

def x7Reduce1D2K1G2C2 : X7Evidence := .floor [(0, (4211 / 11)), (1, (8423 / 22)), (6, (1 / 2)), (12, (1 / 4))]

def x7Reduce1D2K1G2C3 : X7Evidence := .floor [(0, (2699 / 11)), (1, (5399 / 22)), (4, (1 / 10)), (6, (1 / 2)), (13, (1 / 5))]

def x7Reduce1D2K1G2C4 : X7Evidence := .floor [(0, (1691 / 11)), (1, (3383 / 22)), (4, (1 / 6)), (6, (1 / 2)), (14, (1 / 6))]

def x7Reduce1D2K1G2C5 : X7Evidence := .floor [(0, (971 / 11)), (1, (1943 / 22)), (4, (3 / 14)), (6, (1 / 2)), (15, (1 / 7))]

def x7Reduce1D2K1G2C6 : X7Evidence := .floor [(0, (431 / 11)), (1, (863 / 22)), (4, (1 / 4)), (6, (1 / 2)), (16, (1 / 8))]

def x7Reduce1D2K1G2C7 : X7Evidence := .floor [(1, (63095 / 134431)), (3, (250000 / 256641)), (4, (4982435 / 18478152)), (16, (1 / 16)), (17, (243359 / 4619538))]

def x7Reduce1D2K1G2C8 : X7Evidence := .floor [(1, (541 / 27500)), (3, (1 / 2)), (4, (4551367 / 11812500)), (16, (42383 / 2625000)), (17, (243359 / 5906250))]

def x7Reduce1D2K1G2C9 : X7Evidence := .floor [(1, (541 / 27500)), (3, (1 / 2)), (4, (4551367 / 11812500)), (16, (42383 / 2625000)), (17, (243359 / 5906250))]

def x7Reduce1D2K1G2 : ℕ → X7Evidence
  | 0 => x7Reduce1D2K1G2C0
  | 1 => x7Reduce1D2K1G2C0
  | 2 => x7Reduce1D2K1G2C0
  | 3 => x7Reduce1D2K1G2C1
  | 4 => x7Reduce1D2K1G2C2
  | 5 => x7Reduce1D2K1G2C3
  | 6 => x7Reduce1D2K1G2C4
  | 7 => x7Reduce1D2K1G2C5
  | 8 => x7Reduce1D2K1G2C6
  | 9 => x7Reduce1D2K1G2C7
  | 10 => x7Reduce1D2K1G2C8
  | 11 => x7Reduce1D2K1G2C9
  | _ => .floor []

def x7Reduce1D2K1G1C0 : X7Evidence := .floor [(0, (39821 / 77)), (1, (7243 / 14)), (2, (1 / 2)), (6, (1 / 2)), (10, (1 / 4))]

def x7Reduce1D2K1G1C1 : X7Evidence := .floor [(0, (4211 / 11)), (1, (8423 / 22)), (6, (1 / 2)), (11, (1 / 4))]

def x7Reduce1D2K1G1C2 : X7Evidence := .floor [(0, (1691 / 11)), (1, (3383 / 22)), (4, (1 / 6)), (6, (1 / 2)), (12, (1 / 6))]

def x7Reduce1D2K1G1C3 : X7Evidence := .floor [(0, (431 / 11)), (1, (863 / 22)), (4, (1 / 4)), (6, (1 / 2)), (13, (1 / 8))]

def x7Reduce1D2K1G1C4 : X7Evidence := .shell [(0, (94567 / 3125)), (1, (8503331 / 275000)), (3, (7 / 4))] [[(1, (18041 / 55000)), (3, (1 / 4))], [(0, (1771497 / 1399583)), (3, (4528125 / 1399583)), (4, (17535827 / 5598332)), (5, (740831 / 5598332)), (7, (27250829 / 2799166))], [(1, (36041 / 11000)), (3, (5 / 4)), (5, 1), (6, 1)], [(1, (7560 / 11341)), (2, (693 / 2062)), (4, (5586 / 1031)), (5, (4555 / 1031)), (7, (1200 / 1031))]]

def x7Reduce1D2K1G1C5 : X7Evidence := .floor [(1, (541 / 27500)), (3, (1 / 2)), (4, (4551367 / 11812500)), (13, (173633 / 4725000)), (14, (243359 / 11812500))]

def x7Reduce1D2K1G1 : ℕ → X7Evidence
  | 0 => x7Reduce1D2K1G1C0
  | 1 => x7Reduce1D2K1G1C0
  | 2 => x7Reduce1D2K1G1C0
  | 3 => x7Reduce1D2K1G1C1
  | 4 => x7Reduce1D2K1G1C1
  | 5 => x7Reduce1D2K1G1C2
  | 6 => x7Reduce1D2K1G1C2
  | 7 => x7Reduce1D2K1G1C3
  | 8 => x7Reduce1D2K1G1C3
  | 9 => x7Reduce1D2K1G1C4
  | 10 => x7Reduce1D2K1G1C4
  | 11 => x7Reduce1D2K1G1C5
  | _ => .floor []

def x7Reduce1D2K2G2C0 : X7Evidence := .floor [(0, (37800 / 187583)), (4, (4108 / 17053)), (6, (4315 / 17053)), (10, (207 / 68212))]

def x7Reduce1D2K2G2C1 : X7Evidence := .floor [(0, (380783781 / 1929390826)), (3, (646875 / 175399166)), (4, (83818333 / 350798332)), (6, (88993333 / 350798332)), (11, (646875 / 175399166))]

def x7Reduce1D2K2G2C2 : X7Evidence := .floor [(0, (144533781 / 756997076)), (3, (646875 / 68817916)), (4, (32468333 / 137635832)), (6, (35055833 / 137635832)), (12, (646875 / 137635832))]

def x7Reduce1D2K2G2C3 : X7Evidence := .floor [(0, (197351343 / 1098597478)), (3, (1940625 / 99872498)), (4, (46054999 / 199744996)), (6, (51229999 / 199744996)), (13, (646875 / 99872498))]

def x7Reduce1D2K2G2C4 : X7Evidence := .floor [(0, (26408781 / 170800201)), (3, (646875 / 15527291)), (4, (6793333 / 31054582)), (6, (8087083 / 31054582)), (14, (646875 / 62109164))]

def x7Reduce1D2K2G2C5 : X7Evidence := .floor [(1, (277317 / 1488938)), (3, (309375 / 473753)), (4, (72032 / 473753)), (6, (1451 / 67679)), (14, (61875 / 1895012))]

def x7Reduce1D2K2G2C6 : X7Evidence := .floor [(1, (277317 / 1488938)), (3, (309375 / 473753)), (4, (72032 / 473753)), (6, (1451 / 67679)), (14, (61875 / 1895012))]

def x7Reduce1D2K2G2C7 : X7Evidence := .floor [(1, (277317 / 1488938)), (3, (309375 / 473753)), (4, (72032 / 473753)), (6, (1451 / 67679)), (14, (61875 / 1895012))]

def x7Reduce1D2K2G2 : ℕ → X7Evidence
  | 0 => x7Reduce1D2K2G2C0
  | 1 => x7Reduce1D2K2G2C0
  | 2 => x7Reduce1D2K2G2C0
  | 3 => x7Reduce1D2K2G2C0
  | 4 => x7Reduce1D2K2G2C0
  | 5 => x7Reduce1D2K2G2C1
  | 6 => x7Reduce1D2K2G2C2
  | 7 => x7Reduce1D2K2G2C3
  | 8 => x7Reduce1D2K2G2C4
  | 9 => x7Reduce1D2K2G2C5
  | 10 => x7Reduce1D2K2G2C6
  | 11 => x7Reduce1D2K2G2C7
  | _ => .floor []

def x7Reduce1D2K2G1C0 : X7Evidence := .floor [(0, (37800 / 187583)), (4, (4108 / 17053)), (6, (4315 / 17053)), (10, (207 / 68212))]

def x7Reduce1D2K2G1C1 : X7Evidence := .floor [(0, (144533781 / 756997076)), (3, (646875 / 68817916)), (4, (32468333 / 137635832)), (6, (35055833 / 137635832)), (11, (646875 / 137635832))]

def x7Reduce1D2K2G1C2 : X7Evidence := .floor [(0, (26408781 / 170800201)), (3, (646875 / 15527291)), (4, (6793333 / 31054582)), (6, (8087083 / 31054582)), (12, (646875 / 62109164))]

def x7Reduce1D2K2G1C3 : X7Evidence := .floor [(1, (277317 / 1488938)), (3, (309375 / 473753)), (4, (72032 / 473753)), (6, (1451 / 67679)), (12, (61875 / 1895012))]

def x7Reduce1D2K2G1C4 : X7Evidence := .floor [(1, (277317 / 1488938)), (3, (309375 / 473753)), (4, (72032 / 473753)), (6, (1451 / 67679)), (12, (61875 / 1895012))]

def x7Reduce1D2K2G1 : ℕ → X7Evidence
  | 0 => x7Reduce1D2K2G1C0
  | 1 => x7Reduce1D2K2G1C0
  | 2 => x7Reduce1D2K2G1C0
  | 3 => x7Reduce1D2K2G1C0
  | 4 => x7Reduce1D2K2G1C0
  | 5 => x7Reduce1D2K2G1C1
  | 6 => x7Reduce1D2K2G1C1
  | 7 => x7Reduce1D2K2G1C2
  | 8 => x7Reduce1D2K2G1C2
  | 9 => x7Reduce1D2K2G1C3
  | 10 => x7Reduce1D2K2G1C3
  | 11 => x7Reduce1D2K2G1C4
  | _ => .floor []

def x7Reduce1D3K1G3C0 : X7Evidence := .floor [(0, (11672 / 33)), (1, (11668 / 33)), (6, (1 / 3)), (10, (1 / 6))]

def x7Reduce1D3K1G3C1 : X7Evidence := .floor [(0, (6632 / 33)), (1, (6628 / 33)), (4, (1 / 9)), (6, (1 / 3)), (11, (1 / 9))]

def x7Reduce1D3K1G3C2 : X7Evidence := .floor [(0, (4112 / 33)), (1, (4108 / 33)), (4, (1 / 6)), (6, (1 / 3)), (12, (1 / 12))]

def x7Reduce1D3K1G3C3 : X7Evidence := .floor [(0, (2600 / 33)), (1, (236 / 3)), (4, (1 / 5)), (6, (1 / 3)), (13, (1 / 15))]

def x7Reduce1D3K1G3C4 : X7Evidence := .floor [(0, (1592 / 33)), (1, (1588 / 33)), (4, (2 / 9)), (6, (1 / 3)), (14, (1 / 18))]

def x7Reduce1D3K1G3C5 : X7Evidence := .floor [(0, (872 / 33)), (1, (868 / 33)), (4, (5 / 21)), (6, (1 / 3)), (15, (1 / 21))]

def x7Reduce1D3K1G3C6 : X7Evidence := .floor [(0, (332 / 33)), (1, (328 / 33)), (4, (1 / 4)), (6, (1 / 3)), (16, (1 / 24))]

def x7Reduce1D3K1G3C7 : X7Evidence := .floor [(1, (143705 / 537724)), (3, (390625 / 513282)), (4, (2116021 / 9239076)), (16, (1 / 24)), (17, (48437 / 4619538))]

def x7Reduce1D3K1G3C8 : X7Evidence := .floor [(1, (1222 / 6875)), (3, (2 / 3)), (4, (5954687 / 23625000)), (16, (56771 / 1750000)), (17, (48437 / 5906250))]

def x7Reduce1D3K1G3C9 : X7Evidence := .floor [(1, (1222 / 6875)), (3, (2 / 3)), (4, (5954687 / 23625000)), (16, (56771 / 1750000)), (17, (48437 / 5906250))]

def x7Reduce1D3K1G3 : ℕ → X7Evidence
  | 0 => x7Reduce1D3K1G3C0
  | 1 => x7Reduce1D3K1G3C0
  | 2 => x7Reduce1D3K1G3C0
  | 3 => x7Reduce1D3K1G3C1
  | 4 => x7Reduce1D3K1G3C2
  | 5 => x7Reduce1D3K1G3C3
  | 6 => x7Reduce1D3K1G3C4
  | 7 => x7Reduce1D3K1G3C5
  | 8 => x7Reduce1D3K1G3C6
  | 9 => x7Reduce1D3K1G3C7
  | 10 => x7Reduce1D3K1G3C8
  | 11 => x7Reduce1D3K1G3C9
  | _ => .floor []

def x7Reduce1D3K1G1C0 : X7Evidence := .floor [(0, (6632 / 33)), (1, (6628 / 33)), (4, (1 / 9)), (6, (1 / 3)), (10, (1 / 9))]

def x7Reduce1D3K1G1C1 : X7Evidence := .floor [(0, (1592 / 33)), (1, (1588 / 33)), (4, (2 / 9)), (6, (1 / 3)), (11, (1 / 18))]

def x7Reduce1D3K1G1C2 : X7Evidence := .floor [(0, (10712 / 302619)), (3, (575000 / 6354999)), (4, (13678331 / 57194991)), (6, (1 / 3)), (12, (2693333 / 57194991))]

def x7Reduce1D3K1G1C3 : X7Evidence := .floor [(0, (431158 / 4773749)), (3, (3306250 / 14321247)), (4, (37577075 / 128891223)), (6, (693472 / 4773749)), (12, (2693333 / 128891223))]

def x7Reduce1D3K1G1 : ℕ → X7Evidence
  | 0 => x7Reduce1D3K1G1C0
  | 1 => x7Reduce1D3K1G1C0
  | 2 => x7Reduce1D3K1G1C0
  | 3 => x7Reduce1D3K1G1C0
  | 4 => x7Reduce1D3K1G1C1
  | 5 => x7Reduce1D3K1G1C1
  | 6 => x7Reduce1D3K1G1C1
  | 7 => x7Reduce1D3K1G1C2
  | 8 => x7Reduce1D3K1G1C2
  | 9 => x7Reduce1D3K1G1C2
  | 10 => x7Reduce1D3K1G1C3
  | 11 => x7Reduce1D3K1G1C3
  | _ => .floor []

def x7Reduce1D4K1G4C0 : X7Evidence := .floor [(0, (1764729 / 8802134)), (3, (71875 / 16804074)), (4, (8258287 / 33608148)), (6, (1 / 4)), (10, (71875 / 33608148))]

def x7Reduce1D4K1G4C1 : X7Evidence := .floor [(0, (3044187 / 15406402)), (3, (71875 / 9804074)), (4, (14418611 / 58824444)), (6, (1 / 4)), (11, (71875 / 29412222))]

def x7Reduce1D4K1G4C2 : X7Evidence := .floor [(0, (639729 / 3302134)), (3, (71875 / 6304074)), (4, (1540081 / 6304074)), (6, (1 / 4)), (12, (71875 / 25216296))]

def x7Reduce1D4K1G4C3 : X7Evidence := .floor [(0, (414729 / 2202134)), (3, (71875 / 4204074)), (4, (2044537 / 8408148)), (6, (1 / 4)), (13, (14375 / 4204074))]

def x7Reduce1D4K1G4C4 : X7Evidence := .floor [(0, (794187 / 4406402)), (3, (71875 / 2804074)), (4, (4062361 / 16824444)), (6, (1 / 4)), (14, (71875 / 16824444))]

def x7Reduce1D4K1G4C5 : X7Evidence := .floor [(0, (47961 / 287606)), (3, (3125 / 78438)), (4, (262033 / 1098132)), (6, (1 / 4)), (15, (3125 / 549066))]

def x7Reduce1D4K1G4C6 : X7Evidence := .floor [(0, (77229 / 552134)), (3, (71875 / 1054074)), (4, (982199 / 4216296)), (6, (1 / 4)), (16, (71875 / 8432592))]

def x7Reduce1D4K1G4C7 : X7Evidence := .floor [(1, (3461157 / 44481448)), (3, (928125 / 2021884)), (4, (1712509 / 8087536)), (6, (49024 / 505471)), (16, (309375 / 16175072))]

def x7Reduce1D4K1G4C8 : X7Evidence := .floor [(1, (3461157 / 44481448)), (3, (928125 / 2021884)), (4, (1712509 / 8087536)), (6, (49024 / 505471)), (16, (309375 / 16175072))]

def x7Reduce1D4K1G4C9 : X7Evidence := .floor [(1, (3461157 / 44481448)), (3, (928125 / 2021884)), (4, (1712509 / 8087536)), (6, (49024 / 505471)), (16, (309375 / 16175072))]

def x7Reduce1D4K1G4 : ℕ → X7Evidence
  | 0 => x7Reduce1D4K1G4C0
  | 1 => x7Reduce1D4K1G4C0
  | 2 => x7Reduce1D4K1G4C0
  | 3 => x7Reduce1D4K1G4C1
  | 4 => x7Reduce1D4K1G4C2
  | 5 => x7Reduce1D4K1G4C3
  | 6 => x7Reduce1D4K1G4C4
  | 7 => x7Reduce1D4K1G4C5
  | 8 => x7Reduce1D4K1G4C6
  | 9 => x7Reduce1D4K1G4C7
  | 10 => x7Reduce1D4K1G4C8
  | 11 => x7Reduce1D4K1G4C9
  | _ => .floor []

def x7Reduce1D5K1G5C0 : X7Evidence := .floor [(0, (5824 / 15625)), (1, (105833 / 343750)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce1D5K1G5C1 : X7Evidence := .floor [(0, (5824 / 15625)), (1, (105833 / 343750)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce1D5K1G5C2 : X7Evidence := .floor [(0, (5824 / 15625)), (1, (105833 / 343750)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce1D5K1G5C3 : X7Evidence := .floor [(0, (5824 / 15625)), (1, (105833 / 343750)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce1D5K1G5C4 : X7Evidence := .floor [(0, (5824 / 15625)), (1, (105833 / 343750)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce1D5K1G5C5 : X7Evidence := .floor [(0, (5824 / 15625)), (1, (105833 / 343750)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce1D5K1G5C6 : X7Evidence := .floor [(0, (5824 / 15625)), (1, (105833 / 343750)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce1D5K1G5C7 : X7Evidence := .floor [(0, (5824 / 15625)), (1, (105833 / 343750)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce1D5K1G5C8 : X7Evidence := .floor [(0, (5824 / 15625)), (1, (105833 / 343750)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce1D5K1G5C9 : X7Evidence := .floor [(0, (5824 / 15625)), (1, (105833 / 343750)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce1D5K1G5 : ℕ → X7Evidence
  | 0 => x7Reduce1D5K1G5C0
  | 1 => x7Reduce1D5K1G5C0
  | 2 => x7Reduce1D5K1G5C0
  | 3 => x7Reduce1D5K1G5C1
  | 4 => x7Reduce1D5K1G5C2
  | 5 => x7Reduce1D5K1G5C3
  | 6 => x7Reduce1D5K1G5C4
  | 7 => x7Reduce1D5K1G5C5
  | 8 => x7Reduce1D5K1G5C6
  | 9 => x7Reduce1D5K1G5C7
  | 10 => x7Reduce1D5K1G5C8
  | 11 => x7Reduce1D5K1G5C9
  | _ => .floor []

def x7Reduce1D5K1G1C0 : X7Evidence := .floor [(0, (5824 / 15625)), (1, (105833 / 343750)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce1D5K1G1C1 : X7Evidence := .floor [(0, (5824 / 15625)), (1, (105833 / 343750)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce1D5K1G1C2 : X7Evidence := .floor [(0, (5824 / 15625)), (1, (105833 / 343750)), (3, (1 / 5)), (4, (1 / 5)), (6, (1 / 5))]

def x7Reduce1D5K1G1 : ℕ → X7Evidence
  | 0 => x7Reduce1D5K1G1C0
  | 1 => x7Reduce1D5K1G1C0
  | 2 => x7Reduce1D5K1G1C0
  | 3 => x7Reduce1D5K1G1C0
  | 4 => x7Reduce1D5K1G1C0
  | 5 => x7Reduce1D5K1G1C0
  | 6 => x7Reduce1D5K1G1C1
  | 7 => x7Reduce1D5K1G1C1
  | 8 => x7Reduce1D5K1G1C1
  | 9 => x7Reduce1D5K1G1C1
  | 10 => x7Reduce1D5K1G1C1
  | 11 => x7Reduce1D5K1G1C2
  | _ => .floor []

def x7Reduce1Cases : X7Type → ℕ → X7Evidence
  | ⟨1, 2, 0⟩ => x7Reduce1D1K2G1
  | ⟨1, 5, 0⟩ => x7Reduce1D1K5G1
  | ⟨2, 1, 0⟩ => x7Reduce1D2K1G2
  | ⟨2, 1, 1⟩ => x7Reduce1D2K1G1
  | ⟨2, 2, 0⟩ => x7Reduce1D2K2G2
  | ⟨2, 2, 1⟩ => x7Reduce1D2K2G1
  | ⟨3, 1, 0⟩ => x7Reduce1D3K1G3
  | ⟨3, 1, 1⟩ => x7Reduce1D3K1G1
  | ⟨3, 1, 2⟩ => x7Reduce1D3K1G1
  | ⟨4, 1, 0⟩ => x7Reduce1D4K1G4
  | ⟨5, 1, 0⟩ => x7Reduce1D5K1G5
  | ⟨5, 1, 1⟩ => x7Reduce1D5K1G1
  | ⟨5, 1, 2⟩ => x7Reduce1D5K1G1
  | ⟨5, 1, 3⟩ => x7Reduce1D5K1G1
  | ⟨5, 1, 4⟩ => x7Reduce1D5K1G1
  | _ => fun _ => .floor []

theorem x7Reduce1Cases_ok : ∀ ty ∈ x7NonSurvivors, ∀ q ≤ 11,
    (x7Reduce1Cases ty q).ok x7Reduce1Cell ty q = true := by
  intro ty hty q hq
  simp only [x7NonSurvivors, List.mem_cons, List.not_mem_nil, or_false] at hty
  rcases hty with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> interval_cases q <;> decide +kernel

def x7Reduce1Strip : X7Strip x7NonSurvivors := ⟨x7Reduce1Cell, x7Reduce1Cases, x7Reduce1Cases_ok⟩

end Erdos361.Certificates.Row24Signed
