module

public import Erdos361.Certificates.A4WedgeTernary.Root

/-!
# Certificate 11.A on the wedge, the leaves

The 3 leaves with their certificates.
`decide +kernel` checks each leaf.

Generated certificate data.
-/

@[expose] public section

namespace Erdos361.Certificates.A4WedgeTernary

/-- Leaf 0, with bound `598813/6050520`. -/
theorem leaf00 : leafOK [.B]
    [[.hole 33, .hole 10, .comp (923/2940) (59/140)],
     [.comp (7/60) (137/840), .hole 0, .hole 4, .hole 11, .hole 18, .hole 25,
      .comp (289/735) (59/140)],
     [.hole 41, .hole 26, .hole 11, .comp (923/4410) (73/210), .hole 2, .comp (313/840) (41/105),
      .hole 17]]
    [(-5, 0), (-4, 1)]
    [[9/98, 103/345, 77/115, 601/690, 1],
     [89/690, 38/115, 242/345, 89/98, 1],
     [2/7, 506/1029, 523/1029, 5/7, 1]]
    = true := by
  decide +kernel

/-- Leaf 1, with bound `2125/21609`. -/
theorem leaf01 : leafOK [.b, .B]
    [[.hole 33, .comp (1559/5880) (149/560), .hole 10, .comp (3629/11760) (59/140)],
     [.comp (7/60) (283/1680), .hole 0, .hole 4, .hole 11, .hole 18, .hole 25,
      .comp (2249/5880) (59/140)],
     [.hole 26, .hole 11, .comp (3629/17640) (73/210), .hole 2, .comp (617/1680) (31/84), .hole 17]]
    [(-5, 0), (-4, 1)]
    [[8/69, 27/196, 103/345, 77/115, 1139/1380, 1],
     [241/1380, 38/115, 242/345, 169/196, 61/69, 1],
     [2/7, 983/2058, 77/115, 5/7, 1]]
    = true := by
  decide +kernel

/-- Leaf 2, with bound `681/6860`. -/
theorem leaf02 : leafOK [.b, .b]
    [[.hole 33, .comp (187/735) (59/224), .hole 10, .comp (1783/5880) (59/140)],
     [.comp (7/60) (73/420), .hole 4, .hole 18, .hole 25, .comp (1093/2940) (59/140)],
     [.hole 26, .hole 11, .comp (1783/8820) (73/210), .hole 2, .hole 17]]
    [(-5, 0), (-4, 1)]
    [[103/345, 77/115, 269/345, 1],
     [76/345, 38/115, 242/345, 1],
     [2/7, 460/1029, 77/115, 5/7, 1]]
    = true := by
  decide +kernel

end Erdos361.Certificates.A4WedgeTernary
