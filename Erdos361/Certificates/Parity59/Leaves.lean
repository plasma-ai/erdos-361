module

public import Erdos361.Certificates.Parity59.Parity

/-!
# The parity path at the join, the boxes

The certificates of the box for both parities of `x_n`.
`decide +kernel` checks each.

Generated certificate data.
-/

@[expose] public section

namespace Erdos361.Certificates.Parity59

/-- The box for minimum parity `0`, with bound `80317/1100736`. -/
theorem leaf0 : leafOK 0
    [[.hole 33, .hole 25, .comp (1027/2940) (257/735), .hole 2, .comp (1049/2940) (269/735),
      .hole 17],
     [.hole 26, .comp (1027/5880) (257/1470), .hole 4, .comp (1049/5880) (269/1470), .hole 18,
      .comp (173/735) (261/980), .hole 10, .comp (1741/5880) (257/735), .hole 2,
      .comp (1049/2940) (59/140)]]
    [(-5, 0), (-4, 1), (-3, 1), (-5, -1), (-2, 3), (-7, -2), (-1, 4), (-8, -3)]
    [[37/357, 79/357, 118/351, 10/21, 224/351, 259/351, 16/21, 31/39, 281/351, 101/119, 320/357, 1],
     [1/51, 71/702, 47/351, 1/6, 7/39, 7/27, 92/351, 205/702, 6/17, 127/357, 139/357, 20/51, 16/27,
      218/357, 439/702, 11/17, 161/234, 28/39, 253/351, 260/357, 16/21, 13/17, 281/351, 14/17,
      117/119, 1]]
    = true := by
  decide +kernel

/-- The box for minimum parity `1`, with bound `38551/393120`. -/
theorem leaf1 : leafOK 1
    [[.hole 33, .hole 18, .hole 3, .comp (1049/4410) (257/735), .hole 2,
      .comp (1049/2940) (269/735), .hole 17],
     [.comp (117/980) (257/1470), .hole 4, .hole 11, .hole 18, .hole 25,
      .comp (1027/2940) (257/735), .hole 2, .comp (1049/2940) (59/140)]]
    [(-5, 0), (-4, 1), (-3, 1), (-5, -1), (-2, 3), (-7, -2), (-1, 4), (-8, -3)]
    [[1/51, 6/119, 79/357, 115/357, 6/17, 20/51, 151/357, 90/119, 16/21, 13/17, 284/357, 281/351,
      320/357, 1],
     [68/351, 7/27, 11/17, 229/351, 242/357, 28/39, 1]]
    = true := by
  decide +kernel

end Erdos361.Certificates.Parity59
