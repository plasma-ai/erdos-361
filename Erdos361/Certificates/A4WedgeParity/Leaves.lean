module

public import Erdos361.Certificates.A4WedgeParity.Parity

/-!
# The parity path of the donor type `(2, 2)` on the wedge, the box

The certificate of the box. `decide +kernel` checks it.

Generated certificate data.
-/

@[expose] public section

namespace Erdos361.Certificates.A4WedgeParity

/-- The box, with bound `3614393/40336800`. -/
theorem leaf : leafOK
    [[.hole 33, .hole 18, .comp (10009/44100) (2707/7350), .hole 17],
     [.comp (7/60) (2707/14700), .hole 18, .hole 25, .comp (14843/44100) (59/140)]]
    [(-5, 0), (-4, 1), (-3, 1), (-5, -1), (-2, 3), (-7, -2), (0, 4), (-8, -4)]
    [[45/343, 32/207, 532/1725, 1751/5145, 294/575, 134/225, 3196/5175, 4261/5175, 1482/1715,
      1514/1725, 1],
     [101/1725, 139/1725, 1751/5145, 1996/5145, 3029/5175, 3394/5145, 1193/1725, 1482/1715,
      4691/5145, 1]]
    = true := by
  decide +kernel

end Erdos361.Certificates.A4WedgeParity
