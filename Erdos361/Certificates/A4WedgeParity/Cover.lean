module

public import Erdos361.Certificates.A4WedgeParity.Leaves
import Erdos361.Certificates.Cert11A.Sound

/-!
# The parity path of the donor type `(2, 2)` on the wedge, the bound

The final theorem: the parity path's bound on the box is below `1/10`.
-/

@[expose] public section

namespace Erdos361.Certificates.A4WedgeParity

open Cert11A

/-- **Parity path on the wedge.** For a donor of type `(2, 2)` with odd `x_n` and mass
above `1213/88200`, the bound of the parity path on
`[7/60, 23/196] × [7/60 + 4 · 1213/88200, 8/45]` is below `1/10`. -/
theorem parity_below : parity.Below box (1 / 10) :=
  Path.certOK_sound leaf

end Erdos361.Certificates.A4WedgeParity
