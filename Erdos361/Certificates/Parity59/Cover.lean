module

public import Erdos361.Certificates.Parity59.Leaves
import Erdos361.Certificates.Cert11A.Sound

/-!
# The parity path at the join, the bound

The final theorem: for either parity of `x_n`, the parity path's bound on the box is below
`1/10`.
-/

@[expose] public section

namespace Erdos361.Certificates.Parity59

open Cert11A

/-- **The parity path at the join.** For `x_n` of parity `e`, the bound of the parity path on
`[117/980, 17/140] × [1/6, 128/735]` is below `1/10`. -/
theorem parity_below {e : ℕ} (he : e < 2) : (parity e).Below box (1 / 10) := by
  obtain rfl | rfl : e = 0 ∨ e = 1 := by omega
  · exact Path.certOK_sound leaf0
  · exact Path.certOK_sound leaf1

end Erdos361.Certificates.Parity59
