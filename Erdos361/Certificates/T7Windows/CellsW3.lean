module

public import Erdos361.Certificates.T7Windows.Checker

/-!
# Window cells of chain `w3`

`decide +kernel` checks the 1 window-LP cells on `[547/10000, 1/18]`.

Generated certificate data.
-/

@[expose] public section

namespace Erdos361.Certificates.T7Windows

/-- The cells of chain `w3`, in increasing order. -/
def cells_w3 : List Cell := [
    ⟨⟨547, 9999⟩, ⟨1, 17⟩, ⟨23, 59⟩, ⟨0, 0⟩, 6,
      [(.shell, ⟨1, 0⟩), (.posP 6, ⟨1, 0⟩), (.pair 2 3 (.trunc 0), ⟨1, 0⟩),
      (.blk 2 0 4 6, ⟨1, 0⟩)]⟩]

/-- The cells of chain `w3` pass and chain from `547/10000` to `1/18`. -/
theorem cells_w3_ok : chainOK ⟨547, 9999⟩ ⟨1, 17⟩ cells_w3 = true := by
  decide +kernel

end Erdos361.Certificates.T7Windows
