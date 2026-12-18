module

public import Erdos361.Certificates.T7Windows.Checker

/-!
# Window cells of chain `w1`

`decide +kernel` checks the 4 window-LP cells on `[1/24, 9/200]`.

Generated certificate data.
-/

@[expose] public section

namespace Erdos361.Certificates.T7Windows

/-- The cells of chain `w1`, in increasing order. -/
def cells_w1 : List Cell := [
    ⟨⟨1, 23⟩, ⟨16, 374⟩, ⟨23, 59⟩, ⟨0, 0⟩, 9,
      [(.shell, ⟨1, 0⟩), (.lev 7, ⟨1, 0⟩), (.pair 0 6 (.trunc 4), ⟨1, 0⟩),
      (.pair 1 5 (.trunc 4), ⟨1, 0⟩), (.pair 2 4 (.trunc 4), ⟨1, 0⟩),
      (.pair 3 3 (.trunc 4), ⟨1, 1⟩)]⟩,
    ⟨⟨16, 374⟩, ⟨131, 2999⟩, ⟨23, 59⟩, ⟨0, 0⟩, 8,
      [(.shell, ⟨1, 0⟩), (.lev 7, ⟨1, 0⟩), (.pair 0 6 (.trunc 3), ⟨1, 0⟩),
      (.pair 1 5 (.trunc 3), ⟨1, 0⟩), (.pair 2 4 (.trunc 3), ⟨1, 0⟩),
      (.pair 3 3 (.trunc 3), ⟨1, 1⟩)]⟩,
    ⟨⟨131, 2999⟩, ⟨67, 1499⟩, ⟨23, 59⟩, ⟨0, 0⟩, 8,
      [(.shell, ⟨1, 0⟩), (.lev 7, ⟨1, 0⟩), (.pair 0 6 (.trunc 2), ⟨1, 0⟩),
      (.pair 1 5 (.trunc 2), ⟨1, 0⟩), (.pair 2 4 (.trunc 2), ⟨1, 0⟩),
      (.pair 3 3 (.trunc 2), ⟨1, 1⟩)]⟩,
    ⟨⟨67, 1499⟩, ⟨9, 199⟩, ⟨23, 59⟩, ⟨0, 0⟩, 8,
      [(.shell, ⟨1, 0⟩), (.lev 7, ⟨1, 0⟩), (.pair 0 6 (.trunc 0), ⟨1, 0⟩),
      (.pair 3 3 (.trunc 0), ⟨1, 1⟩), (.blk 2 1 4 6, ⟨1, 0⟩)]⟩]

/-- The cells of chain `w1` pass and chain from `1/24` to `9/200`. -/
theorem cells_w1_ok : chainOK ⟨1, 23⟩ ⟨9, 199⟩ cells_w1 = true := by
  decide +kernel

end Erdos361.Certificates.T7Windows
