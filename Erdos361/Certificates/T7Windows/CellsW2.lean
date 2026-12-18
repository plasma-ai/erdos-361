module

public import Erdos361.Certificates.T7Windows.Checker

/-!
# Window cells of chain `w2`

`decide +kernel` checks the 6 window-LP cells on `[47/1000, 527/10000]`.

Generated certificate data.
-/

@[expose] public section

namespace Erdos361.Certificates.T7Windows

/-- The cells of chain `w2`, in increasing order. -/
def cells_w2 : List Cell := [
    ⟨⟨47, 999⟩, ⟨6, 124⟩, ⟨1, 3⟩, ⟨11, 3⟩, 8,
      [(.shell, ⟨1, 0⟩), (.lev 6, ⟨1, 0⟩), (.pair 0 5 (.trunc 4), ⟨1, 0⟩),
      (.pair 1 4 (.trunc 4), ⟨1, 0⟩), (.pair 2 3 (.trunc 4), ⟨1, 0⟩)]⟩,
    ⟨⟨6, 124⟩, ⟨49, 999⟩, ⟨1, 3⟩, ⟨11, 3⟩, 7,
      [(.shell, ⟨1, 0⟩), (.lev 6, ⟨1, 0⟩), (.pair 0 5 (.trunc 4), ⟨1, 0⟩),
      (.pair 1 4 (.trunc 4), ⟨1, 0⟩), (.pair 2 3 (.trunc 4), ⟨1, 0⟩)]⟩,
    ⟨⟨49, 999⟩, ⟨1, 19⟩, ⟨23, 59⟩, ⟨0, 0⟩, 7,
      [(.shell, ⟨1, 0⟩), (.lev 6, ⟨1, 0⟩), (.pair 0 5 (.trunc 4), ⟨1, 0⟩),
      (.pair 1 4 (.trunc 4), ⟨1, 0⟩), (.pair 2 3 (.trunc 4), ⟨1, 0⟩)]⟩,
    ⟨⟨1, 19⟩, ⟨51, 999⟩, ⟨23, 59⟩, ⟨0, 0⟩, 7,
      [(.shell, ⟨1, 0⟩), (.lev 6, ⟨1, 0⟩), (.pair 0 5 (.trunc 3), ⟨1, 0⟩),
      (.pair 1 4 (.trunc 3), ⟨1, 0⟩), (.pair 2 3 (.trunc 3), ⟨1, 0⟩)]⟩,
    ⟨⟨51, 999⟩, ⟨13, 249⟩, ⟨23, 59⟩, ⟨0, 0⟩, 7,
      [(.shell, ⟨1, 0⟩), (.lev 6, ⟨1, 0⟩), (.pair 0 5 (.trunc 1), ⟨1, 0⟩),
      (.pair 1 4 (.trunc 1), ⟨1, 0⟩), (.pair 2 3 (.trunc 1), ⟨1, 0⟩)]⟩,
    ⟨⟨13, 249⟩, ⟨527, 9999⟩, ⟨23, 59⟩, ⟨0, 0⟩, 7,
      [(.shell, ⟨1, 0⟩), (.lev 6, ⟨1, 0⟩), (.pair 0 5 (.trunc 0), ⟨1, 0⟩),
      (.pair 1 4 (.trunc 0), ⟨1, 0⟩), (.pair 2 3 (.trunc 0), ⟨1, 0⟩)]⟩]

/-- The cells of chain `w2` pass and chain from `47/1000` to `527/10000`. -/
theorem cells_w2_ok : chainOK ⟨47, 999⟩ ⟨527, 9999⟩ cells_w2 = true := by
  decide +kernel

end Erdos361.Certificates.T7Windows
