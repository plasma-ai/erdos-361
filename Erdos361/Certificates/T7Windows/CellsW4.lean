module

public import Erdos361.Certificates.T7Windows.Checker

/-!
# Window cells of chain `w4`

`decide +kernel` checks the 11 window-LP cells on `[29/500, 1/15]`.

Generated certificate data.
-/

@[expose] public section

namespace Erdos361.Certificates.T7Windows

/-- The cells of chain `w4`, in increasing order. -/
def cells_w4 : List Cell := [
    ⟨⟨29, 499⟩, ⟨59, 999⟩, ⟨1, 3⟩, ⟨9, 3⟩, 6,
      [(.shell, ⟨1, 0⟩), (.lev 5, ⟨1, 0⟩), (.pair 0 4 (.trunc 3), ⟨1, 0⟩),
      (.pair 1 3 (.trunc 3), ⟨1, 0⟩), (.pair 2 2 (.trunc 3), ⟨1, 1⟩)]⟩,
    ⟨⟨59, 999⟩, ⟨3, 49⟩, ⟨1, 3⟩, ⟨9, 3⟩, 6,
      [(.shell, ⟨1, 0⟩), (.lev 5, ⟨1, 0⟩), (.pair 0 4 (.trunc 3), ⟨1, 0⟩),
      (.pair 1 3 (.trunc 3), ⟨1, 0⟩), (.pair 2 2 (.trunc 3), ⟨1, 1⟩)]⟩,
    ⟨⟨3, 49⟩, ⟨61, 999⟩, ⟨23, 59⟩, ⟨0, 0⟩, 6,
      [(.shell, ⟨1, 0⟩), (.lev 5, ⟨1, 0⟩), (.pair 0 4 (.trunc 1), ⟨1, 0⟩),
      (.pair 1 3 (.trunc 1), ⟨1, 0⟩), (.pair 2 2 (.trunc 1), ⟨1, 1⟩)]⟩,
    ⟨⟨61, 999⟩, ⟨31, 499⟩, ⟨23, 59⟩, ⟨0, 0⟩, 6,
      [(.shell, ⟨1, 0⟩), (.lev 5, ⟨1, 0⟩), (.pair 0 4 (.trunc 0), ⟨1, 0⟩),
      (.pair 1 3 (.trunc 0), ⟨1, 0⟩), (.pair 2 2 (.trunc 0), ⟨1, 1⟩)]⟩,
    ⟨⟨31, 499⟩, ⟨63, 999⟩, ⟨23, 59⟩, ⟨0, 0⟩, 6,
      [(.shell, ⟨1, 0⟩), (.lev 5, ⟨1, 0⟩), (.pair 0 4 (.trunc 0), ⟨1, 0⟩),
      (.pair 1 3 (.trunc 0), ⟨1, 0⟩), (.pair 2 2 (.trunc 0), ⟨1, 1⟩)]⟩,
    ⟨⟨63, 999⟩, ⟨253, 3999⟩, ⟨23, 59⟩, ⟨0, 0⟩, 6,
      [(.shell, ⟨1, 0⟩), (.lev 5, ⟨1, 0⟩), (.pair 0 4 (.trunc 0), ⟨1, 0⟩),
      (.pair 1 3 (.trunc 0), ⟨1, 0⟩), (.pair 2 2 (.trunc 0), ⟨1, 1⟩)]⟩,
    ⟨⟨253, 3999⟩, ⟨127, 1999⟩, ⟨23, 59⟩, ⟨0, 0⟩, 6,
      [(.shell, ⟨1, 0⟩), (.pos 5, ⟨1, 0⟩), (.posP 6, ⟨1, 0⟩), (.pair 0 4 (.trunc 0), ⟨1, 0⟩),
      (.pair 1 3 (.trunc 0), ⟨1, 0⟩), (.pair 2 2 (.trunc 0), ⟨1, 1⟩)]⟩,
    ⟨⟨127, 1999⟩, ⟨8, 124⟩, ⟨23, 59⟩, ⟨0, 0⟩, 6,
      [(.shell, ⟨1, 0⟩), (.pos 5, ⟨1, 0⟩), (.posP 6, ⟨1, 0⟩), (.pair 0 4 (.trunc 0), ⟨1, 0⟩),
      (.pair 1 3 (.trunc 0), ⟨1, 0⟩), (.pair 2 2 (.trunc 0), ⟨1, 1⟩)]⟩,
    ⟨⟨8, 124⟩, ⟨13, 199⟩, ⟨23, 59⟩, ⟨0, 0⟩, 5,
      [(.shell, ⟨1, 0⟩), (.posP 5, ⟨1, 0⟩), (.pair 0 4 (.trunc 0), ⟨1, 0⟩),
      (.pair 1 3 (.trunc 0), ⟨1, 0⟩), (.pair 2 2 (.trunc 0), ⟨1, 1⟩)]⟩,
    ⟨⟨13, 199⟩, ⟨33, 499⟩, ⟨23, 59⟩, ⟨0, 0⟩, 5,
      [(.shell, ⟨1, 0⟩), (.posP 5, ⟨1, 0⟩), (.pair 0 4 (.trunc 0), ⟨1, 0⟩),
      (.pair 1 3 (.trunc 0), ⟨1, 0⟩), (.pair 2 2 (.trunc 0), ⟨1, 1⟩)]⟩,
    ⟨⟨33, 499⟩, ⟨1, 14⟩, ⟨23, 59⟩, ⟨0, 0⟩, 5,
      [(.shell, ⟨1, 0⟩), (.posP 5, ⟨1, 0⟩), (.pair 0 4 (.trunc 0), ⟨1, 0⟩),
      (.pair 1 3 (.trunc 0), ⟨1, 0⟩), (.pair 2 2 (.trunc 0), ⟨1, 1⟩)]⟩]

/-- The cells of chain `w4` pass and chain from `29/500` to `1/15`. -/
theorem cells_w4_ok : chainOK ⟨29, 499⟩ ⟨1, 14⟩ cells_w4 = true := by
  decide +kernel

end Erdos361.Certificates.T7Windows
