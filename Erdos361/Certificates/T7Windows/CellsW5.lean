module

public import Erdos361.Certificates.T7Windows.Checker

/-!
# Window cells of chain `w5`

`decide +kernel` checks the 13 window-LP cells on `[3/40, 1/12]`.

Generated certificate data.
-/

@[expose] public section

namespace Erdos361.Certificates.T7Windows

/-- The cells of chain `w5`, in increasing order. -/
def cells_w5 : List Cell := [
    ⟨⟨3, 39⟩, ⟨1201, 15999⟩, ⟨1, 3⟩, ⟨7, 3⟩, 5,
      [(.shell, ⟨1, 0⟩), (.lev 4, ⟨1, 0⟩), (.pair 0 3 (.trunc 0), ⟨1, 0⟩),
      (.pair 1 2 (.trunc 0), ⟨1, 0⟩)]⟩,
    ⟨⟨1201, 15999⟩, ⟨601, 7999⟩, ⟨1, 3⟩, ⟨7, 3⟩, 5,
      [(.shell, ⟨1, 0⟩), (.pos 4, ⟨1, 0⟩), (.posP 5, ⟨1, 0⟩), (.pair 0 3 (.trunc 0), ⟨1, 0⟩),
      (.pair 1 2 (.trunc 0), ⟨1, 0⟩)]⟩,
    ⟨⟨601, 7999⟩, ⟨301, 3999⟩, ⟨1, 3⟩, ⟨7, 3⟩, 5,
      [(.shell, ⟨1, 0⟩), (.pos 4, ⟨1, 0⟩), (.posP 5, ⟨1, 0⟩), (.pair 0 3 (.trunc 0), ⟨1, 0⟩),
      (.pair 1 2 (.trunc 0), ⟨1, 0⟩)]⟩,
    ⟨⟨301, 3999⟩, ⟨151, 1999⟩, ⟨1, 3⟩, ⟨7, 3⟩, 5,
      [(.shell, ⟨1, 0⟩), (.pos 4, ⟨1, 0⟩), (.posP 5, ⟨1, 0⟩), (.pair 0 3 (.trunc 0), ⟨1, 0⟩),
      (.pair 1 2 (.trunc 0), ⟨1, 0⟩)]⟩,
    ⟨⟨151, 1999⟩, ⟨19, 249⟩, ⟨1, 3⟩, ⟨7, 3⟩, 5,
      [(.shell, ⟨1, 0⟩), (.pos 4, ⟨1, 0⟩), (.posP 5, ⟨1, 0⟩), (.pair 0 3 (.trunc 0), ⟨1, 0⟩),
      (.pair 1 2 (.trunc 0), ⟨1, 0⟩)]⟩,
    ⟨⟨19, 249⟩, ⟨77, 999⟩, ⟨1, 3⟩, ⟨7, 3⟩, 5,
      [(.shell, ⟨1, 0⟩), (.pos 4, ⟨1, 0⟩), (.posP 5, ⟨1, 0⟩), (.pair 0 3 (.trunc 0), ⟨1, 0⟩),
      (.pair 1 2 (.trunc 0), ⟨1, 0⟩)]⟩,
    ⟨⟨77, 999⟩, ⟨39, 499⟩, ⟨23, 59⟩, ⟨0, 0⟩, 4,
      [(.shell, ⟨1, 0⟩), (.posP 4, ⟨1, 0⟩), (.pair 0 3 (.trunc 0), ⟨1, 0⟩),
      (.pair 1 2 (.trunc 0), ⟨1, 0⟩)]⟩,
    ⟨⟨39, 499⟩, ⟨79, 999⟩, ⟨23, 59⟩, ⟨0, 0⟩, 4,
      [(.shell, ⟨1, 0⟩), (.posP 4, ⟨1, 0⟩), (.pair 0 3 (.trunc 0), ⟨1, 0⟩),
      (.pair 1 2 (.trunc 0), ⟨1, 0⟩)]⟩,
    ⟨⟨79, 999⟩, ⟨2, 24⟩, ⟨23, 59⟩, ⟨0, 0⟩, 4,
      [(.shell, ⟨1, 0⟩), (.posP 4, ⟨1, 0⟩), (.pair 0 3 (.trunc 0), ⟨1, 0⟩),
      (.pair 1 2 (.trunc 0), ⟨1, 0⟩)]⟩,
    ⟨⟨2, 24⟩, ⟨81, 999⟩, ⟨23, 59⟩, ⟨0, 0⟩, 4,
      [(.shell, ⟨1, 0⟩), (.posP 4, ⟨1, 0⟩), (.pair 0 3 (.trunc 0), ⟨1, 0⟩),
      (.pair 1 2 (.trunc 0), ⟨1, 0⟩)]⟩,
    ⟨⟨81, 999⟩, ⟨41, 499⟩, ⟨23, 59⟩, ⟨0, 0⟩, 4,
      [(.shell, ⟨1, 0⟩), (.posP 4, ⟨1, 0⟩), (.pair 0 3 (.trunc 0), ⟨1, 0⟩),
      (.pair 1 2 (.trunc 0), ⟨1, 0⟩)]⟩,
    ⟨⟨41, 499⟩, ⟨83, 999⟩, ⟨23, 59⟩, ⟨0, 0⟩, 4,
      [(.shell, ⟨1, 0⟩), (.posP 4, ⟨1, 0⟩), (.pair 0 3 (.trunc 0), ⟨1, 0⟩),
      (.pair 1 2 (.trunc 0), ⟨1, 0⟩)]⟩,
    ⟨⟨83, 999⟩, ⟨1, 11⟩, ⟨23, 59⟩, ⟨0, 0⟩, 4,
      [(.shell, ⟨1, 0⟩), (.posP 4, ⟨1, 0⟩), (.pair 0 3 (.trunc 0), ⟨1, 0⟩),
      (.pair 1 2 (.trunc 0), ⟨1, 0⟩)]⟩]

/-- The cells of chain `w5` pass and chain from `3/40` to `1/12`. -/
theorem cells_w5_ok : chainOK ⟨3, 39⟩ ⟨1, 11⟩ cells_w5 = true := by
  decide +kernel

end Erdos361.Certificates.T7Windows
