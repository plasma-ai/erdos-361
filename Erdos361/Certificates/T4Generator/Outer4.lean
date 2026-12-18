module

public import Erdos361.Certificates.T4Generator.Ledger

/-! # Row 19 ledger run `Outer4` at cutoff 5/22 and benchmark 10379/302500

Generated certificate data. -/

@[expose] public section

namespace Erdos361.Certificates.T4Generator

/-- Cells 0 through 5 of range 0. -/
def outer4Cells0_0 : List Cell := [
  ⟨⟨5, 65⟩, ⟨9, 109⟩, 2,
    [⟨.block, [1, 0], ⟨[1, 0], [], ⟨9, 439⟩⟩⟩,
     ⟨.block, [1, 1], ⟨[0, 1], [], ⟨9, 604⟩⟩⟩],
    .split [4, 1] ⟨306, 3574⟩
    (.leaf [(1, ⟨3, 3⟩), (2, ⟨1, 3⟩)])
    (.cons [⟨1, 43⟩, ⟨5, 1187⟩]
      (.leaf [(0, ⟨1, 0⟩), (3, ⟨1, 0⟩)])
      (.cons [⟨27, 1209⟩, ⟨5, 362⟩]
      (.leaf [(0, ⟨1, 0⟩), (3, ⟨1, 0⟩)])
      (.cons [⟨18, 934⟩, ⟨10, 560⟩]
      (.leaf [(2, ⟨1, 0⟩), (1, ⟨1, 0⟩)])
      .nil)))⟩,
  ⟨⟨9, 109⟩, ⟨29, 329⟩, 2,
    [⟨.block, [1, 0], ⟨[1, 0], [], ⟨29, 1319⟩⟩⟩,
     ⟨.prefixCap, [1], ⟨[0, 1], [], ⟨7, 549⟩⟩⟩],
    .split [4, 1] ⟨986, 10724⟩
    (.leaf [(1, ⟨3, 3⟩), (2, ⟨1, 3⟩)])
    (.cons [⟨29, 1187⟩, ⟨7, 1979⟩]
      (.leaf [(0, ⟨1, 0⟩), (3, ⟨1, 0⟩)])
      (.cons [⟨29, 1209⟩, ⟨7, 604⟩]
      (.leaf [(0, ⟨1, 0⟩), (3, ⟨1, 0⟩)])
      (.cons [⟨58, 2804⟩, ⟨14, 934⟩]
      (.leaf [(2, ⟨1, 0⟩), (1, ⟨1, 0⟩)])
      .nil)))⟩,
  ⟨⟨29, 329⟩, ⟨31, 329⟩, 2,
    [⟨.block, [1, 0], ⟨[1, 0], [], ⟨31, 1319⟩⟩⟩,
     ⟨.prefixCap, [1], ⟨[0, 1], [], ⟨2, 164⟩⟩⟩],
    .split [4, 1] ⟨1054, 10724⟩
    (.leaf [(1, ⟨3, 3⟩), (2, ⟨1, 3⟩)])
    (.cons [⟨31, 1187⟩, ⟨17, 5939⟩]
      (.leaf [(0, ⟨1, 0⟩), (3, ⟨1, 0⟩)])
      (.cons [⟨31, 1209⟩, ⟨17, 1814⟩]
      (.leaf [(0, ⟨1, 0⟩), (3, ⟨1, 0⟩)])
      (.cons [⟨62, 2804⟩, ⟨2, 164⟩]
      (.leaf [(2, ⟨1, 0⟩), (1, ⟨1, 0⟩)])
      .nil)))⟩,
  ⟨⟨31, 329⟩, ⟨16, 164⟩, 2,
    [⟨.block, [1, 0], ⟨[1, 0], [], ⟨4, 164⟩⟩⟩,
     ⟨.prefixCap, [1], ⟨[0, 1], [], ⟨1, 119⟩⟩⟩],
    .leaf [(0, ⟨1, 0⟩), (1, ⟨1, 0⟩)]⟩,
  ⟨⟨16, 164⟩, ⟨13, 131⟩, 2,
    [⟨.block, [1, 0], ⟨[1, 0], [], ⟨13, 527⟩⟩⟩,
     ⟨.prefixCap, [1], ⟨[0, 1], [], ⟨1, 95⟩⟩⟩],
    .split [4, 1] ⟨17, 164⟩
    (.leaf [(1, ⟨3, 3⟩), (2, ⟨1, 3⟩)])
    (.cons [⟨65, 2375⟩, ⟨1, 539⟩]
      (.leaf [(0, ⟨1, 0⟩), (3, ⟨1, 0⟩)])
      (.cons [⟨13, 483⟩, ⟨1, 164⟩]
      (.leaf [(0, ⟨1, 0⟩), (3, ⟨1, 0⟩)])
      (.cons [⟨13, 560⟩, ⟨2, 254⟩]
      (.leaf [(2, ⟨1, 0⟩), (3, ⟨1, 0⟩)])
      .nil)))⟩,
  ⟨⟨13, 131⟩, ⟨1, 9⟩, 2,
    [⟨.prefixCap, [0], ⟨[1, 1], [], ⟨3, 87⟩⟩⟩],
    .leaf [(0, ⟨1, 0⟩)]⟩]

/-- Every cell of block 0 of range 0 passes. -/
theorem outer4Cells0_0_ok : outer4Cells0_0.all (cellOK ⟨5, 21⟩ ⟨10379, 302499⟩) = true := by
  decide +kernel

/-- The certified scale range 0 of the run, `[5/66, 1/10]`. -/
def outer40 : Run :=
  ⟨⟨5, 21⟩, ⟨10379, 302499⟩, ⟨5, 65⟩, ⟨1, 9⟩,
    outer4Cells0_0⟩

/-- The cells of range 0 cover it. -/
theorem outer40_chain : chainOK outer40.high outer40.low outer40.cells = true ∧
    NQ.lt outer40.low outer40.high = true := by
  decide +kernel

/-- Range 0 passes. -/
theorem outer40_ok : runOK outer40 = true := by
  simp only [runOK, Bool.and_eq_true, outer40_chain, and_true]
  change (outer4Cells0_0).all (cellOK ⟨5, 21⟩ ⟨10379, 302499⟩) = true
  exact outer4Cells0_0_ok

/-- The benchmark of range 0 is at most the ramp at its cutoff. -/
theorem outer40_below : belowRamp outer40 = true := by decide +kernel

end Erdos361.Certificates.T4Generator
