module

public import Erdos361.Certificates.T4Generator.Ledger

/-! # Row 19 ledger run `Outer5` at cutoff 41/180 and benchmark 21/605

Generated certificate data. -/

@[expose] public section

namespace Erdos361.Certificates.T4Generator

/-- Cells 0 through 4 of range 0. -/
def outer5Cells0_0 : List Cell := [
  ⟨⟨2, 24⟩, ⟨17, 199⟩, 2,
    [⟨.block, [1, 0], ⟨[1, 0], [], ⟨17, 799⟩⟩⟩,
     ⟨.prefixCap, [1], ⟨[0, 1], [], ⟨61, 4499⟩⟩⟩],
    .split [4, 1] ⟨289, 3249⟩
    (.leaf [(1, ⟨3, 3⟩), (2, ⟨1, 3⟩)])
    (.cons [⟨17, 719⟩, ⟨61, 16199⟩]
      (.leaf [(0, ⟨1, 0⟩), (3, ⟨1, 0⟩)])
      (.cons [⟨51, 2199⟩, ⟨61, 4949⟩]
      (.leaf [(0, ⟨1, 0⟩), (3, ⟨1, 0⟩)])
      (.cons [⟨1, 49⟩, ⟨61, 3824⟩]
      (.leaf [(2, ⟨1, 0⟩), (1, ⟨1, 0⟩)])
      .nil)))⟩,
  ⟨⟨17, 199⟩, ⟨9, 99⟩, 2,
    [⟨.block, [1, 0], ⟨[1, 0], [], ⟨9, 399⟩⟩⟩,
     ⟨.prefixCap, [1], ⟨[0, 1], [], ⟨13, 1124⟩⟩⟩],
    .leaf [(0, ⟨1, 0⟩), (1, ⟨1, 0⟩)]⟩,
  ⟨⟨9, 99⟩, ⟨19, 199⟩, 2,
    [⟨.block, [1, 0], ⟨[1, 0], [], ⟨19, 799⟩⟩⟩,
     ⟨.prefixCap, [1], ⟨[0, 1], [], ⟨1, 99⟩⟩⟩],
    .leaf [(0, ⟨1, 0⟩), (1, ⟨1, 0⟩)]⟩,
  ⟨⟨19, 199⟩, ⟨39, 399⟩, 2,
    [⟨.block, [1, 0], ⟨[1, 0], [], ⟨39, 1599⟩⟩⟩,
     ⟨.prefixCap, [1], ⟨[0, 1], [], ⟨29, 3199⟩⟩⟩],
    .leaf [(0, ⟨1, 0⟩), (1, ⟨1, 0⟩)]⟩,
  ⟨⟨39, 399⟩, ⟨1, 9⟩, 2,
    [⟨.prefixCap, [0], ⟨[1, 1], [], ⟨83, 2399⟩⟩⟩],
    .leaf [(0, ⟨1, 0⟩)]⟩]

/-- Every cell of block 0 of range 0 passes. -/
theorem outer5Cells0_0_ok : outer5Cells0_0.all (cellOK ⟨41, 179⟩ ⟨21, 604⟩) = true := by
  decide +kernel

/-- The certified scale range 0 of the run, `[2/25, 1/10]`. -/
def outer50 : Run :=
  ⟨⟨41, 179⟩, ⟨21, 604⟩, ⟨2, 24⟩, ⟨1, 9⟩,
    outer5Cells0_0⟩

/-- The cells of range 0 cover it. -/
theorem outer50_chain : chainOK outer50.high outer50.low outer50.cells = true ∧
    NQ.lt outer50.low outer50.high = true := by
  decide +kernel

/-- Range 0 passes. -/
theorem outer50_ok : runOK outer50 = true := by
  simp only [runOK, Bool.and_eq_true, outer50_chain, and_true]
  change (outer5Cells0_0).all (cellOK ⟨41, 179⟩ ⟨21, 604⟩) = true
  exact outer5Cells0_0_ok

/-- The benchmark of range 0 is at most the ramp at its cutoff. -/
theorem outer50_below : belowRamp outer50 = true := by decide +kernel

end Erdos361.Certificates.T4Generator
