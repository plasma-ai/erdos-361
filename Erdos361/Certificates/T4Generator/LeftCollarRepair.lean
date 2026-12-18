module

public import Erdos361.Certificates.T4Generator.Ledger

/-! # Row 19 ledger run `LeftCollarRepair` at cutoff 400099/1800000 and benchmark 1/30

Generated certificate data. -/

@[expose] public section

namespace Erdos361.Certificates.T4Generator

/-- Cells 0 through 0 of range 0. -/
def leftCollarRepairCells0_0 : List Cell := [
  ⟨⟨5201287, 115199999⟩, ⟨4401089, 95999999⟩, 4,
    [⟨.block, [1, 0], ⟨[1, 0, 0, 0], [], ⟨4401089, 383999999⟩⟩⟩,
     ⟨.block, [1, 2], ⟨[0, 0, 1, 0], [], ⟨400099, 47999999⟩⟩⟩,
     ⟨.prefixCap, [3], ⟨[0, 0, 0, 1], [], ⟨400099, 76799999⟩⟩⟩,
     ⟨.block, [2, 1], ⟨[0, 1, 1, 0], [], ⟨400099, 23999999⟩⟩⟩],
    .split [4, 5, 1, 0] ⟨74818513, 779999999⟩
    (.split [0, 0, 4, 6] ⟨2066975557, 37439999999⟩
     (.leaf [(0, ⟨1, 2⟩), (4, ⟨1, 5⟩), (3, ⟨1, 5⟩), (5, ⟨1, 5⟩)])
     (.cons [⟨4401089, 95999999⟩, ⟨4401089, 95999999⟩, ⟨5219107, 395999999⟩, ⟨400099, 105599999⟩]
       (.leaf [(0, ⟨1, 0⟩), (8, ⟨1, 0⟩), (3, ⟨1, 0⟩)])
       (.cons [⟨4401089, 95999999⟩, ⟨4401089, 95999999⟩, ⟨226253657, 20735999999⟩, ⟨400099, 86399999⟩]
       (.leaf [(0, ⟨1, 0⟩), (8, ⟨1, 0⟩), (3, ⟨1, 0⟩)])
       (.cons [⟨4401089, 95999999⟩, ⟨4401089, 95999999⟩, ⟨173440589, 19583999999⟩, ⟨400099, 81599999⟩]
       (.leaf [(0, ⟨1, 0⟩), (8, ⟨1, 0⟩), (3, ⟨1, 0⟩)])
       (.cons [⟨4401089, 95999999⟩, ⟨4401089, 95999999⟩, ⟨18063529, 2303999999⟩, ⟨400099, 62399999⟩]
       (.leaf [(0, ⟨1, 4⟩), (4, ⟨1, 4⟩), (2, ⟨1, 0⟩), (7, ⟨4, 4⟩)])
       .nil)))))
    (.cons [⟨400099, 31999999⟩, ⟨400099, 47999999⟩, ⟨400099, 47999999⟩, ⟨400099, 52799999⟩]
      (.split [0, 0, 4, 6] ⟨2066975557, 37439999999⟩
      (.leaf [(0, ⟨1, 0⟩), (5, ⟨1, 0⟩), (1, ⟨1, 2⟩), (8, ⟨1, 5⟩)])
      (.cons [⟨4401089, 95999999⟩, ⟨4401089, 95999999⟩, ⟨5219107, 395999999⟩, ⟨400099, 105599999⟩]
        (.leaf [(0, ⟨1, 0⟩), (5, ⟨1, 0⟩), (1, ⟨1, 0⟩), (11, ⟨1, 0⟩)])
        (.cons [⟨4401089, 95999999⟩, ⟨4401089, 95999999⟩, ⟨226253657, 20735999999⟩, ⟨400099, 86399999⟩]
        (.leaf [(0, ⟨1, 0⟩), (5, ⟨1, 0⟩), (1, ⟨1, 0⟩), (11, ⟨1, 0⟩)])
        (.cons [⟨4401089, 95999999⟩, ⟨4401089, 95999999⟩, ⟨173440589, 19583999999⟩, ⟨400099, 81599999⟩]
        (.leaf [(0, ⟨1, 0⟩), (5, ⟨1, 0⟩), (1, ⟨1, 0⟩), (11, ⟨1, 0⟩)])
        (.cons [⟨4401089, 95999999⟩, ⟨4401089, 95999999⟩, ⟨18063529, 2303999999⟩, ⟨400099, 62399999⟩]
        (.leaf [(0, ⟨1, 0⟩), (5, ⟨1, 0⟩), (10, ⟨1, 0⟩), (2, ⟨1, 0⟩)])
        .nil)))))
      (.cons [⟨4401089, 407999999⟩, ⟨4401089, 407999999⟩, ⟨4401089, 407999999⟩, ⟨400099, 40799999⟩]
      (.leaf [(4, ⟨1, 0⟩), (3, ⟨1, 0⟩), (2, ⟨1, 0⟩)])
      .nil))⟩]

/-- Every cell of block 0 of range 0 passes. -/
theorem leftCollarRepairCells0_0_ok : leftCollarRepairCells0_0.all (cellOK ⟨400099, 1799999⟩ ⟨1, 29⟩) = true := by
  decide +kernel

/-- The certified scale range 0 of the run, `[5201287/115200000, 4401089/96000000]`. -/
def leftCollarRepair0 : Run :=
  ⟨⟨400099, 1799999⟩, ⟨1, 29⟩, ⟨5201287, 115199999⟩, ⟨4401089, 95999999⟩,
    leftCollarRepairCells0_0⟩

/-- The cells of range 0 cover it. -/
theorem leftCollarRepair0_chain : chainOK leftCollarRepair0.high leftCollarRepair0.low leftCollarRepair0.cells = true ∧
    NQ.lt leftCollarRepair0.low leftCollarRepair0.high = true := by
  decide +kernel

/-- Range 0 passes. -/
theorem leftCollarRepair0_ok : runOK leftCollarRepair0 = true := by
  simp only [runOK, Bool.and_eq_true, leftCollarRepair0_chain, and_true]
  change (leftCollarRepairCells0_0).all (cellOK ⟨400099, 1799999⟩ ⟨1, 29⟩) = true
  exact leftCollarRepairCells0_0_ok

/-- The benchmark of range 0 is at most the ramp at its cutoff. -/
theorem leftCollarRepair0_below : belowRamp leftCollarRepair0 = true := by decide +kernel

end Erdos361.Certificates.T4Generator
