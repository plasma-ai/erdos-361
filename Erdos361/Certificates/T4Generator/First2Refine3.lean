module

public import Erdos361.Certificates.T4Generator.Ledger

/-! # Row 19 ledger run `First2Refine3` at cutoff 4027/18000 and benchmark 1109/33000

Generated certificate data. -/

@[expose] public section

namespace Erdos361.Certificates.T4Generator

/-- Cells 0 through 0 of range 0. -/
def first2Refine3Cells0_0 : List Cell := [
  ⟨⟨7063, 143999⟩, ⟨71639, 1439999⟩, 4,
    [⟨.block, [1, 0], ⟨[1, 0, 0, 0], [], ⟨71639, 5759999⟩⟩⟩,
     ⟨.block, [1, 1], ⟨[0, 1, 0, 0], [], ⟨71639, 7919999⟩⟩⟩,
     ⟨.prefixCap, [2], ⟨[0, 0, 1, 1], [], ⟨29, 2399⟩⟩⟩],
    .leaf [(0, ⟨1, 0⟩), (1, ⟨1, 0⟩), (2, ⟨1, 0⟩)]⟩]

/-- Every cell of block 0 of range 0 passes. -/
theorem first2Refine3Cells0_0_ok : first2Refine3Cells0_0.all (cellOK ⟨4027, 17999⟩ ⟨1109, 32999⟩) = true := by
  decide +kernel

/-- The certified scale range 0 of the run, `[7063/144000, 71639/1440000]`. -/
def first2Refine30 : Run :=
  ⟨⟨4027, 17999⟩, ⟨1109, 32999⟩, ⟨7063, 143999⟩, ⟨71639, 1439999⟩,
    first2Refine3Cells0_0⟩

/-- The cells of range 0 cover it. -/
theorem first2Refine30_chain : chainOK first2Refine30.high first2Refine30.low first2Refine30.cells = true ∧
    NQ.lt first2Refine30.low first2Refine30.high = true := by
  decide +kernel

/-- Range 0 passes. -/
theorem first2Refine30_ok : runOK first2Refine30 = true := by
  simp only [runOK, Bool.and_eq_true, first2Refine30_chain, and_true]
  change (first2Refine3Cells0_0).all (cellOK ⟨4027, 17999⟩ ⟨1109, 32999⟩) = true
  exact first2Refine3Cells0_0_ok

/-- The benchmark of range 0 is at most the ramp at its cutoff. -/
theorem first2Refine30_below : belowRamp first2Refine30 = true := by decide +kernel

end Erdos361.Certificates.T4Generator
