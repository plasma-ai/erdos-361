module

public import Erdos361.Certificates.T4Generator.Ledger

/-! # Row 19 ledger run `First1Refine3` at cutoff 801899/3600000 and benchmark 20009/600000

Generated certificate data. -/

@[expose] public section

namespace Erdos361.Certificates.T4Generator

/-- Cells 0 through 1 of range 0. -/
def first1Refine3Cells0_0 : List Cell := [
  ⟨⟨26117, 575999⟩, ⟨263179, 5759999⟩, 4,
    [⟨.block, [1, 0], ⟨[1, 0, 0, 0], [], ⟨263179, 23039999⟩⟩⟩,
     ⟨.prefixCap, [3], ⟨[0, 0, 0, 1], [], ⟨24829, 4799999⟩⟩⟩,
     ⟨.block, [2, 1], ⟨[0, 1, 1, 0], [], ⟨263179, 15839999⟩⟩⟩],
    .leaf [(0, ⟨1, 0⟩), (2, ⟨1, 0⟩), (1, ⟨1, 0⟩)]⟩,
  ⟨⟨263179, 5759999⟩, ⟨22099, 479999⟩, 4,
    [⟨.block, [1, 0], ⟨[1, 0, 0, 0], [], ⟨22099, 1919999⟩⟩⟩,
     ⟨.prefixCap, [3], ⟨[0, 0, 0, 1], [], ⟨287903, 57599999⟩⟩⟩,
     ⟨.block, [2, 1], ⟨[0, 1, 1, 0], [], ⟨2009, 119999⟩⟩⟩],
    .leaf [(0, ⟨1, 0⟩), (2, ⟨1, 0⟩), (1, ⟨1, 0⟩)]⟩]

/-- Every cell of block 0 of range 0 passes. -/
theorem first1Refine3Cells0_0_ok : first1Refine3Cells0_0.all (cellOK ⟨801899, 3599999⟩ ⟨20009, 599999⟩) = true := by
  decide +kernel

/-- The certified scale range 0 of the run, `[26117/576000, 22099/480000]`. -/
def first1Refine30 : Run :=
  ⟨⟨801899, 3599999⟩, ⟨20009, 599999⟩, ⟨26117, 575999⟩, ⟨22099, 479999⟩,
    first1Refine3Cells0_0⟩

/-- The cells of range 0 cover it. -/
theorem first1Refine30_chain : chainOK first1Refine30.high first1Refine30.low first1Refine30.cells = true ∧
    NQ.lt first1Refine30.low first1Refine30.high = true := by
  decide +kernel

/-- Range 0 passes. -/
theorem first1Refine30_ok : runOK first1Refine30 = true := by
  simp only [runOK, Bool.and_eq_true, first1Refine30_chain, and_true]
  change (first1Refine3Cells0_0).all (cellOK ⟨801899, 3599999⟩ ⟨20009, 599999⟩) = true
  exact first1Refine3Cells0_0_ok

/-- The benchmark of range 0 is at most the ramp at its cutoff. -/
theorem first1Refine30_below : belowRamp first1Refine30 = true := by decide +kernel

end Erdos361.Certificates.T4Generator
