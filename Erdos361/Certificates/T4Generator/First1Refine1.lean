module

public import Erdos361.Certificates.T4Generator.Ledger

/-! # Row 19 ledger run `First1Refine1` at cutoff 801899/3600000 and benchmark 20009/600000

Generated certificate data. -/

@[expose] public section

namespace Erdos361.Certificates.T4Generator

/-- Cells 0 through 0 of range 0. -/
def first1Refine1Cells0_0 : List Cell := [
  ⟨⟨2009, 44999⟩, ⟨26117, 575999⟩, 4,
    [⟨.block, [1, 0], ⟨[1, 0, 0, 0], [], ⟨26117, 2303999⟩⟩⟩,
     ⟨.prefixCap, [3], ⟨[0, 0, 0, 1], [], ⟨159019, 28799999⟩⟩⟩,
     ⟨.block, [2, 1], ⟨[0, 1, 1, 0], [], ⟨26117, 1583999⟩⟩⟩],
    .leaf [(0, ⟨1, 0⟩), (2, ⟨1, 0⟩), (1, ⟨1, 0⟩)]⟩]

/-- Every cell of block 0 of range 0 passes. -/
theorem first1Refine1Cells0_0_ok : first1Refine1Cells0_0.all (cellOK ⟨801899, 3599999⟩ ⟨20009, 599999⟩) = true := by
  decide +kernel

/-- The certified scale range 0 of the run, `[2009/45000, 26117/576000]`. -/
def first1Refine10 : Run :=
  ⟨⟨801899, 3599999⟩, ⟨20009, 599999⟩, ⟨2009, 44999⟩, ⟨26117, 575999⟩,
    first1Refine1Cells0_0⟩

/-- The cells of range 0 cover it. -/
theorem first1Refine10_chain : chainOK first1Refine10.high first1Refine10.low first1Refine10.cells = true ∧
    NQ.lt first1Refine10.low first1Refine10.high = true := by
  decide +kernel

/-- Range 0 passes. -/
theorem first1Refine10_ok : runOK first1Refine10 = true := by
  simp only [runOK, Bool.and_eq_true, first1Refine10_chain, and_true]
  change (first1Refine1Cells0_0).all (cellOK ⟨801899, 3599999⟩ ⟨20009, 599999⟩) = true
  exact first1Refine1Cells0_0_ok

/-- The benchmark of range 0 is at most the ramp at its cutoff. -/
theorem first1Refine10_below : belowRamp first1Refine10 = true := by decide +kernel

end Erdos361.Certificates.T4Generator
