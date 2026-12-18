module

public import Erdos361.Certificates.T4Generator.Ledger

/-! # Row 19 ledger run `First1Refine2` at cutoff 2009/9000 and benchmark 441899/13200000

Generated certificate data. -/

@[expose] public section

namespace Erdos361.Certificates.T4Generator

/-- Cells 0 through 0 of range 0. -/
def first1Refine2Cells0_0 : List Cell := [
  ⟨⟨2009, 44999⟩, ⟨26117, 575999⟩, 4,
    [⟨.block, [1, 0], ⟨[1, 0, 0, 0], [], ⟨26117, 2303999⟩⟩⟩,
     ⟨.prefixCap, [3], ⟨[0, 0, 0, 1], [], ⟨2009, 359999⟩⟩⟩,
     ⟨.block, [2, 1], ⟨[0, 1, 1, 0], [], ⟨26117, 1583999⟩⟩⟩],
    .leaf [(0, ⟨1, 0⟩), (2, ⟨1, 0⟩), (1, ⟨1, 0⟩)]⟩]

/-- Every cell of block 0 of range 0 passes. -/
theorem first1Refine2Cells0_0_ok : first1Refine2Cells0_0.all (cellOK ⟨2009, 8999⟩ ⟨441899, 13199999⟩) = true := by
  decide +kernel

/-- The certified scale range 0 of the run, `[2009/45000, 26117/576000]`. -/
def first1Refine20 : Run :=
  ⟨⟨2009, 8999⟩, ⟨441899, 13199999⟩, ⟨2009, 44999⟩, ⟨26117, 575999⟩,
    first1Refine2Cells0_0⟩

/-- The cells of range 0 cover it. -/
theorem first1Refine20_chain : chainOK first1Refine20.high first1Refine20.low first1Refine20.cells = true ∧
    NQ.lt first1Refine20.low first1Refine20.high = true := by
  decide +kernel

/-- Range 0 passes. -/
theorem first1Refine20_ok : runOK first1Refine20 = true := by
  simp only [runOK, Bool.and_eq_true, first1Refine20_chain, and_true]
  change (first1Refine2Cells0_0).all (cellOK ⟨2009, 8999⟩ ⟨441899, 13199999⟩) = true
  exact first1Refine2Cells0_0_ok

/-- The benchmark of range 0 is at most the ramp at its cutoff. -/
theorem first1Refine20_below : belowRamp first1Refine20 = true := by decide +kernel

end Erdos361.Certificates.T4Generator
