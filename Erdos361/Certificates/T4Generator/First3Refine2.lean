module

public import Erdos361.Certificates.T4Generator.Ledger

/-! # Row 19 ledger run `First3Refine2` at cutoff 18629/82500 and benchmark 30941/907500

Generated certificate data. -/

@[expose] public section

namespace Erdos361.Certificates.T4Generator

/-- Cells 0 through 0 of range 0. -/
def first3Refine2Cells0_0 : List Cell := [
  ⟨⟨18629, 399999⟩, ⟨1248143, 26399999⟩, 4,
    [⟨.block, [1, 0], ⟨[1, 0, 0, 0], [], ⟨1248143, 105599999⟩⟩⟩,
     ⟨.prefixCap, [3], ⟨[0, 0, 0, 1], [], ⟨130403, 26399999⟩⟩⟩,
     ⟨.block, [2, 1], ⟨[0, 1, 1, 0], [], ⟨1248143, 72599999⟩⟩⟩],
    .leaf [(0, ⟨1, 0⟩), (2, ⟨1, 0⟩), (1, ⟨1, 0⟩)]⟩]

/-- Every cell of block 0 of range 0 passes. -/
theorem first3Refine2Cells0_0_ok : first3Refine2Cells0_0.all (cellOK ⟨18629, 82499⟩ ⟨30941, 907499⟩) = true := by
  decide +kernel

/-- The certified scale range 0 of the run, `[18629/400000, 1248143/26400000]`. -/
def first3Refine20 : Run :=
  ⟨⟨18629, 82499⟩, ⟨30941, 907499⟩, ⟨18629, 399999⟩, ⟨1248143, 26399999⟩,
    first3Refine2Cells0_0⟩

/-- The cells of range 0 cover it. -/
theorem first3Refine20_chain : chainOK first3Refine20.high first3Refine20.low first3Refine20.cells = true ∧
    NQ.lt first3Refine20.low first3Refine20.high = true := by
  decide +kernel

/-- Range 0 passes. -/
theorem first3Refine20_ok : runOK first3Refine20 = true := by
  simp only [runOK, Bool.and_eq_true, first3Refine20_chain, and_true]
  change (first3Refine2Cells0_0).all (cellOK ⟨18629, 82499⟩ ⟨30941, 907499⟩) = true
  exact first3Refine2Cells0_0_ok

/-- The benchmark of range 0 is at most the ramp at its cutoff. -/
theorem first3Refine20_below : belowRamp first3Refine20 = true := by decide +kernel

end Erdos361.Certificates.T4Generator
