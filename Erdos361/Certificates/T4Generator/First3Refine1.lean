module

public import Erdos361.Certificates.T4Generator.Ledger

/-! # Row 19 ledger run `First3Refine1` at cutoff 55691/247500 and benchmark 559/16500

Generated certificate data. -/

@[expose] public section

namespace Erdos361.Certificates.T4Generator

/-- Cells 0 through 0 of range 0. -/
def first3Refine1Cells0_0 : List Cell := [
  ⟨⟨18629, 399999⟩, ⟨1248143, 26399999⟩, 4,
    [⟨.block, [1, 0], ⟨[1, 0, 0, 0], [], ⟨1248143, 105599999⟩⟩⟩,
     ⟨.prefixCap, [3], ⟨[0, 0, 0, 1], [], ⟨383369, 79199999⟩⟩⟩,
     ⟨.block, [2, 1], ⟨[0, 1, 1, 0], [], ⟨1248143, 72599999⟩⟩⟩],
    .leaf [(0, ⟨1, 0⟩), (2, ⟨1, 0⟩), (1, ⟨1, 0⟩)]⟩]

/-- Every cell of block 0 of range 0 passes. -/
theorem first3Refine1Cells0_0_ok : first3Refine1Cells0_0.all (cellOK ⟨55691, 247499⟩ ⟨559, 16499⟩) = true := by
  decide +kernel

/-- The certified scale range 0 of the run, `[18629/400000, 1248143/26400000]`. -/
def first3Refine10 : Run :=
  ⟨⟨55691, 247499⟩, ⟨559, 16499⟩, ⟨18629, 399999⟩, ⟨1248143, 26399999⟩,
    first3Refine1Cells0_0⟩

/-- The cells of range 0 cover it. -/
theorem first3Refine10_chain : chainOK first3Refine10.high first3Refine10.low first3Refine10.cells = true ∧
    NQ.lt first3Refine10.low first3Refine10.high = true := by
  decide +kernel

/-- Range 0 passes. -/
theorem first3Refine10_ok : runOK first3Refine10 = true := by
  simp only [runOK, Bool.and_eq_true, first3Refine10_chain, and_true]
  change (first3Refine1Cells0_0).all (cellOK ⟨55691, 247499⟩ ⟨559, 16499⟩) = true
  exact first3Refine1Cells0_0_ok

/-- The benchmark of range 0 is at most the ramp at its cutoff. -/
theorem first3Refine10_below : belowRamp first3Refine10 = true := by decide +kernel

end Erdos361.Certificates.T4Generator
