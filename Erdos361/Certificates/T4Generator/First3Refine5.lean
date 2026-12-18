module

public import Erdos361.Certificates.T4Generator.Ledger

/-! # Row 19 ledger run `First3Refine5` at cutoff 55691/247500 and benchmark 559/16500

Generated certificate data. -/

@[expose] public section

namespace Erdos361.Certificates.T4Generator

/-- Cells 0 through 0 of range 0. -/
def first3Refine5Cells0_0 : List Cell := [
  ⟨⟨1322659, 26399999⟩, ⟨55887, 1099999⟩, 4,
    [⟨.block, [1, 0], ⟨[1, 0, 0, 0], [], ⟨55887, 4399999⟩⟩⟩,
     ⟨.block, [1, 1], ⟨[0, 1, 0, 0], [], ⟨55887, 6049999⟩⟩⟩,
     ⟨.prefixCap, [2], ⟨[0, 0, 1, 1], [], ⟨1642583, 138599999⟩⟩⟩],
    .leaf [(0, ⟨1, 0⟩), (1, ⟨1, 0⟩), (2, ⟨1, 0⟩)]⟩]

/-- Every cell of block 0 of range 0 passes. -/
theorem first3Refine5Cells0_0_ok : first3Refine5Cells0_0.all (cellOK ⟨55691, 247499⟩ ⟨559, 16499⟩) = true := by
  decide +kernel

/-- The certified scale range 0 of the run, `[1322659/26400000, 55887/1100000]`. -/
def first3Refine50 : Run :=
  ⟨⟨55691, 247499⟩, ⟨559, 16499⟩, ⟨1322659, 26399999⟩, ⟨55887, 1099999⟩,
    first3Refine5Cells0_0⟩

/-- The cells of range 0 cover it. -/
theorem first3Refine50_chain : chainOK first3Refine50.high first3Refine50.low first3Refine50.cells = true ∧
    NQ.lt first3Refine50.low first3Refine50.high = true := by
  decide +kernel

/-- Range 0 passes. -/
theorem first3Refine50_ok : runOK first3Refine50 = true := by
  simp only [runOK, Bool.and_eq_true, first3Refine50_chain, and_true]
  change (first3Refine5Cells0_0).all (cellOK ⟨55691, 247499⟩ ⟨559, 16499⟩) = true
  exact first3Refine5Cells0_0_ok

/-- The benchmark of range 0 is at most the ramp at its cutoff. -/
theorem first3Refine50_below : belowRamp first3Refine50 = true := by decide +kernel

end Erdos361.Certificates.T4Generator
