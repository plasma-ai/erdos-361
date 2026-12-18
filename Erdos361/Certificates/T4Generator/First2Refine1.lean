module

public import Erdos361.Certificates.T4Generator.Ledger

/-! # Row 19 ledger run `First2Refine1` at cutoff 4027/18000 and benchmark 1109/33000

Generated certificate data. -/

@[expose] public section

namespace Erdos361.Certificates.T4Generator

/-- Cells 0 through 0 of range 0. -/
def first2Refine1Cells0_0 : List Cell := [
  ⟨⟨13117, 287999⟩, ⟨11099, 239999⟩, 4,
    [⟨.block, [1, 0], ⟨[1, 0, 0, 0], [], ⟨11099, 959999⟩⟩⟩,
     ⟨.prefixCap, [3], ⟨[0, 0, 0, 1], [], ⟨997, 191999⟩⟩⟩,
     ⟨.block, [2, 1], ⟨[0, 1, 1, 0], [], ⟨1009, 59999⟩⟩⟩],
    .leaf [(0, ⟨1, 0⟩), (2, ⟨1, 0⟩), (1, ⟨1, 0⟩)]⟩]

/-- Every cell of block 0 of range 0 passes. -/
theorem first2Refine1Cells0_0_ok : first2Refine1Cells0_0.all (cellOK ⟨4027, 17999⟩ ⟨1109, 32999⟩) = true := by
  decide +kernel

/-- The certified scale range 0 of the run, `[13117/288000, 11099/240000]`. -/
def first2Refine10 : Run :=
  ⟨⟨4027, 17999⟩, ⟨1109, 32999⟩, ⟨13117, 287999⟩, ⟨11099, 239999⟩,
    first2Refine1Cells0_0⟩

/-- The cells of range 0 cover it. -/
theorem first2Refine10_chain : chainOK first2Refine10.high first2Refine10.low first2Refine10.cells = true ∧
    NQ.lt first2Refine10.low first2Refine10.high = true := by
  decide +kernel

/-- Range 0 passes. -/
theorem first2Refine10_ok : runOK first2Refine10 = true := by
  simp only [runOK, Bool.and_eq_true, first2Refine10_chain, and_true]
  change (first2Refine1Cells0_0).all (cellOK ⟨4027, 17999⟩ ⟨1109, 32999⟩) = true
  exact first2Refine1Cells0_0_ok

/-- The benchmark of range 0 is at most the ramp at its cutoff. -/
theorem first2Refine10_below : belowRamp first2Refine10 = true := by decide +kernel

end Erdos361.Certificates.T4Generator
