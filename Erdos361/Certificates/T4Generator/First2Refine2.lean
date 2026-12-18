module

public import Erdos361.Certificates.T4Generator.Ledger

/-! # Row 19 ledger run `First2Refine2` at cutoff 1009/4500 and benchmark 2227/66000

Generated certificate data. -/

@[expose] public section

namespace Erdos361.Certificates.T4Generator

/-- Cells 0 through 0 of range 0. -/
def first2Refine2Cells0_0 : List Cell := [
  ⟨⟨13117, 287999⟩, ⟨11099, 239999⟩, 4,
    [⟨.block, [1, 0], ⟨[1, 0, 0, 0], [], ⟨11099, 959999⟩⟩⟩,
     ⟨.prefixCap, [3], ⟨[0, 0, 0, 1], [], ⟨1009, 191999⟩⟩⟩,
     ⟨.block, [2, 1], ⟨[0, 1, 1, 0], [], ⟨1009, 59999⟩⟩⟩],
    .leaf [(0, ⟨1, 0⟩), (2, ⟨1, 0⟩), (1, ⟨1, 0⟩)]⟩]

/-- Every cell of block 0 of range 0 passes. -/
theorem first2Refine2Cells0_0_ok : first2Refine2Cells0_0.all (cellOK ⟨1009, 4499⟩ ⟨2227, 65999⟩) = true := by
  decide +kernel

/-- The certified scale range 0 of the run, `[13117/288000, 11099/240000]`. -/
def first2Refine20 : Run :=
  ⟨⟨1009, 4499⟩, ⟨2227, 65999⟩, ⟨13117, 287999⟩, ⟨11099, 239999⟩,
    first2Refine2Cells0_0⟩

/-- The cells of range 0 cover it. -/
theorem first2Refine20_chain : chainOK first2Refine20.high first2Refine20.low first2Refine20.cells = true ∧
    NQ.lt first2Refine20.low first2Refine20.high = true := by
  decide +kernel

/-- Range 0 passes. -/
theorem first2Refine20_ok : runOK first2Refine20 = true := by
  simp only [runOK, Bool.and_eq_true, first2Refine20_chain, and_true]
  change (first2Refine2Cells0_0).all (cellOK ⟨1009, 4499⟩ ⟨2227, 65999⟩) = true
  exact first2Refine2Cells0_0_ok

/-- The benchmark of range 0 is at most the ramp at its cutoff. -/
theorem first2Refine20_below : belowRamp first2Refine20 = true := by decide +kernel

end Erdos361.Certificates.T4Generator
