module

public import Erdos361.Certificates.T4Generator.Ledger

/-! # Row 19 ledger run `First1Refine5` at cutoff 801899/3600000 and benchmark 20009/600000

Generated certificate data. -/

@[expose] public section

namespace Erdos361.Certificates.T4Generator

/-- Cells 0 through 0 of range 0. -/
def first1Refine5Cells0_0 : List Cell := [
  ⟨⟨46207, 959999⟩, ⟨14063, 287999⟩, 4,
    [⟨.block, [1, 0], ⟨[1, 0, 0, 0], [], ⟨14063, 1151999⟩⟩⟩,
     ⟨.block, [1, 1], ⟨[0, 1, 0, 0], [], ⟨14063, 1583999⟩⟩⟩,
     ⟨.pure, [2, 8], ⟨[0, 0, 1, 0], [], ⟨14063, 1583999⟩⟩⟩,
     ⟨.prefixCap, [2], ⟨[0, 0, 1, 1], [], ⟨310693, 25199999⟩⟩⟩],
    .split [4, 0, 0, 2] ⟨323449, 6239999⟩
    (.leaf [(3, ⟨1, 1⟩), (1, ⟨1, 0⟩), (2, ⟨1, 1⟩), (4, ⟨1, 3⟩)])
    (.cons [⟨14063, 1055999⟩, ⟨14063, 1055999⟩, ⟨14063, 1055999⟩, ⟨54397, 19799999⟩]
      (.leaf [(0, ⟨1, 0⟩), (1, ⟨1, 0⟩), (2, ⟨1, 0⟩), (7, ⟨1, 0⟩)])
      (.cons [⟨14063, 1223999⟩, ⟨14063, 1223999⟩, ⟨14063, 1223999⟩, ⟨54397, 15299999⟩]
      (.leaf [(4, ⟨1, 0⟩), (1, ⟨1, 0⟩), (3, ⟨1, 0⟩)])
      (.cons [⟨14063, 1247999⟩, ⟨14063, 1247999⟩, ⟨14063, 1247999⟩, ⟨54397, 11699999⟩]
      (.leaf [(4, ⟨1, 0⟩), (1, ⟨1, 0⟩), (3, ⟨1, 0⟩)])
      (.cons [⟨14063, 1367999⟩, ⟨14063, 1367999⟩, ⟨14063, 1367999⟩, ⟨2863, 599999⟩]
      (.leaf [(4, ⟨1, 0⟩), (1, ⟨1, 0⟩), (3, ⟨1, 0⟩)])
      (.cons [⟨14063, 1439999⟩, ⟨14063, 1439999⟩, ⟨14063, 1439999⟩, ⟨54397, 11249999⟩]
      (.leaf [(4, ⟨1, 0⟩), (1, ⟨1, 0⟩), (3, ⟨1, 0⟩)])
      (.cons [⟨14063, 1487999⟩, ⟨14063, 1487999⟩, ⟨14063, 1487999⟩, ⟨54397, 11159999⟩]
      (.leaf [(4, ⟨1, 0⟩), (1, ⟨1, 0⟩), (3, ⟨1, 0⟩)])
      (.cons [⟨98441, 10655999⟩, ⟨98441, 10655999⟩, ⟨98441, 10655999⟩, ⟨54397, 11099999⟩]
      (.leaf [(4, ⟨1, 0⟩), (1, ⟨1, 0⟩), (3, ⟨1, 0⟩)])
      (.cons [⟨14063, 1547999⟩, ⟨14063, 1547999⟩, ⟨14063, 1547999⟩, ⟨380779, 77399999⟩]
      (.leaf [(4, ⟨1, 0⟩), (1, ⟨1, 0⟩), (3, ⟨1, 0⟩)])
      (.cons [⟨14063, 1555199⟩, ⟨14063, 1555199⟩, ⟨14063, 1555199⟩, ⟨54397, 9719999⟩]
      (.leaf [(4, ⟨1, 0⟩), (1, ⟨1, 0⟩), (3, ⟨1, 0⟩)])
      .nil)))))))))⟩]

/-- Every cell of block 0 of range 0 passes. -/
theorem first1Refine5Cells0_0_ok : first1Refine5Cells0_0.all (cellOK ⟨801899, 3599999⟩ ⟨20009, 599999⟩) = true := by
  decide +kernel

/-- The certified scale range 0 of the run, `[46207/960000, 14063/288000]`. -/
def first1Refine50 : Run :=
  ⟨⟨801899, 3599999⟩, ⟨20009, 599999⟩, ⟨46207, 959999⟩, ⟨14063, 287999⟩,
    first1Refine5Cells0_0⟩

/-- The cells of range 0 cover it. -/
theorem first1Refine50_chain : chainOK first1Refine50.high first1Refine50.low first1Refine50.cells = true ∧
    NQ.lt first1Refine50.low first1Refine50.high = true := by
  decide +kernel

/-- Range 0 passes. -/
theorem first1Refine50_ok : runOK first1Refine50 = true := by
  simp only [runOK, Bool.and_eq_true, first1Refine50_chain, and_true]
  change (first1Refine5Cells0_0).all (cellOK ⟨801899, 3599999⟩ ⟨20009, 599999⟩) = true
  exact first1Refine5Cells0_0_ok

/-- The benchmark of range 0 is at most the ramp at its cutoff. -/
theorem first1Refine50_below : belowRamp first1Refine50 = true := by decide +kernel

end Erdos361.Certificates.T4Generator
