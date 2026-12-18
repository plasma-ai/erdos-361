module

public import Erdos361.Certificates.T4Generator.Ledger

/-! # Row 19 ledger run `First2Refine4` at cutoff 1009/4500 and benchmark 2227/66000

Generated certificate data. -/

@[expose] public section

namespace Erdos361.Certificates.T4Generator

/-- Cells 0 through 0 of range 0. -/
def first2Refine4Cells0_0 : List Cell := [
  ⟨⟨7063, 143999⟩, ⟨71639, 1439999⟩, 4,
    [⟨.block, [1, 0], ⟨[1, 0, 0, 0], [], ⟨71639, 5759999⟩⟩⟩,
     ⟨.prefixCap, [3], ⟨[0, 0, 0, 1], [], ⟨1009, 287999⟩⟩⟩,
     ⟨.prefixCap, [2], ⟨[0, 0, 1, 1], [], ⟨1027, 83999⟩⟩⟩,
     ⟨.block, [2, 1], ⟨[0, 1, 1, 0], [], ⟨71639, 3959999⟩⟩⟩],
    .split [4, 5, 1, 0] ⟨1217863, 11699999⟩
    (.split [0, 0, 5, 5] ⟨5229647, 93599999⟩
     (.leaf [(0, ⟨1, 4⟩), (4, ⟨1, 4⟩), (1, ⟨1, 4⟩), (5, ⟨4, 24⟩)])
     (.cons [⟨71639, 1439999⟩, ⟨71639, 1439999⟩, ⟨71639, 6119999⟩, ⟨1009, 611999⟩]
       (.leaf [(0, ⟨1, 0⟩), (8, ⟨1, 0⟩), (3, ⟨1, 0⟩)])
       (.cons [⟨71639, 1439999⟩, ⟨71639, 1439999⟩, ⟨71639, 6239999⟩, ⟨1009, 467999⟩]
       (.leaf [(0, ⟨1, 0⟩), (8, ⟨1, 0⟩), (3, ⟨1, 0⟩)])
       (.cons [⟨71639, 1439999⟩, ⟨71639, 1439999⟩, ⟨71639, 6479999⟩, ⟨1009, 323999⟩]
       (.leaf [(0, ⟨1, 0⟩), (8, ⟨1, 0⟩), (3, ⟨1, 0⟩)])
       (.cons [⟨71639, 1439999⟩, ⟨71639, 1439999⟩, ⟨71639, 8159999⟩, ⟨1009, 305999⟩]
       (.leaf [(0, ⟨1, 4⟩), (4, ⟨1, 4⟩), (8, ⟨1, 0⟩), (7, ⟨4, 4⟩)])
       (.cons [⟨71639, 1439999⟩, ⟨71639, 1439999⟩, ⟨71639, 9359999⟩, ⟨1009, 233999⟩]
       (.leaf [(0, ⟨1, 4⟩), (4, ⟨1, 4⟩), (1, ⟨1, 0⟩), (7, ⟨4, 4⟩)])
       .nil))))))
    (.cons [⟨71639, 5183999⟩, ⟨71639, 25919999⟩, ⟨71639, 25919999⟩, ⟨1009, 647999⟩]
      (.leaf [(0, ⟨1, 0⟩), (5, ⟨1, 0⟩), (6, ⟨1, 0⟩), (7, ⟨1, 0⟩)])
      (.cons [⟨71639, 5279999⟩, ⟨71639, 7919999⟩, ⟨71639, 7919999⟩, ⟨1009, 197999⟩]
      (.leaf [(0, ⟨1, 0⟩), (5, ⟨1, 0⟩), (2, ⟨1, 0⟩)])
      (.cons [⟨71639, 6119999⟩, ⟨71639, 6119999⟩, ⟨71639, 6119999⟩, ⟨1009, 152999⟩]
      (.leaf [(4, ⟨1, 0⟩), (3, ⟨1, 0⟩), (1, ⟨1, 0⟩)])
      .nil)))⟩]

/-- Every cell of block 0 of range 0 passes. -/
theorem first2Refine4Cells0_0_ok : first2Refine4Cells0_0.all (cellOK ⟨1009, 4499⟩ ⟨2227, 65999⟩) = true := by
  decide +kernel

/-- The certified scale range 0 of the run, `[7063/144000, 71639/1440000]`. -/
def first2Refine40 : Run :=
  ⟨⟨1009, 4499⟩, ⟨2227, 65999⟩, ⟨7063, 143999⟩, ⟨71639, 1439999⟩,
    first2Refine4Cells0_0⟩

/-- The cells of range 0 cover it. -/
theorem first2Refine40_chain : chainOK first2Refine40.high first2Refine40.low first2Refine40.cells = true ∧
    NQ.lt first2Refine40.low first2Refine40.high = true := by
  decide +kernel

/-- Range 0 passes. -/
theorem first2Refine40_ok : runOK first2Refine40 = true := by
  simp only [runOK, Bool.and_eq_true, first2Refine40_chain, and_true]
  change (first2Refine4Cells0_0).all (cellOK ⟨1009, 4499⟩ ⟨2227, 65999⟩) = true
  exact first2Refine4Cells0_0_ok

/-- The benchmark of range 0 is at most the ramp at its cutoff. -/
theorem first2Refine40_below : belowRamp first2Refine40 = true := by decide +kernel

end Erdos361.Certificates.T4Generator
