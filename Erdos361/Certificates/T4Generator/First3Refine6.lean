module

public import Erdos361.Certificates.T4Generator.Ledger

/-! # Row 19 ledger run `First3Refine6` at cutoff 18629/82500 and benchmark 30941/907500

Generated certificate data. -/

@[expose] public section

namespace Erdos361.Certificates.T4Generator

/-- Cells 0 through 0 of range 0. -/
def first3Refine6Cells0_0 : List Cell := [
  ⟨⟨1322659, 26399999⟩, ⟨55887, 1099999⟩, 4,
    [⟨.block, [1, 0], ⟨[1, 0, 0, 0], [], ⟨55887, 4399999⟩⟩⟩,
     ⟨.prefixCap, [3], ⟨[0, 0, 0, 1], [], ⟨437341, 131999999⟩⟩⟩,
     ⟨.prefixCap, [2], ⟨[0, 0, 1, 1], [], ⟨557981, 46199999⟩⟩⟩,
     ⟨.block, [2, 1], ⟨[0, 1, 1, 0], [], ⟨55887, 3024999⟩⟩⟩],
    .split [4, 5, 1, 0] ⟨73083, 687499⟩
    (.split [0, 0, 5, 5] ⟨313827, 5499999⟩
     (.leaf [(0, ⟨1, 4⟩), (4, ⟨1, 4⟩), (1, ⟨1, 4⟩), (5, ⟨4, 24⟩)])
     (.cons [⟨55887, 1099999⟩, ⟨55887, 1099999⟩, ⟨55887, 4674999⟩, ⟨55887, 37399999⟩]
       (.leaf [(0, ⟨1, 0⟩), (8, ⟨1, 0⟩), (3, ⟨1, 0⟩)])
       (.cons [⟨55887, 1099999⟩, ⟨55887, 1099999⟩, ⟨12897, 1099999⟩, ⟨4299, 2199999⟩]
       (.leaf [(0, ⟨1, 0⟩), (8, ⟨1, 0⟩), (3, ⟨1, 0⟩)])
       (.cons [⟨55887, 1099999⟩, ⟨55887, 1099999⟩, ⟨18629, 1649999⟩, ⟨18629, 6599999⟩]
       (.leaf [(0, ⟨1, 0⟩), (8, ⟨1, 0⟩), (3, ⟨1, 0⟩)])
       (.cons [⟨55887, 1099999⟩, ⟨55887, 1099999⟩, ⟨167661, 18699999⟩, ⟨55887, 18699999⟩]
       (.leaf [(0, ⟨1, 4⟩), (4, ⟨1, 4⟩), (8, ⟨1, 0⟩), (7, ⟨4, 4⟩)])
       (.cons [⟨55887, 1099999⟩, ⟨55887, 1099999⟩, ⟨4299, 549999⟩, ⟨4299, 1099999⟩]
       (.leaf [(0, ⟨1, 4⟩), (4, ⟨1, 4⟩), (1, ⟨1, 0⟩), (7, ⟨4, 4⟩)])
       .nil))))))
    (.cons [⟨18629, 1319999⟩, ⟨18629, 6599999⟩, ⟨18629, 6599999⟩, ⟨18629, 13199999⟩]
      (.leaf [(0, ⟨1, 0⟩), (5, ⟨1, 0⟩), (6, ⟨1, 0⟩), (7, ⟨1, 0⟩)])
      (.cons [⟨167661, 12099999⟩, ⟨55887, 6049999⟩, ⟨55887, 6049999⟩, ⟨55887, 12099999⟩]
      (.leaf [(0, ⟨1, 0⟩), (5, ⟨1, 0⟩), (2, ⟨1, 0⟩)])
      (.cons [⟨55887, 4674999⟩, ⟨55887, 4674999⟩, ⟨55887, 4674999⟩, ⟨55887, 9349999⟩]
      (.leaf [(4, ⟨1, 0⟩), (3, ⟨1, 0⟩), (1, ⟨1, 0⟩)])
      .nil)))⟩]

/-- Every cell of block 0 of range 0 passes. -/
theorem first3Refine6Cells0_0_ok : first3Refine6Cells0_0.all (cellOK ⟨18629, 82499⟩ ⟨30941, 907499⟩) = true := by
  decide +kernel

/-- The certified scale range 0 of the run, `[1322659/26400000, 55887/1100000]`. -/
def first3Refine60 : Run :=
  ⟨⟨18629, 82499⟩, ⟨30941, 907499⟩, ⟨1322659, 26399999⟩, ⟨55887, 1099999⟩,
    first3Refine6Cells0_0⟩

/-- The cells of range 0 cover it. -/
theorem first3Refine60_chain : chainOK first3Refine60.high first3Refine60.low first3Refine60.cells = true ∧
    NQ.lt first3Refine60.low first3Refine60.high = true := by
  decide +kernel

/-- Range 0 passes. -/
theorem first3Refine60_ok : runOK first3Refine60 = true := by
  simp only [runOK, Bool.and_eq_true, first3Refine60_chain, and_true]
  change (first3Refine6Cells0_0).all (cellOK ⟨18629, 82499⟩ ⟨30941, 907499⟩) = true
  exact first3Refine6Cells0_0_ok

/-- The benchmark of range 0 is at most the ramp at its cutoff. -/
theorem first3Refine60_below : belowRamp first3Refine60 = true := by decide +kernel

end Erdos361.Certificates.T4Generator
