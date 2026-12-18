module

public import Erdos361.UpperBound.Rows.Row26.G27TerminalSix

import Erdos361.UpperBound.Rows.Row21.DoubledGate
import Mathlib.Tactic.Linarith

/-! # The terminal comparison on multiples of 420 -/

@[expose] public section

namespace Erdos361.G27

open Shared

/-- The doubled gate and the two pure-power caps cover the 420 terminal scales. -/
theorem terminal420_bound {s : ℝ} (hs₀ : 7 / 23 ≤ s) (hs₁ : s ≤ 43 / 140) :
    ScaledPrefixBound 420 s (Row21.bound s) (63 / 1000) (327 / 5000) :=
  terminal420_of_doubled hs₀ hs₁ fun _ _ _ _ hP hD ha ha' hex =>
    Row21.rightDoubledGate hP hD hs₀ hs₁ (by linarith) ha' hex

end Erdos361.G27
