module

public import Erdos361.Certificates.T7Windows.Checker
import Mathlib.Tactic.IntervalCases

/-! # The Row 4 rank classes

Each pair gives the least scale and tail height of a rank bound. The first pair
is the tiny-scale class. The next eight are the cap cells from the window check.
-/

@[expose] public section

namespace Erdos361.Certificates.Row4Ranks

/-- The rank classes in order of least scale and tail height. -/
def rankClasses : List (NQ × NQ) := [
  (⟨0, 0⟩, ⟨21, 49⟩), (⟨1, 999⟩, ⟨87, 199⟩), (⟨1, 399⟩, ⟨7, 15⟩),
  (⟨1, 199⟩, ⟨11, 24⟩), (⟨1, 99⟩, ⟨179, 399⟩), (⟨3, 199⟩, ⟨91, 199⟩),
  (⟨1, 49⟩, ⟨23, 49⟩), (⟨1, 39⟩, ⟨37, 79⟩), (⟨3, 79⟩, ⟨37, 79⟩)]

/-- The tiny-scale pair is one of the rank classes. -/
theorem tiny_mem_rankClasses : (⟨0, 0⟩, ⟨21, 49⟩) ∈ rankClasses := by
  simp [rankClasses]

/-- Each window cap cell gives a rank class after swapping its two entries. -/
theorem capCell_mem_rankClasses {j : ℕ} (hj : j < 8) :
    ((T7Windows.Kernel.capCell j).2, (T7Windows.Kernel.capCell j).1) ∈ rankClasses := by
  interval_cases j <;> simp [rankClasses, T7Windows.Kernel.capCell]

end Erdos361.Certificates.Row4Ranks
