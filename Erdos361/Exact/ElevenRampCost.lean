module

public import Erdos361.Exact.ElevenRampDefs

/-!
# The cost of a partition of ten

Remove the fixed terms in order and update the excess in their
classes. Two active terms remain available for adjustment.
-/

@[expose] public section

namespace Erdos361.Reciprocal

def elevenCost (i j : ℕ) : List ℕ → (ℕ → ℤ) → ℤ
  | [], e => 2 + (if i = j then 1 else 0) - e i - e j
  | l :: L, e => 1 - e l + elevenCost i j L (fun u => e u - if u = l then 1 else 0)

/-- Each eligible partition has positive cost. Only the boundary
class can run out of terms. -/
def ElevenFeasible (m : ℕ) (e : ℕ → ℤ) : Prop :=
  ∀ (i j : ℕ) (L : List ℕ), 1 ≤ i → i < m → 1 ≤ j → j < m →
    (∀ u ∈ L, 1 ≤ u ∧ u ≤ m) → L.length ≤ 8 → L.sum + i + j = 10 →
    (L.count m : ℤ) ≤ e m → 0 < elevenCost i j L e

end Erdos361.Reciprocal
