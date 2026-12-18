module

public import Erdos361.UpperBound.Outer.Rows
public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.Anchors.A11.Floor

/-! # The finite-order floor for words with four full prefix slots

`OrderFloor` uses the minimum as padding at the cutoff `7/30` on multiples of `60060`. A fixed
quotient order `e ≤ 63` dividing the minimum, whose prefix labels have an aperiodic fourfold
sumset omitting the fixed target, caps the prefix mass at `1/30`. It is anchor A11,
`A11.orderFloor_row0`. Every omitted word with four full prefix slots therefore has stabilizer
quotient order at least `64` under excess.
-/

@[expose] public section

open Filter
open scoped Pointwise

namespace Erdos361.Row0

/-- At a fixed order `e ≤ 63` dividing the minimum, an aperiodic fourfold sumset of the prefix
labels that omits the target caps the prefix mass at `1/30`. -/
def OrderFloor : Prop :=
  ∀ {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ} {e : ℕ} [NeZero e]
    {A : Finset (ZMod e)} {b : ZMod e}, StandingProfile U S P a → (∀ᶠ n in U, 60060 ∣ n) →
    1 / 250 ≤ a → a ≤ 7 / 30 → e ≤ 63 →
    (∀ᶠ n in U, e ∣ leastPositive (S n) ∧ (n : ZMod e) = b ∧
      rowResidues (S n) e ⌊(7 / 30 : ℝ) * n⌋₊ = A) →
    Aperiodic ((A + A) + (A + A)) → b ∉ (A + A) + (A + A) → P (7 / 30) ≤ 1 / 30

/-- The finite-order floor holds by anchor A11. -/
theorem orderFloor : OrderFloor := fun hP hd ha has he hA haper hmiss =>
  A11.orderFloor_row0 hP hd ha has he hA haper hmiss

end Erdos361.Row0
