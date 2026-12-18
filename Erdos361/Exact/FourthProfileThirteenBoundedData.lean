module

public import Erdos361.Exact.FourthProfileThirteenData
public import Erdos361.UpperBound.Anchors.A11.Floor

/-! # Fixed and varying quotient orders on the order-thirteen ramp -/

@[expose] public section

open Filter
open scoped Pointwise

namespace Erdos361.Reciprocal

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

/-- A frozen support at a bounded order cannot attain the row bound. -/
def FourthThirteenBounded (_D : FourthThirteenData U S P a s) : Prop :=
  ∀ {e : ℕ} [NeZero e] {y : ℝ} {Y : ℕ → ℕ} {A : Finset (ZMod e)} {b : ZMod e},
    1 / 40 ≤ a → e ≤ 63 → IsActualPeriod U S Y y → y ≤ 4 * a → (∀ᶠ n in U, e ∣ Y n) →
    (∀ᶠ n : ℕ in U, (n : ZMod e) = b ∧ rowResidues (S n) e ⌊s * n⌋₊ = A) →
    Aperiodic ((A + A) + (A + A)) → b ∉ (A + A) + (A + A) → False

/-- The corresponding order bound before fixing the support. -/
def FourthThirteenFloor (_D : FourthThirteenData U S P a s) : Prop :=
  ∀ {y : ℝ} {Y : ℕ → ℕ}, 1 / 40 ≤ a → IsActualPeriod U S Y y → y ≤ 4 * a →
  ∀ {e : ℕ → ℕ}, (∀ᶠ n : ℕ in U, 0 < e n ∧ e n ∣ Y n ∧
    (n : ZMod (e n)) ∉ (rowResidues (S n) (e n) ⌊s * n⌋₊ + rowResidues (S n) (e n) ⌊s * n⌋₊) +
      (rowResidues (S n) (e n) ⌊s * n⌋₊ + rowResidues (S n) (e n) ⌊s * n⌋₊) ∧
    Aperiodic ((rowResidues (S n) (e n) ⌊s * n⌋₊ + rowResidues (S n) (e n) ⌊s * n⌋₊) +
      (rowResidues (S n) (e n) ⌊s * n⌋₊ + rowResidues (S n) (e n) ⌊s * n⌋₊))) →
    ∀ᶠ n in U, 64 ≤ e n

end Erdos361.Reciprocal
