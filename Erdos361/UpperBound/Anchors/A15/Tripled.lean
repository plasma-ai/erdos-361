module

public import Erdos361.UpperBound.Anchors.A15.Statement
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic

/-! # Actual quotients for the deep tripled gate -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.A15

/-- The third power of the sum of two projected input supports. -/
def tripled {e : ℕ} (X Y : Finset (ZMod e)) : Finset (ZMod e) :=
  (X + Y) + (X + Y) + (X + Y)

/-- The quotient word omits the target, is aperiodic, and pulls back to the actual
word. In particular the quotient is determined by the stabilizer of the word. -/
def ActualTripledQuotient (S : AddSubmonoid ℕ) (n x e T U : ℕ) : Prop :=
  let X := rowResidues S x T
  let Y := rowResidues S x U
  let Q := tripled (X.image (ZMod.cast : ZMod x → ZMod e))
    (Y.image (ZMod.cast : ZMod x → ZMod e))
  0 < e ∧ e ∣ x ∧ (n : ZMod e) ∉ Q ∧ Aperiodic Q ∧
    ∀ r : ZMod x, r ∈ tripled X Y ↔ (r.cast : ZMod e) ∈ Q

/-- The deep, non-4620-dividing branch of the all-420 tripled gate. It uses the
actual quotient after the finite cutoffs have been trimmed to the word budget.
The physical score is still taken at `921/3080`, even when an input reaches `3/10`. -/
def DeepTripledGate : Prop :=
  ∀ (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a t u : ℝ)
    (T V : ℕ → ℕ) (e : ℕ),
    StandingProfile U S P a → (∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n)) →
    3 / 56 < P (921 / 3080) →
    414127999 / 32541250000 ≤ a → a ≤ (1 - 3 * (921 / 3080)) / 2 →
    0 ≤ t → t ≤ u → u ≤ 3 / 10 → 3 * (t + u) ≤ 1 + a →
    Tendsto (fun n => (T n : ℝ) / n) U (𝓝 t) → Tendsto (fun n => (V n : ℝ) / n) U (𝓝 u) →
    (∀ᶠ n in U, T n ≤ V n ∧ 3 * (T n + V n) + 1 ≤ n + leastPositive (S n) ∧
      ActualTripledQuotient (S n) n (leastPositive (S n)) e (T n) (V n)) →
    (¬ e ∣ 4620) → windowMass P a t + windowMass P a u ≤ (179 / 500) * a

end Erdos361.A15
