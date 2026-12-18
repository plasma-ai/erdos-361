module

public import Erdos361.UpperBound.Rows.T7.Caps

/-! # The large-order rank input to the row 22 ramp cap -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Row22

open Shared

/-- The ramp bound for a saturated half-core of odd order at least seventeen. -/
def RampRankCap : Prop :=
  ∀ (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a s C₀ a₀ : ℝ)
    (e : ℕ) (b : ZMod e) (C : Finset (ZMod e)) (θ : ℕ → ℝ),
    StandingProfile U S P a → (∀ᶠ n in U, 420 ∣ n ∧ ¬ 11 ∣ n) → 91 / 240 ≤ s → s ≤ 27 / 70 →
    ((C₀, a₀) ∈ T7.rampCells ∨ (C₀ = 5 / 12 ∧ a₀ = 0)) → a₀ ≤ a →
    Odd e → 17 ≤ e → b ≠ 0 → (0 : ZMod e) ∈ C → 2 * C.card + 1 = e → b ∉ C + C →
    Tendsto (fun n => θ n / n) U (𝓝 0) → (∀ᶠ n : ℕ in U, (n : ZMod e) = b) →
    (∀ᶠ n in U, ∀ z : ℕ, (z : ZMod e) ∈ C → C₀ * n + θ n ≤ z → z ∈ S n) →
    P s ≤ (4 * s - 3 / 5) / 11

end Erdos361.Row22
