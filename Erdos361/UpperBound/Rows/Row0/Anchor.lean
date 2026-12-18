module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.Anchors.LiteralConductorChecked

/-! # The literal-conductor input for the central Hall comparison

`LiteralConductor` is Anchor A12. Its binders and ceiling unfold to the statement of
`Erdos361.Anchors.literalConductor`, so `literalConductor_holds` is that theorem.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Row0

/-- The ceiling of the literal conductor comparison, with the smaller order-24 value. It is the
real cast of a rational ceiling, as in the anchor's own statement. -/
noncomputable def literalCeiling (e : ℕ) : ℝ := ((if e = 24 then 1 / 8 else 7 / 30 : ℚ) : ℝ)

/-- Anchor A12: a tail of multiples of `e` from the literal ceiling, up to a sublinear error,
forces mass at most `1/30` through `7/30` on multiples of `420`. -/
def LiteralConductor : Prop :=
  ∀ {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a δ : ℝ} {e : ℕ},
    StandingProfile U S P a → (∀ᶠ n in U, 420 ∣ n) →
    e ∈ ({16, 18, 24, 25, 27} : Finset ℕ) → δ ≤ literalCeiling e →
    ∀ {θ : ℕ → ℝ}, Tendsto (fun n => θ n / n) U (𝓝 0) →
    (∀ᶠ n in U, ∀ z : ℕ, e ∣ z → δ * n + θ n ≤ z → z ∈ S n) →
    P (7 / 30) ≤ 1 / 30

/-- Anchor A12 holds: it is the certified literal conductor bound. -/
theorem literalConductor_holds : LiteralConductor := @Anchors.literalConductor

end Erdos361.Row0
