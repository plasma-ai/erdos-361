module

public import Erdos361.UpperBound.Anchors.LiteralConductor
import Erdos361.Certificates.LiteralConductor.Cover

/-! # The certified A12 conductor bounds -/

@[expose] public section

open Filter Topology

namespace Erdos361.Anchors

open Certificates.LiteralConductor

/-- **A12.** A zero-label tail at the literal ceiling forces mass at most `1/30`
through `7/30` on multiples of `420`. -/
theorem literalConductor_of_labelTail {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} {e : ℕ} (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (he : e ∈ ({16, 18, 24, 25, 27} : Finset ℕ)) (htail : LabelTail U S e 0 (literalCeiling e)) :
    P (7 / 30) ≤ 1 / 30 :=
  literalConductor_of_labelTail_of_finite literalConductorFinite hP h420 he htail

/-- The same conductor tail bounds every cutoff using the unit shell width. -/
theorem literalConductor_le_max {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} {e : ℕ} (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (he : e ∈ ({16, 18, 24, 25, 27} : Finset ℕ)) (htail : LabelTail U S e 0 (literalCeiling e)) :
    P s ≤ max (1 / 30) (s - 1 / 5) :=
  literalConductor_le_max_of_finite literalConductorFinite hP h420 he htail

/-- The literal ceiling includes a tail starting exactly at the boundary, up to
a sublinear error. -/
theorem literalConductor {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a δ : ℝ} {e : ℕ} (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (he : e ∈ ({16, 18, 24, 25, 27} : Finset ℕ)) (hδ : δ ≤ literalCeiling e)
    {θ : ℕ → ℝ} (hθ : Tendsto (fun n => θ n / n) U (𝓝 0))
    (htail : ∀ᶠ n in U, ∀ z : ℕ, e ∣ z → δ * n + θ n ≤ z → z ∈ S n) :
    P (7 / 30) ≤ 1 / 30 :=
  literalConductor_of_finite literalConductorFinite hP h420 he hδ hθ htail

end Erdos361.Anchors
