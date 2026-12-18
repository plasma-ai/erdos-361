module

public import Erdos361.UpperBound.Anchors.A15.DoubledOrdinary
public import Erdos361.UpperBound.Anchors.A15.DoubledEleven

/-! # Remaining exceptional doubled quotients at the geometric anchor -/

@[expose] public section

open Filter
open scoped Pointwise

namespace Erdos361.A15

/-- The physical prefix cap on the five exceptional orders remaining after
closing orders nine and eleven. -/
def ResidualDoubledTailCap : Prop :=
  ∀ (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a : ℝ),
    StandingProfile U S P a → (∀ᶠ n : ℕ in U, 420 ∣ n) → 27 / 1000 ≤ a →
    ∀ (d : ℕ) (L : Finset (ZMod d)) (b : ZMod d), d ∈ ([13, 17, 19, 25, 27] : List ℕ) →
      0 ∈ L → 2 * L.card + 1 = d → b ∉ L + L → ContractedTailRanks L b →
      (∀ᶠ n : ℕ in U, (n : ZMod d) = b) → (∀ r ∈ L, ProfileTail U S (1 : ZMod d) r (1 / 2 - a)) →
      P (921 / 3080) ≤ 3 / 56

/-- Orders nine and eleven discharge their exceptional branches for every
physical profile in the class of multiples of 420. -/
theorem exceptionalDoubledTailCap_of_residualDoubledTailCap (hsmall : ResidualDoubledTailCap) :
    ExceptionalDoubledTailCap := by
  intro U S P a hP hclass ha d L b hd hL₀ hL hmiss hc hb htail
  by_cases h9 : d = 9
  · subst d
    exact profile_le_of_nine_doubled_tail hP ha L b hL₀ hL hmiss hclass hb htail
  by_cases h11 : d = 11
  · subst d
    exact profile_le_of_eleven_doubled_tail hP ha L b hL₀ hL hmiss hb htail
  have hd' : d ∈ ([13, 17, 19, 25, 27] : List ℕ) := by
    simpa [doubledExceptionalOrders, h9, h11] using hd
  exact hsmall U S P a hP hclass ha d L b hd' hL₀ hL hmiss hc hb htail

/-- The five remaining exceptional caps suffice for every bounded contracted
quotient in the doubled gate. -/
theorem smallDoubledTailCap_of_residualDoubledTailCap (hsmall : ResidualDoubledTailCap) :
    SmallDoubledTailCap :=
  smallDoubledTailCap_of_exceptionalDoubledTailCap (exceptionalDoubledTailCap_of_residualDoubledTailCap hsmall)

end Erdos361.A15
