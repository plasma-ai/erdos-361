module

public import Erdos361.UpperBound.Rows.Row20.ShortTripledEight
import Erdos361.UpperBound.Rows.Row20.ShortTripledDeep13
import Erdos361.UpperBound.Rows.Row20.ShortTripledDeep17
import Erdos361.UpperBound.Rows.Row20.ShortTripledDeep19
import Erdos361.UpperBound.Rows.Row20.ShortTripledDeepComposite
import Erdos361.UpperBound.Rows.Row20.ShortTripledDeepPrime

/-! # The remaining actual tripled quotients for the short and joint scales -/

@[expose] public section

open Filter

namespace Erdos361.Row20.Joint

/-- Only an actual violating pair in the surviving deep order list needs a
physical comparison. -/
def RampDeepTripledGate : Prop :=
  ∀ (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a t u : ℝ) (e : ℕ),
    StandingProfile U S P a → (∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n)) →
    shortStart ≤ a → a ≤ highStart → benchmark < P anchor →
    0 ≤ t → t ≤ u → u ≤ right → 3 * (t + u) ≤ 1 + a →
    ActualShortTripledPair U S P a t u e → e ∈ rampTripledDeepOrders → e ≠ 13 → e ≠ 17 → e ≠ 19 →
      e ≠ 23 → e ≠ 29 → e ≠ 41 → False

/-- The proved orders eight, eleven, thirteen, seventeen, nineteen, twenty-three,
twenty-nine and forty-one reduce the full ramp cap to the remaining actual deep
comparisons. -/
theorem RampTripledGate.of_deep_cases (hdeep : RampDeepTripledGate) : RampTripledGate := by
  apply RampTripledGate.of_reduced
  intro U S P a t u e hP hclass ha haU hex ht htu hu hb Q he11
  rcases Q.ranks with he | ⟨he, -, -⟩ | ⟨horder, -, -⟩
  · subst e
    exact rampOrderEightGate hP hclass ha haU hex ht htu hu hb Q
  · exact (he11 he).elim
  · by_cases h13 : e = 13
    · subst e
      exact Deep13.profile_le_of_order13 Q hP (hclass.mono fun _ hn => hn.2) ha haU hb
    · by_cases h17 : e = 17
      · subst e
        exact Deep17.profile_le_of_order17 Q hP (hclass.mono fun _ hn => hn.2) ha haU hb
      · by_cases h19 : e = 19
        · subst e
          exact Deep19.profile_le_of_order19 Q hP (hclass.mono fun _ hn => hn.2) ha haU hb
        · by_cases hprime : e = 23 ∨ e = 29 ∨ e = 41
          · exact DeepPrime.profile_le_of_prime hprime Q hP (hclass.mono fun _ hn => hn.2) ha haU hb
          · obtain ⟨h23, h29, h41⟩ : e ≠ 23 ∧ e ≠ 29 ∧ e ≠ 41 := by simpa only [not_or] using hprime
            exact (hdeep U S P a t u e hP hclass ha haU hex ht htu hu hb Q horder h13 h17 h19 h23 h29 h41).elim

/-- The composite orders close the remaining actual deep comparisons. -/
theorem rampDeepTripledGate : RampDeepTripledGate := by
  intro U S P a t u e hP hclass ha haU hex ht htu hu hb Q horder h13 h17 h19 h23 h29 h41
  have he : e ∈ DeepPrime.compositeOrders := by
    simp only [rampTripledDeepOrders, Finset.mem_insert, Finset.mem_singleton] at horder
    simp only [DeepPrime.compositeOrders, List.mem_cons, List.not_mem_nil, or_false]
    omega
  exact (DeepPrime.profile_le_of_composite he Q hP hclass ha haU hb).not_gt hex

/-- The full ramp tripled cap. -/
theorem rampTripledGate : RampTripledGate :=
  RampTripledGate.of_deep_cases rampDeepTripledGate

end Erdos361.Row20.Joint
