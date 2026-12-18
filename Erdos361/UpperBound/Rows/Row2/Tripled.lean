module

public import Erdos361.UpperBound.Rows.Row2.Reverse
public import Erdos361.UpperBound.Rows.T6.Order50Profile

import Erdos361.UpperBound.Rows.Row2.Tripled13
import Erdos361.UpperBound.Rows.Row2.Tripled19
import Erdos361.UpperBound.Rows.Row2.TripledComposite
import Erdos361.UpperBound.Rows.Row2.TripledPrime
import Mathlib.Tactic.NormNum

/-! # The residual deep tripled gate for the fixed Row 2 cutoff -/

@[expose] public section

open Filter Topology

namespace Erdos361.Row2

open A15

/-- The possible order left after the empty cores and the physical certificates at
the prime and composite deep orders have been applied. -/
def RemainingTripledOrder (e : ℕ) : Prop := e = 8

/-- The physical cap at the remaining saturated actual quotients for Row 2. -/
def RemainingTripledCaps : Prop :=
  ∀ (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a t u : ℝ)
    (e : ℕ) (T V : ℕ → ℕ),
    StandingProfile U S P a → (∀ᶠ n in U, 4620 ∣ n ∧ 0 < leastPositive (S n)) →
    shortEnd ≤ a → a ≤ highStart → bound < P cutoff →
    0 ≤ t → t ≤ u → u ≤ cutoff → 3 * (t + u) ≤ 1 + a →
    RemainingTripledOrder e →
    Tendsto (fun n => (T n : ℝ) / n) U (𝓝 t) →
    Tendsto (fun n => (V n : ℝ) / n) U (𝓝 u) →
    Tendsto (fun n => ((rowResidues (S n) (leastPositive (S n)) (T n)).card : ℝ) / n)
      U (𝓝 (windowMass P a t)) →
    Tendsto (fun n => ((rowResidues (S n) (leastPositive (S n)) (V n)).card : ℝ) / n)
      U (𝓝 (windowMass P a u)) →
    (∀ᶠ n in U, T n ≤ V n ∧ 3 * (T n + V n) + 1 ≤ n + leastPositive (S n) ∧
      ActualTripledQuotient (S n) n (leastPositive (S n)) e (T n) (V n) ∧
      SaturatedTripledRanks (S n) (leastPositive (S n)) e (T n) (V n)) →
    windowMass P a t + windowMass P a u ≤ 179 / 500 * a

/-- Actual quotient extraction and the order-50 score suffice to restrict
the fixed-cutoff gate to its remaining quotient orders. -/
theorem tripledWindowGate_of_remaining (hrest : RemainingTripledCaps) :
    TripledWindowGate shortEnd highStart (179 / 500) := by
  intro U S P a hP hS ha hal har hex
  have hordered (t u : ℝ) (ht : 0 ≤ t) (htu : t ≤ u) (huc : u ≤ cutoff)
      (hb : 3 * (t + u) ≤ 1 + a) : windowMass P a t + windowMass P a u ≤ 179 / 500 * a := by
    by_contra! hviol
    obtain ⟨e, T, V, -, -, hT, hV, hzT, hzV, hcases⟩ :=
      exists_actualTripled_of_excess hP ha hS ht htu hb hviol
    have hQ : ∀ᶠ n : ℕ in U,
        ActualTripledQuotient (S n) n (leastPositive (S n)) e (T n) (V n) ∧
          SaturatedTripledRanks (S n) (leastPositive (S n)) e (T n) (V n) :=
      hcases.mono fun _ hn => ⟨hn.2.2.1, hn.2.2.2.1⟩
    by_cases h50 : e = 50
    · subst e
      have ha' : (Erdos361.Certificates.T6Order50.minimum : ℝ) ≤ a := by
        simpa [Erdos361.Certificates.T6Order50.minimum, shortEnd] using hal
      have hex' : 3 / 56 < P (Erdos361.Certificates.T6Order50.cutoff : ℝ) := by
        simpa [Erdos361.Certificates.T6Order50.cutoff, cutoff, bound] using hex
      exact hviol.not_ge (T6.order50_profile_cap hP hS ha' hb hT hV hzT hzV hQ hex')
    by_cases h13 : e = 13
    · subst e
      exact hviol.not_ge (order13_profile_cap hP (hS.mono fun _ hn => hn.2) hal har hb hT hV hzT hzV hQ hex)
    by_cases h19 : e = 19
    · subst e
      exact hviol.not_ge (order19_profile_cap hP (hS.mono fun _ hn => hn.2) hal har hb hT hV hzT hzV hQ hex)
    by_cases hrough : e = 17 ∨ e = 23
    · exact hviol.not_ge (rough_prime_profile_cap hrough hP (hS.mono fun _ hn => hn.2) hal har hb hT hV hzT hzV hQ hex)
    obtain ⟨h17, h23⟩ : e ≠ 17 ∧ e ≠ 23 := by simpa only [not_or] using hrough
    by_cases hprime : e = 29 ∨ e = 41 ∨ e = 47 ∨ e = 53
    · exact hviol.not_ge (prime_profile_cap hprime hP (hS.mono fun _ hn => hn.2) hal har hb hT hV hzT hzV hQ hex)
    obtain ⟨h29, h41, h47, h53⟩ : e ≠ 29 ∧ e ≠ 41 ∧ e ≠ 47 ∧ e ≠ 53 := by simpa only [not_or] using hprime
    have he : RemainingTripledOrder e := by
      obtain ⟨n, hn⟩ := hQ.exists
      rcases hn.2 with h₈ | ⟨hm, h₉, h₂₇, h₃₉, -, -⟩
      · exact h₈
      · have hcomp : e ∈ compositeOrders := by
          simp only [deepTripledOrders, compositeOrders, List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
          omega
        exact (hviol.not_ge (composite_profile_cap hcomp hP hS hal har hb hT hV hzT hzV hQ hex)).elim
    exact hviol.not_ge (hrest U S P a t u e T V hP hS hal har hex ht htu huc hb he hT hV hzT hzV
      (hcases.mono fun _ hn => ⟨hn.1, hn.2.1, hn.2.2.1, hn.2.2.2.1⟩))
  intro t u ht hu htc huc hb
  rcases le_total t u with h | h
  · exact hordered t u ht h huc hb
  · simpa only [add_comm] using hordered u t hu h htc (by simpa only [add_comm] using hb)

end Erdos361.Row2
