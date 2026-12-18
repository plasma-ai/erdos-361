module

public import Erdos361.UpperBound.Rows.Row16.R40OrderSeven

/-! # Uniform fourth and fifth pure rates at the actual integer cutoffs -/

@[expose] public section

open Filter

namespace Erdos361.Row16

open Shared

/-- Every budgeted fourth or fifth pure window at a sufficiently large target has
the required rate along an excessive profile. The cutoff can vary with the target. -/
theorem r40_four_five_uniform_cap_of_excess {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 60 ∣ n ∧ 0 < leastPositive (S n))
    (hlo : 31 / 120 ≤ s) (hhi : s ≤ 8 / 29) (hexcess : (2 * s - 1 / 6) / 7 < P s) :
    ∀ᶠ n in U, ∀ h T : ℕ, h = 4 ∨ h = 5 → h * T + 1 ≤ n + leastPositive (S n) →
      ((rowResidues (S n) (leastPositive (S n)) T).card : ℝ) ≤
        pureRate h * (leastPositive (S n) : ℝ) := by
  classical
  have uniform (h : ℕ) (hh : h = 4 ∨ h = 5) : ∀ᶠ n in U,
      ∀ T : ℕ, h * T + 1 ≤ n + leastPositive (S n) →
        ((rowResidues (S n) (leastPositive (S n)) T).card : ℝ) ≤
          pureRate h * (leastPositive (S n) : ℝ) := by
    let Bad n T := h * T + 1 ≤ n + leastPositive (S n) ∧ pureRate h * (leastPositive (S n) : ℝ) <
      (rowResidues (S n) (leastPositive (S n)) T).card
    rcases U.em (fun n => ∀ T : ℕ, h * T + 1 ≤ n + leastPositive (S n) →
        ((rowResidues (S n) (leastPositive (S n)) T).card : ℝ) ≤
          pureRate h * (leastPositive (S n) : ℝ)) with hgood | hbad
    · exact hgood
    have hchoose : ∀ᶠ n in U, ∃ T, Bad n T := hbad.mono fun n hn =>
      (not_forall.mp hn).imp fun _ hT => ⟨(not_imp.mp hT).1, lt_of_not_ge (not_imp.mp hT).2⟩
    let T (n : ℕ) := Classical.epsilon (Bad n)
    have hT : ∀ᶠ n in U, Bad n (T n) := hchoose.mono fun _ h => Classical.epsilon_spec h
    have hcap := r40_four_five_cap_of_excess (T := T) hP hS hlo hhi hh hexcess (hT.mono fun _ hn => hn.1)
    obtain ⟨_, hc, hbad⟩ := (hcap.and hT).exists
    exact (hbad.2.not_ge hc).elim
  filter_upwards [uniform 4 (Or.inl rfl), uniform 5 (Or.inr rfl)] with n h₄ h₅ h T hh hb
  rcases hh with rfl | rfl
  · exact h₄ T hb
  · exact h₅ T hb

end Erdos361.Row16
