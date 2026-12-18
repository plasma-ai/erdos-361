module

public import Erdos361.UpperBound.Rows.Row2.TripledCore
public import Erdos361.UpperBound.Rows.Row20.ShortTripledDeep17
public import Erdos361.UpperBound.Rows.Row20.ShortTripledPrimeOrbit

import Erdos361.UpperBound.Rows.Row2.TripledPrimeWidths23
import Erdos361.UpperBound.Rows.Row2.TripledPrimeWidths29
import Erdos361.UpperBound.Rows.Row2.TripledPrimeWidths41
import Erdos361.UpperBound.Rows.Row2.TripledPrimeWidths47
import Erdos361.UpperBound.Rows.Row2.TripledPrimeWidths53
import Mathlib.Tactic.NormNum

/-! # The prime-order comparisons at the fixed Row 2 rate -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Row2

open A15 Shared Row20.TripledPrime

/-- The fixed Row 2 heights are nonnegative. -/
theorem tripledHeight_nonneg (e k : ℕ) : 0 ≤ (tripledHeight e k : ℝ) := by
  have h : 0 ≤ tripledHeight e k := by
    unfold tripledHeight
    dsimp only
    split_ifs
    · exact le_max_of_le_left (by norm_num)
    · exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (by norm_num)) (by norm_num)
  exact_mod_cast h

/-- A checked rational second complement gap below one. -/
theorem second_gap_of_decide {H : ℕ → ℚ} (h : decide (H 2 + 921 / 3080 < 1) = true) :
    (H 2 : ℝ) + Row20.anchor < 1 := by
  have h' : ((H 2 + 921 / 3080 : ℚ) : ℝ) < ((1 : ℚ) : ℝ) := Rat.cast_lt.mpr (of_decide_eq_true h)
  simpa [Row20.anchor] using h'

/-- Past the fitting threshold the fixed height is the linear shortened height. -/
private theorem height_eq {e k : ℕ} {c : ℚ} (hk : 0 < k)
    (hc : 1 / 3 + (1 / 3 - tripledFiberRate e) * (414127999 / 32541250000) = c)
    (hfit : (k : ℚ) * (2 * tripledFiberRate e - 2) ≥ 1) (hS : 921 / 3080 ≤ c) :
    tripledHeight e k = k * c := by
  have hk' : (1 : ℚ) ≤ k := by exact_mod_cast hk
  simp only [tripledHeight, hfit, ↓reduceIte, hc]
  exact max_eq_right (hS.trans (le_mul_of_one_le_left ((by norm_num : (0 : ℚ) ≤ 921 / 3080).trans hS) hk'))

/-- At orders forty-one, forty-seven and fifty-three the heights are linear from one copy. -/
private theorem linear_height_eq {e k : ℕ} {c : ℚ} (hk : 0 < k)
    (hc : 1 / 3 + (1 / 3 - tripledFiberRate e) * (414127999 / 32541250000) = c)
    (hfit : 1 ≤ 2 * tripledFiberRate e - 2) (hS : 921 / 3080 ≤ c) :
    tripledHeight e k = k * c := by
  have hk' : (1 : ℚ) ≤ k := by exact_mod_cast hk
  exact height_eq hk hc (by nlinarith only [hk', hfit]) hS

private theorem core_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ} {p : ℕ}
    [Fact p.Prime] {H : ℕ → ℚ} (hp : p ∈ T6.primeProgressionOrders) (hdeep : p ∈ deepTripledOrders)
    (hP : StandingProfile U S P a) (ha : shortEnd ≤ a) (haU : a ≤ highStart)
    (checks : WidthChecks p H) (hH : ∀ k : ℕ, 0 < k → tripledHeight p k = H k)
    (hgap : decide (H 2 + 921 / 3080 < 1) = true)
    {C : Finset (ZMod p)} {b : ZMod p} (hcard : C.card = (p + 1) / 3) (hzero : 0 ∈ C)
    (hmiss : b ∉ C + C + C) (hb : ∀ᶠ n : ℕ in U, (n : ZMod p) = b)
    (htails : ∀ k : ℕ, 0 < k → ∀ r ∈ OpenMathAgents.sumFinset (fun _ : Fin k => C),
      ProfileTail U S (1 : ZMod p) r (tripledHeight p k : ℝ)) : P cutoff ≤ bound := by
  obtain ⟨-, h₁, -, -, h₂, -⟩ := tripledHeight_bounds hdeep
  rw [hH 1 (by decide)] at h₁ h₂
  exact profile_le_of_progression_core hp hP ha haU checks
    (fun k hk => hH k hk ▸ tripledHeight_nonneg p k) h₁ h₂ (second_gap_of_decide hgap) hcard hzero hmiss hb
    (fun k hk r hr => (htails k hk r hr).transport (by rw [hH k hk]) (fun _ h => h))

/-- At the fixed Row 2 rate, the saturated actual quotients of orders 29, 41, 47
and 53 satisfy the pair cap. -/
theorem prime_profile_cap {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a t u : ℝ} {T V : ℕ → ℕ} {p : ℕ} (hp : p = 29 ∨ p = 41 ∨ p = 47 ∨ p = 53)
    (hP : StandingProfile U S P a) (hmin : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n))
    (ha : shortEnd ≤ a) (haU : a ≤ highStart) (hbudget : 3 * (t + u) ≤ 1 + a)
    (hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 t))
    (hV : Tendsto (fun n => (V n : ℝ) / n) U (𝓝 u))
    (hzT : Tendsto (fun n => ((rowResidues (S n) (leastPositive (S n)) (T n)).card : ℝ) / n)
      U (𝓝 (windowMass P a t)))
    (hzV : Tendsto (fun n => ((rowResidues (S n) (leastPositive (S n)) (V n)).card : ℝ) / n)
      U (𝓝 (windowMass P a u)))
    (hQ : ∀ᶠ n : ℕ in U, ActualTripledQuotient (S n) n (leastPositive (S n)) p (T n) (V n) ∧
      SaturatedTripledRanks (S n) (leastPositive (S n)) p (T n) (V n))
    (hex : bound < P cutoff) : windowMass P a t + windowMass P a u ≤ 179 / 500 * a := by
  have hdeep : p ∈ deepTripledOrders := by rcases hp with rfl | rfl | rfl | rfl <;> decide
  apply profile_cap_of_tripled_core (by rcases hp with rfl | rfl | rfl | rfl <;> decide) hdeep hP hmin ha haU
    hbudget hT hV hzT hzV hQ hex
  intro C b hcard hzero hmiss _ hb htails _
  rcases hp with rfl | rfl | rfl | rfl
  · have : Fact (Nat.Prime 29) := ⟨by decide⟩
    refine core_le (by decide) hdeep hP ha haU width_checks29 ?_ (by decide +kernel) hcard hzero hmiss hb htails
    intro k hk
    by_cases hk₁ : k = 1
    · subst k
      norm_num [tripledHeight, tripledFiberRate, height29]
    · have hk₂ : (2 : ℚ) ≤ k := by exact_mod_cast (by omega : 2 ≤ k)
      simp only [height29, hk₁, ↓reduceIte]
      exact height_eq hk (by norm_num [tripledFiberRate]) (by norm_num [tripledFiberRate]; linarith only [hk₂])
        (by norm_num)
  · have : Fact (Nat.Prime 41) := ⟨by decide⟩
    exact core_le (by decide) hdeep hP ha haU width_checks41
      (fun k hk => linear_height_eq hk (by norm_num [tripledFiberRate]) (by norm_num [tripledFiberRate]) (by norm_num))
      (by decide +kernel) hcard hzero hmiss hb htails
  · have : Fact (Nat.Prime 47) := ⟨by decide⟩
    exact core_le (by decide) hdeep hP ha haU Order47.width_checks
      (fun k hk => linear_height_eq hk (by norm_num [tripledFiberRate]) (by norm_num [tripledFiberRate]) (by norm_num))
      (by decide +kernel) hcard hzero hmiss hb htails
  · have : Fact (Nat.Prime 53) := ⟨by decide⟩
    exact core_le (by decide) hdeep hP ha haU Order53.width_checks
      (fun k hk => linear_height_eq hk (by norm_num [tripledFiberRate]) (by norm_num [tripledFiberRate]) (by norm_num))
      (by decide +kernel) hcard hzero hmiss hb htails

/-- Negative fixture: the fixed height at order 23 meets the second complement gap
with equality, so the rough tails are needed there. -/
theorem order23_fixed_gap_not_strict : decide (tripledHeight 23 2 + 921 / 3080 < 1) = false := by
  decide +kernel

/-- At the fixed Row 2 rate, the saturated actual quotients of orders 17 and 23
satisfy the pair cap. Their first copies use the rough tails of the budgeted pair. -/
theorem rough_prime_profile_cap {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a t u : ℝ} {T V : ℕ → ℕ} {p : ℕ} (hp : p = 17 ∨ p = 23)
    (hP : StandingProfile U S P a) (hmin : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n))
    (ha : shortEnd ≤ a) (haU : a ≤ highStart) (hbudget : 3 * (t + u) ≤ 1 + a)
    (hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 t))
    (hV : Tendsto (fun n => (V n : ℝ) / n) U (𝓝 u))
    (hzT : Tendsto (fun n => ((rowResidues (S n) (leastPositive (S n)) (T n)).card : ℝ) / n)
      U (𝓝 (windowMass P a t)))
    (hzV : Tendsto (fun n => ((rowResidues (S n) (leastPositive (S n)) (V n)).card : ℝ) / n)
      U (𝓝 (windowMass P a u)))
    (hQ : ∀ᶠ n : ℕ in U, ActualTripledQuotient (S n) n (leastPositive (S n)) p (T n) (V n) ∧
      SaturatedTripledRanks (S n) (leastPositive (S n)) p (T n) (V n))
    (hex : bound < P cutoff) : windowMass P a t + windowMass P a u ≤ 179 / 500 * a := by
  have hdeep : p ∈ deepTripledOrders := by rcases hp with rfl | rfl <;> decide
  apply profile_cap_of_tripled_core (by rcases hp with rfl | rfl <;> decide) hdeep hP hmin ha haU
    hbudget hT hV hzT hzV hQ hex
  intro C b hcard hzero hmiss _ hb htails hrough
  rcases hp with rfl | rfl
  · exact Row20.Deep17.profile_le_of_core hP ha haU hcard hzero hmiss hb fun k hk r hr => by
      simpa [Row20.Deep17.height, Row20.Deep17.oneCopyHeight] using hrough k hk r hr
  · have : Fact (Nat.Prime 23) := ⟨by decide⟩
    have hH₀ (k : ℕ) : 0 ≤ (height23 k : ℝ) := by
      have h : 0 ≤ height23 k := by
        unfold height23
        split_ifs <;> positivity
      exact_mod_cast h
    refine profile_le_of_progression_core (by decide) hP ha haU width_checks23 (fun k _ => hH₀ k)
      (by norm_num [height23, Row20.anchor]) (by norm_num [height23, Row20.anchor])
      (by norm_num [height23, Row20.anchor]) hcard hzero hmiss hb ?_
    intro k hk r hr
    by_cases hk₂ : k ≤ 2
    · simpa [height23, hk₂] using hrough k hk r hr
    · have hk₃ : (3 : ℚ) ≤ k := by exact_mod_cast (by omega : 3 ≤ k)
      have heq : tripledHeight 23 k = k * (2244448296193 / 6973125000000) :=
        height_eq hk (by norm_num [tripledFiberRate]) (by norm_num [tripledFiberRate]; linarith only [hk₃])
          (by norm_num)
      apply (htails k hk r hr).transport _ (fun _ h => h)
      simp only [heq, height23, hk₂, ↓reduceIte, le_refl]

end Erdos361.Row2
