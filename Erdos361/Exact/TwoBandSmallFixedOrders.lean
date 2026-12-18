module

public import Erdos361.Exact.TwoBandSmallFixedCore
import Erdos361.Exact.TwoBandSmallTablesRamp
import all Erdos361.UpperBound.Rows.Row2.Tripled13
import all Erdos361.UpperBound.Rows.Row2.Tripled19
import all Erdos361.UpperBound.Rows.Row2.TripledPrime
import Erdos361.UpperBound.Rows.Row2.TripledComposite
import Erdos361.UpperBound.Rows.Row2.TripledPrimeWidths23
import Erdos361.UpperBound.Rows.Row2.TripledPrimeWidths29
import Erdos361.UpperBound.Rows.Row2.TripledPrimeWidths41
import Erdos361.UpperBound.Rows.Row2.TripledPrimeWidths47
import Erdos361.UpperBound.Rows.Row2.TripledPrimeWidths53
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Strict comparisons for the prime and composite cores at the fixed cutoff -/

@[expose] public section

open Filter Topology
open scoped Pointwise
open OpenMathAgents (sumFinset)

namespace Erdos361.Row2

open A15 Shared Row20.TripledPrime Erdos361.Certificates.T6TripledWidths

private theorem prime_core_lt {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ} {p : ℕ}
    [Fact p.Prime] {H : ℕ → ℚ} (hp : p ∈ T6.primeProgressionOrders) (hdeep : p ∈ deepTripledOrders)
    (hP : StandingProfile U S P a) (ha : shortEnd ≤ a) (haU : a ≤ highStart)
    (checks : WidthChecks p H) (hH : ∀ k : ℕ, 0 < k → tripledHeight p k = H k)
    (hgap : decide (H 2 + 921 / 3080 < 1) = true)
    {C : Finset (ZMod p)} {b : ZMod p} (hcard : C.card = (p + 1) / 3) (hzero : 0 ∈ C)
    (hmiss : b ∉ C + C + C) (hb : ∀ᶠ n : ℕ in U, (n : ZMod p) = b)
    (htails : ∀ k : ℕ, 0 < k → ∀ r ∈ OpenMathAgents.sumFinset (fun _ : Fin k => C),
      ProfileTail U S (1 : ZMod p) r (tripledHeight p k : ℝ)) : P cutoff < bound := by
  obtain ⟨-, h₁, -, -, h₂, -⟩ := tripledHeight_bounds hdeep
  rw [hH 1 (by decide)] at h₁ h₂
  exact profile_lt_of_progression_core hp hP ha haU checks
    (fun k hk => hH k hk ▸ tripledHeight_nonneg p k) h₁ h₂ (second_gap_of_decide hgap) hcard hzero hmiss hb
    (fun k hk r hr => (htails k hk r hr).transport (by rw [hH k hk]) (fun _ h => h))

private theorem composite_core_lt {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ} {e k : ℕ}
    [NeZero e] (hdeep : e ∈ deepTripledOrders) (hk : (e + 1) / 3 = k + 1)
    (hP : StandingProfile U S P a) (ha : shortEnd ≤ a) (haU : a ≤ highStart)
    (checks : WidthChecks e (tripledHeight e)) (hgap : decide (tripledHeight e 2 + 921 / 3080 < 1) = true)
    {reps : List ℕ} (hcovered : targetsCovered 4620 e reps = true)
    (hsearch : ∀ t ∈ reps, t < e ∧ coreSearch e t k = true)
    (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n)
    {C : Finset (ZMod e)} {b : ZMod e} (hcard : C.card = (e + 1) / 3) (hzero : 0 ∈ C)
    (hmiss : b ∉ C + C + C) (haper : Aperiodic (C + C + C)) (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b)
    (htails : ∀ k : ℕ, 0 < k → ∀ r ∈ OpenMathAgents.sumFinset (fun _ : Fin k => C),
      ProfileTail U S (1 : ZMod e) r (tripledHeight e k : ℝ)) : P cutoff < bound := by
  obtain ⟨-, h₁, -, -, h₂, -⟩ := tripledHeight_bounds hdeep
  exact profile_lt_of_covered_core hP ha haU checks (fun k _ => tripledHeight_nonneg e k) h₁ h₂
    (second_gap_of_decide hgap) hcovered hsearch (hcard.trans hk) hzero hmiss haper hclass hb htails

set_option maxHeartbeats 1200000 in
/-- The strict table comparisons exclude a violation at every remaining deep order. -/
theorem fixed_deep_profile_cap {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a t u : ℝ} {T V : ℕ → ℕ} {e : ℕ} (hdeep : e ∈ deepTripledOrders)
    (h₉ : e ≠ 9) (h₂₇ : e ≠ 27) (h₃₉ : e ≠ 39) (h₅₀ : e ≠ 50)
    (hP : StandingProfile U S P a) (hS : ∀ᶠ n : ℕ in U, 4620 ∣ n ∧ 0 < leastPositive (S n))
    (ha : shortEnd ≤ a) (haU : a ≤ highStart) (hbudget : 3 * (t + u) ≤ 1 + a)
    (hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 t))
    (hV : Tendsto (fun n => (V n : ℝ) / n) U (𝓝 u))
    (hzT : Tendsto (fun n => ((rowResidues (S n) (leastPositive (S n)) (T n)).card : ℝ) / n)
      U (𝓝 (windowMass P a t)))
    (hzV : Tendsto (fun n => ((rowResidues (S n) (leastPositive (S n)) (V n)).card : ℝ) / n)
      U (𝓝 (windowMass P a u)))
    (hQ : ∀ᶠ n : ℕ in U, ActualTripledQuotient (S n) n (leastPositive (S n)) e (T n) (V n) ∧
      SaturatedTripledRanks (S n) (leastPositive (S n)) e (T n) (V n))
    (hex : bound ≤ P cutoff) : windowMass P a t + windowMass P a u ≤ 179 / 500 * a := by
  have he₀ : 0 < e := by
    simp only [deepTripledOrders, List.mem_cons, List.not_mem_nil, or_false] at hdeep
    omega
  have : NeZero e := ⟨he₀.ne'⟩
  apply profile_cap_of_tripled_core_at he₀ hdeep hP (hS.mono fun _ h => h.2) ha haU hbudget hT hV hzT hzV hQ hex
  intro C b hcard hzero hmiss haper hb htails hrough
  by_cases h₁₃ : e = 13
  · subst e
    have hraw (k : ℕ) (hk : 0 < k) (r : ZMod 13) (hr : r ∈ sumFinset (fun _ : Fin k => C)) :
        ProfileTail U S (1 : ZMod 13) r ((k : ℝ) * Row20.Deep13.tailHeight) := by
      rw [← order13_height_eq hk]
      exact htails k hk r hr
    obtain ⟨l, v, hkey, hC₀, hv, htarget, hTail⟩ :=
      Row20.Deep13.normalize_order13_tails hcard hzero hmiss hb hraw
    exact Row20.Deep13.profile_lt_of_normalized_core hP ha haU hkey hC₀ hv htarget hTail
  by_cases h₁₉ : e = 19
  · subst e
    apply Row20.Deep19.profile_lt_of_core hP ha haU hcard hzero hmiss hb
    intro k hk r hr
    simpa only [Row20.Deep19.height, Rat.cast_mul, Rat.cast_natCast, ← order19_height_eq hk] using htails k hk r hr
  by_cases hp : e = 17 ∨ e = 23
  · rcases hp with rfl | rfl
    · exact Row20.Deep17.profile_lt_of_core hP ha haU hcard hzero hmiss hb fun k hk r hr => by
        simpa [Row20.Deep17.height, Row20.Deep17.oneCopyHeight] using hrough k hk r hr
    · have : Fact (Nat.Prime 23) := ⟨by decide⟩
      have hH₀ (k : ℕ) : 0 ≤ (height23 k : ℝ) := by
        have h : 0 ≤ height23 k := by
          unfold height23
          split_ifs <;> positivity
        exact_mod_cast h
      refine profile_lt_of_progression_core (by decide) hP ha haU width_checks23 (fun k _ => hH₀ k)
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
  by_cases hprime : e = 29 ∨ e = 41 ∨ e = 47 ∨ e = 53
  · rcases hprime with rfl | rfl | rfl | rfl
    · have : Fact (Nat.Prime 29) := ⟨by decide⟩
      refine prime_core_lt (by decide) hdeep hP ha haU width_checks29 ?_ (by decide +kernel) hcard hzero hmiss hb htails
      intro k hk
      by_cases hk₁ : k = 1
      · subst k
        norm_num [tripledHeight, tripledFiberRate, height29]
      · have hk₂ : (2 : ℚ) ≤ k := by exact_mod_cast (by omega : 2 ≤ k)
        simp only [height29, hk₁, ↓reduceIte]
        exact height_eq hk (by norm_num [tripledFiberRate]) (by norm_num [tripledFiberRate]; linarith only [hk₂])
          (by norm_num)
    · have : Fact (Nat.Prime 41) := ⟨by decide⟩
      exact prime_core_lt (by decide) hdeep hP ha haU width_checks41
        (fun k hk => linear_height_eq hk (by norm_num [tripledFiberRate]) (by norm_num [tripledFiberRate]) (by norm_num))
        (by decide +kernel) hcard hzero hmiss hb htails
    · have : Fact (Nat.Prime 47) := ⟨by decide⟩
      exact prime_core_lt (by decide) hdeep hP ha haU Order47.width_checks
        (fun k hk => linear_height_eq hk (by norm_num [tripledFiberRate]) (by norm_num [tripledFiberRate]) (by norm_num))
        (by decide +kernel) hcard hzero hmiss hb htails
    · have : Fact (Nat.Prime 53) := ⟨by decide⟩
      exact prime_core_lt (by decide) hdeep hP ha haU Order53.width_checks
        (fun k hk => linear_height_eq hk (by norm_num [tripledFiberRate]) (by norm_num [tripledFiberRate]) (by norm_num))
        (by decide +kernel) hcard hzero hmiss hb htails
  have he : e ∈ compositeOrders := by
    simp only [deepTripledOrders, compositeOrders, List.mem_cons, List.not_mem_nil, or_false] at hdeep ⊢
    omega
  have hclass := hS.mono fun _ h => h.1
  simp only [compositeOrders, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact composite_core_lt (k := 4) hdeep (by norm_num) hP ha haU width_checks16 (by decide +kernel) (reps := [4, 8])
      (by decide +kernel) (by simpa using ⟨coreSearch16_4, coreSearch16_8⟩) hclass hcard hzero hmiss haper
      hb htails
  · exact composite_core_lt (k := 5) hdeep (by norm_num) hP ha haU width_checks18 (by decide +kernel) (reps := [6])
      (by decide +kernel) (by simpa using coreSearch18_6) hclass hcard hzero hmiss haper hb htails
  · exact composite_core_lt (k := 7) hdeep (by norm_num) hP ha haU width_checks24 (by decide +kernel) (reps := [12])
      (by decide +kernel) (by simpa using coreSearch24_12) hclass hcard hzero hmiss haper hb htails
  · exact composite_core_lt (k := 7) hdeep (by norm_num) hP ha haU width_checks25 (by decide +kernel) (reps := [5])
      (by decide +kernel) (by simpa using coreSearch25_5) hclass hcard hzero hmiss haper hb htails
  · exact composite_core_lt (k := 8) hdeep (by norm_num) hP ha haU width_checks26 (by decide +kernel) (reps := [2])
      (by decide +kernel) (by simpa using coreSearch26_2) hclass hcard hzero hmiss haper hb htails
  · exact composite_core_lt (k := 10) hdeep (by norm_num) hP ha haU width_checks32 (by decide +kernel) (reps := [4, 8, 16])
      (by decide +kernel) (by simpa using ⟨coreSearch32_4, coreSearch32_8, coreSearch32_16⟩) hclass hcard
      hzero hmiss haper hb htails
  · exact composite_core_lt (k := 11) hdeep (by norm_num) hP ha haU width_checks36 (by decide +kernel) (reps := [12])
      (by decide +kernel) (by simpa using coreSearch36_12) hclass hcard hzero hmiss haper hb htails
  · exact composite_core_lt (k := 12) hdeep (by norm_num) hP ha haU width_checks38 (by decide +kernel) (reps := [2])
      (by decide +kernel) (by simpa using coreSearch38_2) hclass hcard hzero hmiss haper hb htails

end Erdos361.Row2
