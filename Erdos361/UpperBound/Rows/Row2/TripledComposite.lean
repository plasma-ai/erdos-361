module

public import Erdos361.UpperBound.Rows.Row2.TripledCore
public import Erdos361.UpperBound.Rows.Row2.TripledPrime
public import Erdos361.UpperBound.Rows.Row2.TripledCompositeWidths
public import Erdos361.UpperBound.Rows.Row2.TripledCompositeWidthsLarge
public import Erdos361.UpperBound.Rows.Row20.ShortTripledSearch
public import Erdos361.Certificates.T6TripledWidths.SearchSmall
public import Erdos361.Certificates.T6TripledWidths.Search32
public import Erdos361.Certificates.T6TripledWidths.Search36
public import Erdos361.Certificates.T6TripledWidths.Search38

import Mathlib.Tactic.NormNum

/-! # The composite-order comparisons at the fixed Row 2 rate

The target is a multiple of the greatest common divisor with 4620. A unit carries it to one
searched representative, and the search sends the core to a listed key.
-/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Row2

open A15 Shared Row20.TripledPrime Erdos361.Certificates.T6TripledWidths

/-- The composite deep orders at the fixed Row 2 rate. -/
def compositeOrders : List ℕ := [16, 18, 24, 25, 26, 32, 36, 38]

private theorem core_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ} {e k : ℕ}
    [NeZero e] (hdeep : e ∈ deepTripledOrders) (hk : (e + 1) / 3 = k + 1)
    (hP : StandingProfile U S P a) (ha : shortEnd ≤ a) (haU : a ≤ highStart)
    (checks : WidthChecks e (tripledHeight e)) (hgap : decide (tripledHeight e 2 + 921 / 3080 < 1) = true)
    {reps : List ℕ} (hcovered : targetsCovered 4620 e reps = true)
    (hsearch : ∀ t ∈ reps, t < e ∧ coreSearch e t k = true)
    (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n)
    {C : Finset (ZMod e)} {b : ZMod e} (hcard : C.card = (e + 1) / 3) (hzero : 0 ∈ C)
    (hmiss : b ∉ C + C + C) (haper : Aperiodic (C + C + C)) (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b)
    (htails : ∀ k : ℕ, 0 < k → ∀ r ∈ OpenMathAgents.sumFinset (fun _ : Fin k => C),
      ProfileTail U S (1 : ZMod e) r (tripledHeight e k : ℝ)) : P cutoff ≤ bound := by
  obtain ⟨-, h₁, -, -, h₂, -⟩ := tripledHeight_bounds hdeep
  exact profile_le_of_covered_core hP ha haU checks (fun k _ => tripledHeight_nonneg e k) h₁ h₂
    (second_gap_of_decide hgap) hcovered hsearch (hcard.trans hk) hzero hmiss haper hclass hb htails

/-- At the fixed Row 2 rate, the saturated actual quotients of the composite deep orders
satisfy the pair cap. -/
theorem composite_profile_cap {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a t u : ℝ} {T V : ℕ → ℕ} {e : ℕ} (he : e ∈ compositeOrders)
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
    (hex : bound < P cutoff) : windowMass P a t + windowMass P a u ≤ 179 / 500 * a := by
  have hdeep : e ∈ deepTripledOrders := by
    simp only [compositeOrders, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have he₀ : 0 < e := by
    simp only [compositeOrders, List.mem_cons, List.not_mem_nil, or_false] at he
    omega
  have : NeZero e := ⟨he₀.ne'⟩
  apply profile_cap_of_tripled_core he₀ hdeep hP (hS.mono fun _ h => h.2) ha haU hbudget hT hV hzT hzV hQ hex
  intro C b hcard hzero hmiss haper hb htails _
  have hclass := hS.mono fun _ h => h.1
  simp only [compositeOrders, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact core_le (k := 4) hdeep (by norm_num) hP ha haU width_checks16 (by decide +kernel) (reps := [4, 8])
      (by decide +kernel) (by simpa using ⟨coreSearch16_4, coreSearch16_8⟩) hclass hcard hzero hmiss haper
      hb htails
  · exact core_le (k := 5) hdeep (by norm_num) hP ha haU width_checks18 (by decide +kernel) (reps := [6])
      (by decide +kernel) (by simpa using coreSearch18_6) hclass hcard hzero hmiss haper hb htails
  · exact core_le (k := 7) hdeep (by norm_num) hP ha haU width_checks24 (by decide +kernel) (reps := [12])
      (by decide +kernel) (by simpa using coreSearch24_12) hclass hcard hzero hmiss haper hb htails
  · exact core_le (k := 7) hdeep (by norm_num) hP ha haU width_checks25 (by decide +kernel) (reps := [5])
      (by decide +kernel) (by simpa using coreSearch25_5) hclass hcard hzero hmiss haper hb htails
  · exact core_le (k := 8) hdeep (by norm_num) hP ha haU width_checks26 (by decide +kernel) (reps := [2])
      (by decide +kernel) (by simpa using coreSearch26_2) hclass hcard hzero hmiss haper hb htails
  · exact core_le (k := 10) hdeep (by norm_num) hP ha haU width_checks32 (by decide +kernel) (reps := [4, 8, 16])
      (by decide +kernel) (by simpa using ⟨coreSearch32_4, coreSearch32_8, coreSearch32_16⟩) hclass hcard
      hzero hmiss haper hb htails
  · exact core_le (k := 11) hdeep (by norm_num) hP ha haU width_checks36 (by decide +kernel) (reps := [12])
      (by decide +kernel) (by simpa using coreSearch36_12) hclass hcard hzero hmiss haper hb htails
  · exact core_le (k := 12) hdeep (by norm_num) hP ha haU width_checks38 (by decide +kernel) (reps := [2])
      (by decide +kernel) (by simpa using coreSearch38_2) hclass hcard hzero hmiss haper hb htails

end Erdos361.Row2
