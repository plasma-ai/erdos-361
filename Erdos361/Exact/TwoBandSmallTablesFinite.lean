module

public import Erdos361.Exact.TwoBandSmallTables
public import Erdos361.UpperBound.Rows.Row20.SmallTripledCaps
import Erdos361.UpperBound.Rows.Row20.SmallTripledFinite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Finite tripled pairs at equality on the two smallest scales -/

@[expose] public section

open Filter
open scoped Pointwise
open OpenMathAgents (sumFinset)

namespace Erdos361.Row20

open A15 Shared TripledPrime Erdos361.Certificates.T6TripledWidths

/-- A core with full tails at the heights `k*(1+c)/3` excludes equality at the join when a
unit carries it to a key of checked tables at a scale floor below the minimum scale. -/
theorem table_core_false_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a c : ℝ} {e k : ℕ} [NeZero e] {F : ℚ} {T : WidthTables} {H : ℕ → ℚ}
    (hP : StandingProfile U S P a) (hF : (F : ℝ) ≤ a) (hF₀ : 0 ≤ F) (haU : a ≤ highStart)
    (hT : T.OK) (hkeys : ∀ key ∈ knownKeys, key.order = e → key ∈ T.keys)
    (checks : WidthChecksOn F T e H) (hH : ∀ j : ℕ, (H j : ℝ) = j * ((1 + c) / 3))
    (hc₀ : 0 ≤ c) (hc : c < 1 / 30) (hk : (e + 1) / 3 = k + 1) {reps : List ℕ}
    (hcovered : targetsCovered 420 e reps = true)
    (hsearch : ∀ t ∈ reps, t < e ∧ coreSearch e t k = true)
    (hclass : ∀ᶠ n : ℕ in U, 420 ∣ n) (hexA : benchmark ≤ P anchor)
    {C : Finset (ZMod e)} {b : ZMod e} (hcard : C.card = (e + 1) / 3) (hzero : 0 ∈ C)
    (hmiss : b ∉ C + C + C) (haper : Aperiodic (C + C + C))
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod e) = b ∧ e ∣ leastPositive (S n))
    (htails : ∀ j : ℕ, 0 < j → ∀ r ∈ sumFinset (fun _ : Fin j => C),
      ProfileTail U S (1 : ZMod e) r (j * ((1 + c) / 3))) : False := by
  have h₁ : (H 1 : ℝ) = (1 + c) / 3 := by rw [hH]; norm_num
  have h₂ : (H 2 : ℝ) = 2 * ((1 + c) / 3) := by rw [hH]; norm_num
  refine hexA.not_gt (profile_lt_of_covered_table_core hP hF hF₀ haU hT hkeys checks
    (fun j _ => by rw [hH]; exact mul_nonneg (Nat.cast_nonneg j) (by linarith)) ?_ ?_ ?_ hcovered hsearch
    (hcard.trans hk) hzero hmiss haper hclass (hb.mono fun _ h => h.1)
    fun j hj r hr => by rw [hH]; exact htails j hj r hr)
  · rw [h₁]; norm_num [anchor]; linarith
  · rw [h₁]; norm_num [anchor]; linarith
  · rw [h₂]; norm_num [anchor]; linarith

/-- At an order whose cores a unit carries to keys of checked tables, a rate holds for the
actual saturated quotients at minimum scales between the table floor and `c`. -/
theorem table_finite_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a c θ : ℝ}
    {e k : ℕ} [NeZero e] {F : ℚ} {T : WidthTables} {H : ℕ → ℚ} (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n)) (hF : (F : ℝ) ≤ a) (hF₀ : 0 ≤ F)
    (ha : a ≤ c) (hT : T.OK) (hkeys : ∀ key ∈ knownKeys, key.order = e → key ∈ T.keys)
    (checks : WidthChecksOn F T e H) (hH : ∀ j : ℕ, (H j : ℝ) = j * ((1 + c) / 3))
    (hc₀ : 0 ≤ c) (hc : c < 1 / 30) (hk : (e + 1) / 3 = k + 1) {reps : List ℕ}
    (hcovered : targetsCovered 420 e reps = true)
    (hsearch : ∀ t ∈ reps, t < e ∧ coreSearch e t k = true) (hexA : benchmark ≤ P anchor)
    (hrank : (((e + 1) / 3 : ℕ) : ℝ) ≤ θ * e) :
    ∀ᶠ n : ℕ in U, ∀ T V : ℕ, 3 * (T + V) + 1 ≤ n + leastPositive (S n) →
      ActualTripledQuotient (S n) n (leastPositive (S n)) e T V →
      let X := (rowResidues (S n) (leastPositive (S n)) T).image
        (ZMod.cast : ZMod (leastPositive (S n)) → ZMod e)
      let Y := (rowResidues (S n) (leastPositive (S n)) V).image
        (ZMod.cast : ZMod (leastPositive (S n)) → ZMod e)
      (X + Y).card = (e + 1) / 3 → X.card + Y.card = (X + Y).card + 1 →
      ((rowResidues (S n) (leastPositive (S n)) T).card : ℝ) +
        (rowResidues (S n) (leastPositive (S n)) V).card ≤ θ * leastPositive (S n) :=
  finiteSmallTripled_of_core (NeZero.pos e) hP hclass ha hrank fun hcard hzero hmiss haper hb htails =>
    table_core_false_le hP hF hF₀ ((ha.trans hc.le).trans (by norm_num [highStart])) hT hkeys checks hH hc₀ hc hk
      hcovered hsearch (hclass.mono fun _ h => h.1) hexA hcard hzero hmiss haper hb htails

end Erdos361.Row20
