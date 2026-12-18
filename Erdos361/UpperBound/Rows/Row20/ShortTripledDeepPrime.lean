module

public import Erdos361.UpperBound.Rows.Row20.ShortTripledPrimeOrbit
public import Erdos361.UpperBound.Rows.Row20.ShortTripledProfile

import Erdos361.UpperBound.Anchors.A15.TripledHeights
import Erdos361.UpperBound.Rows.Row2.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The physical tripled comparison at orders twenty-three, twenty-nine and forty-one -/

@[expose] public section

open Filter
open scoped Pointwise
open OpenMathAgents (sumFinset)

namespace Erdos361.Row20.DeepPrime

open Shared A15 T6 TripledPrime Erdos361.Certificates.T6TripledWidths

/-- The input ranks exceed the ramp rate by this many fibers. -/
def rankExcess (p : ℕ) : ℚ := (((p + 1) / 3 + 1 : ℕ) : ℚ) - 4 * p / 11

/-- The common certified heights: the rough one-copy height at orders twenty-three
and twenty-six and the shortened height otherwise. -/
def height (p k : ℕ) : ℚ :=
  if (p = 23 ∨ p = 26) ∧ k = 1 then 87 / 250 else k * (1 / 3 - (5 / 3 - rankExcess p) * scaleFloor)

/-- The deep ramp orders whose tails use these heights. -/
def rampOrders : List ℕ := [16, 18, 23, 24, 26, 29, 32, 38, 41]

/-- The existing width tables apply at the order-twenty-three heights. -/
theorem width_checks23 : WidthChecks 23 (height 23) := by
  constructor <;> decide +kernel

/-- The existing width tables apply at the order-twenty-nine heights. -/
theorem width_checks29 : WidthChecks 29 (height 29) := by
  constructor <;> decide +kernel

/-- The existing width tables apply at the order-forty-one heights. -/
theorem width_checks41 : WidthChecks 41 (height 41) := by
  constructor <;> decide +kernel

/-- Negative fixture: the listed supports alone do not cover the repaired order-23
cores, so the minimum-cap covers are needed. -/
theorem order23_listed_supports_incomplete :
    (batches.filter fun b => b.1.order == 23).all secondaryCovered = false := by
  decide +kernel

/-- The core and slot ranks of an actual pair at a deep ramp order. -/
theorem ranks {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a t u : ℝ} {p : ℕ}
    (hp : p ∈ rampOrders) (Q : ActualShortTripledPair U S P a t u p) :
    (Q.leftLabels + Q.rightLabels).card = (p + 1) / 3 ∧
      Q.leftLabels.card + Q.rightLabels.card = (p + 1) / 3 + 1 := by
  simp only [rampOrders, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases Q.ranks with h8 | ⟨h11, -, -⟩ | ⟨-, hcore, hslots⟩
  · omega
  · omega
  · exact ⟨hcore, hslots.trans (congrArg (· + 1) hcore)⟩

/-- At the ramp rate, actual pairs at these prime orders have complete tails at
the checked heights. -/
theorem repeated_tail {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a t u : ℝ} {p : ℕ} (hp : p ∈ rampOrders) (Q : ActualShortTripledPair U S P a t u p)
    (hP : StandingProfile U S P a) (hmin : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n))
    (ha : shortStart ≤ a) (haU : a ≤ highStart) (hbudget : 3 * (t + u) ≤ 1 + a) {k : ℕ} (hk : 0 < k)
    {r : ZMod p} (hr : r ∈ sumFinset (fun _ : Fin k => Q.leftLabels + Q.rightLabels)) :
    ProfileTail U S (1 : ZMod p) r (height p k : ℝ) := by
  have hslots : (Q.leftLabels.card : ℝ) + Q.rightLabels.card = (((p + 1) / 3 + 1 : ℕ) : ℝ) := by
    exact_mod_cast (ranks hp Q).2
  have hexcess : (Q.leftLabels.card : ℝ) + Q.rightLabels.card - 4 / 11 * (p : ℕ) = (rankExcess p : ℝ) := by
    rw [hslots, rankExcess]
    push_cast
    ring
  have hq : (rankExcess p : ℝ) ≤ 7 / 11 ∧ (1 : ℝ) / 11 ≤ rankExcess p := by
    simp only [rampOrders, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [rankExcess]
  have hsmall : (Q.leftLabels.card : ℝ) + Q.rightLabels.card - 1 ≤ (4 / 11 : ℝ) * (p : ℕ) := by
    linarith only [hexcess, hq.1]
  have ha₀ : 0 < a := (by norm_num [shortStart] : 0 < shortStart).trans_le ha
  have hx := Row2.minimumPeriod hP hmin ha₀
  have hQ : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧ p ∣ leastPositive (S n) ∧
      (rowResidues (S n) (leastPositive (S n)) (Q.smaller n)).image
        (ZMod.cast : ZMod (leastPositive (S n)) → ZMod p) = Q.leftLabels ∧
      (rowResidues (S n) (leastPositive (S n)) (Q.larger n)).image
        (ZMod.cast : ZMod (leastPositive (S n)) → ZMod p) = Q.rightLabels :=
    (hmin.and Q.labels).mono fun _ h => ⟨h.1, h.2.1, h.2.2.2⟩
  obtain ⟨hrough, hshort⟩ := repeated_core_profile_tails Q.order_pos hx hP.le_atTop Q.smaller_limit
    Q.larger_limit Q.left_mass Q.right_mass hQ hsmall Q.excess hk hr
  rw [hexcess] at hshort
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  norm_num [highStart] at haU
  norm_num [shortStart] at ha
  by_cases hfirst : (p = 23 ∨ p = 26) ∧ k = 1
  · obtain ⟨hp', rfl⟩ := hfirst
    apply hrough.transport _ (fun _ h => h)
    norm_num [height, hp']
    linarith only [haU, hbudget]
  · have hcond : (1 : ℝ) ≤ 2 * k * (1 - rankExcess p) := by
      have hk₂ (h : p = 23 ∨ p = 26) : (2 : ℝ) ≤ k := by
        have : k ≠ 1 := fun h' => hfirst ⟨h, h'⟩
        exact_mod_cast (by omega : 2 ≤ k)
      simp only [rampOrders, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [rankExcess] <;>
        first | linarith only [hk'] | linarith only [hk₂ (by norm_num)]
    apply (hshort hcond).transport _ (fun _ h => h)
    simp only [height, hfirst, ↓reduceIte]
    push_cast
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg k)
    norm_num [scaleFloor]
    nlinarith only [ha, hbudget, hq.1]

/-- A prime-order core with complete tails implies the anchor cap. -/
theorem profile_le_of_core {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a : ℝ} {p : ℕ} (hp : p = 23 ∨ p = 29 ∨ p = 41) {C : Finset (ZMod p)} {b : ZMod p}
    (hP : StandingProfile U S P a) (ha : shortStart ≤ a) (haU : a ≤ highStart)
    (hcard : C.card = (p + 1) / 3) (hzero : 0 ∈ C) (hmiss : b ∉ C + C + C)
    (hbEvent : ∀ᶠ n : ℕ in U, (n : ZMod p) = b)
    (hraw : ∀ k : ℕ, 0 < k → ∀ r ∈ sumFinset (fun _ : Fin k => C),
      ProfileTail U S (1 : ZMod p) r (height p k : ℝ)) : P anchor ≤ benchmark := by
  have hH₀ (k : ℕ) : 0 ≤ (height p k : ℝ) := by
    have h : 0 ≤ height p k := by
      unfold height
      split_ifs
      · norm_num
      · rcases hp with rfl | rfl | rfl <;> exact mul_nonneg (Nat.cast_nonneg _) (by norm_num [rankExcess, scaleFloor])
    exact_mod_cast h
  rcases hp with rfl | rfl | rfl
  · have : Fact (Nat.Prime 23) := ⟨by decide⟩
    exact profile_le_of_progression_core (by decide) hP ha haU width_checks23 (fun k _ => hH₀ k)
      (by norm_num [height, anchor]) (by norm_num [height, anchor])
      (by norm_num [height, rankExcess, scaleFloor, anchor]) hcard hzero hmiss hbEvent hraw
  · have : Fact (Nat.Prime 29) := ⟨by decide⟩
    exact profile_le_of_progression_core (by decide) hP ha haU width_checks29 (fun k _ => hH₀ k)
      (by norm_num [height, rankExcess, scaleFloor, anchor]) (by norm_num [height, rankExcess, scaleFloor, anchor])
      (by norm_num [height, rankExcess, scaleFloor, anchor]) hcard hzero hmiss hbEvent hraw
  · have : Fact (Nat.Prime 41) := ⟨by decide⟩
    exact profile_le_of_progression_core (by decide) hP ha haU width_checks41 (fun k _ => hH₀ k)
      (by norm_num [height, rankExcess, scaleFloor, anchor]) (by norm_num [height, rankExcess, scaleFloor, anchor])
      (by norm_num [height, rankExcess, scaleFloor, anchor]) hcard hzero hmiss hbEvent hraw

/-- The actual order-23, order-29 and order-41 branches of the all-420 ramp tripled gate. -/
theorem profile_le_of_prime {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a t u : ℝ} {p : ℕ} (hp : p = 23 ∨ p = 29 ∨ p = 41) (Q : ActualShortTripledPair U S P a t u p)
    (hP : StandingProfile U S P a) (hmin : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n))
    (ha : shortStart ≤ a) (haU : a ≤ highStart) (hbudget : 3 * (t + u) ≤ 1 + a) :
    P anchor ≤ benchmark :=
  have hp' : p ∈ rampOrders := by rcases hp with rfl | rfl | rfl <;> decide
  profile_le_of_core hp hP ha haU (ranks hp' Q).1
    (Finset.mem_add.mpr ⟨0, Q.left_zero, 0, Q.right_zero, zero_add _⟩)
    Q.omits (Q.labels.mono fun _ h => h.2.1) (fun _ hk _ hr => repeated_tail hp' Q hP hmin ha haU hbudget hk hr)

end Erdos361.Row20.DeepPrime
