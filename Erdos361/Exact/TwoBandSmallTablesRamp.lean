module

public import Erdos361.Exact.TwoBandSmallTables
public import Erdos361.UpperBound.Rows.Row20.ShortTripledDeep13
public import Erdos361.UpperBound.Rows.Row20.ShortTripledDeep17
public import Erdos361.UpperBound.Rows.Row20.ShortTripledDeep19
public import Erdos361.UpperBound.Rows.Row20.ShortTripledDeepComposite
import all Erdos361.UpperBound.Rows.Row20.ShortTripledDeep17
import all Erdos361.UpperBound.Rows.Row20.ShortTripledDeep19
import all Erdos361.UpperBound.Rows.Row20.ShortTripledDeepComposite
import Erdos361.Certificates.T6TripledWidths.Coverage19
import Mathlib.Tactic.NormNum

/-! # Strict width bounds for actual tripled pairs at the ramp rate -/

@[expose] public section

open Filter
open scoped Pointwise
open OpenMathAgents (sumFinset)

namespace Erdos361.Row20.Deep13

open Shared A15 T6 Erdos361.Certificates.T6TripledWidths

/-- The physical score bound supplied by a checked normalized order-thirteen core. -/
theorem profile_lt_of_normalized_core {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a : ℝ} {v : ℕ} {l : List ℕ} (hP : StandingProfile U S P a) (ha : shortStart ≤ a) (haU : a ≤ highStart)
    (hkey : ⟨13, 1, l⟩ ∈ knownKeys) (hC₀ : 0 ∈ coreSet l) (hv : IsUnit (v : ZMod 13))
    (hb : ∀ᶠ n : ℕ in U, (v : ZMod 13) * (n : ZMod 13) = 1)
    (hTail : ∀ k : ℕ, 0 < k → ∀ r ∈ sumFinset (fun _ : Fin k => coreSet l),
      ProfileTail U S (v : ZMod 13) r ((k : ℝ) * tailHeight)) : P anchor < benchmark := by
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  have hH₀ (k : ℕ) : 0 ≤ (certifiedHeights k : ℝ) := by
    rw [cast_certifiedHeights]
    exact mul_nonneg (Nat.cast_nonneg _) (by norm_num [tailHeight])
  exact TripledPrime.profile_lt_of_normalized_core hP ha haU width_checks (fun k _ => hH₀ k)
    (by norm_num [cast_certifiedHeights, tailHeight, anchor])
    (by norm_num [cast_certifiedHeights, tailHeight, anchor])
    (by norm_num [cast_certifiedHeights, tailHeight, anchor]) hkey (by decide) hC₀ hv hb
    (fun k hk r hr => by simpa only [cast_certifiedHeights] using hTail k hk r hr)

/-- The actual order-thirteen branch of the all-420 ramp tripled gate. -/
theorem profile_lt_of_order13 {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a t u : ℝ} (Q : ActualShortTripledPair U S P a t u 13) (hP : StandingProfile U S P a)
    (hmin : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n)) (ha : shortStart ≤ a) (haU : a ≤ highStart)
    (hbudget : 3 * (t + u) ≤ 1 + a) : P anchor < benchmark := by
  obtain ⟨l, v, hkey, hC₀, hv, hb, hTail⟩ := normalized_order13_tails Q hP hmin ha hbudget
  exact profile_lt_of_normalized_core hP ha haU hkey hC₀ hv hb hTail

end Erdos361.Row20.Deep13

namespace Erdos361.Row20.Deep17

open Shared A15 TripledPrime Erdos361.Certificates.T6TripledWidths

/-- The raw order-seventeen core and its complete tails imply the anchor cap. -/
theorem profile_lt_of_core {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a : ℝ} {C : Finset (ZMod 17)} {b : ZMod 17} (hP : StandingProfile U S P a)
    (ha : shortStart ≤ a) (haU : a ≤ highStart) (hcard : C.card = 6) (hzero : 0 ∈ C)
    (hmiss : b ∉ C + C + C) (hbEvent : ∀ᶠ n : ℕ in U, (n : ZMod 17) = b)
    (hraw : ∀ k : ℕ, 0 < k → ∀ r ∈ sumFinset (fun _ : Fin k => C),
      ProfileTail U S (1 : ZMod 17) r (height k : ℝ)) : P anchor < benchmark := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  obtain ⟨_, l, v, hkey, htarget, hC₀, hv, hb, hTail⟩ :=
    normalize_tails_to_representative level17_covered hcard hzero hmiss hbEvent hraw
  have hH₀ (k : ℕ) : 0 ≤ (height k : ℝ) := by
    rw [height, Rat.cast_mul, Rat.cast_natCast]
    exact mul_nonneg (Nat.cast_nonneg _) (by norm_num [oneCopyHeight])
  exact profile_lt_of_normalized_core hP ha haU width_checks (fun k _ => hH₀ k)
    (by norm_num [height, oneCopyHeight, anchor]) (by norm_num [height, oneCopyHeight, anchor])
    (by norm_num [height, oneCopyHeight, anchor]) hkey htarget hC₀ hv hb hTail

/-- The actual order-seventeen branch of the all-420 ramp tripled gate. -/
theorem profile_lt_of_order17 {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a t u : ℝ} (Q : ActualShortTripledPair U S P a t u 17) (hP : StandingProfile U S P a)
    (hmin : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n)) (ha : shortStart ≤ a) (haU : a ≤ highStart)
    (hbudget : 3 * (t + u) ≤ 1 + a) : P anchor < benchmark :=
  profile_lt_of_core hP ha haU (ranks Q).1
    (Finset.mem_add.mpr ⟨0, Q.left_zero, 0, Q.right_zero, zero_add _⟩)
    Q.omits (Q.labels.mono fun _ h => h.2.1) (fun _ hk _ hr => repeated_tail17 Q hP hmin ha haU hbudget hk hr)

end Erdos361.Row20.Deep17

namespace Erdos361.Row20.Deep19

open Shared A15 TripledPrime Erdos361.Certificates.T6TripledWidths

/-- The raw order-nineteen core and its complete tails imply the anchor cap. -/
theorem profile_lt_of_core {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a : ℝ} {C : Finset (ZMod 19)} {b : ZMod 19} (hP : StandingProfile U S P a)
    (ha : shortStart ≤ a) (haU : a ≤ highStart) (hcard : C.card = 6) (hzero : 0 ∈ C)
    (hmiss : b ∉ C + C + C) (hbEvent : ∀ᶠ n : ℕ in U, (n : ZMod 19) = b)
    (hraw : ∀ k : ℕ, 0 < k → ∀ r ∈ sumFinset (fun _ : Fin k => C),
      ProfileTail U S (1 : ZMod 19) r (height k : ℝ)) : P anchor < benchmark := by
  have : Fact (Nat.Prime 19) := ⟨by decide⟩
  obtain ⟨l, v, hkey, hC₀, hv, hb, hTail⟩ := normalize_tails level19_covered hcard hzero hmiss hbEvent hraw
  have hH₀ (k : ℕ) : 0 ≤ (height k : ℝ) := by
    rw [height, Rat.cast_mul, Rat.cast_natCast]
    exact mul_nonneg (Nat.cast_nonneg _) (by norm_num [oneCopyHeight])
  exact profile_lt_of_normalized_core hP ha haU width_checks (fun k _ => hH₀ k)
    (by norm_num [height, oneCopyHeight, anchor]) (by norm_num [height, oneCopyHeight, anchor])
    (by norm_num [height, oneCopyHeight, anchor]) hkey (by decide) hC₀ hv hb hTail

/-- The actual order-nineteen branch of the all-420 ramp tripled gate. -/
theorem profile_lt_of_order19 {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a t u : ℝ} (Q : ActualShortTripledPair U S P a t u 19) (hP : StandingProfile U S P a)
    (hmin : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n)) (ha : shortStart ≤ a) (haU : a ≤ highStart)
    (hbudget : 3 * (t + u) ≤ 1 + a) : P anchor < benchmark :=
  profile_lt_of_core hP ha haU (ranks Q).1
    (Finset.mem_add.mpr ⟨0, Q.left_zero, 0, Q.right_zero, zero_add _⟩)
    Q.omits (Q.labels.mono fun _ h => h.2.1) (fun _ hk _ hr => repeated_tail19 Q hP hmin ha hbudget hk hr)

end Erdos361.Row20.Deep19

namespace Erdos361.Row20.DeepPrime

open Shared A15 T6 TripledPrime Erdos361.Certificates.T6TripledWidths

/-- A prime-order core with complete tails implies the anchor cap. -/
theorem profile_lt_of_core {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a : ℝ} {p : ℕ} (hp : p = 23 ∨ p = 29 ∨ p = 41) {C : Finset (ZMod p)} {b : ZMod p}
    (hP : StandingProfile U S P a) (ha : shortStart ≤ a) (haU : a ≤ highStart)
    (hcard : C.card = (p + 1) / 3) (hzero : 0 ∈ C) (hmiss : b ∉ C + C + C)
    (hbEvent : ∀ᶠ n : ℕ in U, (n : ZMod p) = b)
    (hraw : ∀ k : ℕ, 0 < k → ∀ r ∈ sumFinset (fun _ : Fin k => C),
      ProfileTail U S (1 : ZMod p) r (height p k : ℝ)) : P anchor < benchmark := by
  have hH₀ (k : ℕ) : 0 ≤ (height p k : ℝ) := by
    have h : 0 ≤ height p k := by
      unfold height
      split_ifs
      · norm_num
      · rcases hp with rfl | rfl | rfl <;> exact mul_nonneg (Nat.cast_nonneg _) (by norm_num [rankExcess, scaleFloor])
    exact_mod_cast h
  rcases hp with rfl | rfl | rfl
  · have : Fact (Nat.Prime 23) := ⟨by decide⟩
    exact profile_lt_of_progression_core (by decide) hP ha haU width_checks23 (fun k _ => hH₀ k)
      (by norm_num [height, anchor]) (by norm_num [height, anchor])
      (by norm_num [height, rankExcess, scaleFloor, anchor]) hcard hzero hmiss hbEvent hraw
  · have : Fact (Nat.Prime 29) := ⟨by decide⟩
    exact profile_lt_of_progression_core (by decide) hP ha haU width_checks29 (fun k _ => hH₀ k)
      (by norm_num [height, rankExcess, scaleFloor, anchor]) (by norm_num [height, rankExcess, scaleFloor, anchor])
      (by norm_num [height, rankExcess, scaleFloor, anchor]) hcard hzero hmiss hbEvent hraw
  · have : Fact (Nat.Prime 41) := ⟨by decide⟩
    exact profile_lt_of_progression_core (by decide) hP ha haU width_checks41 (fun k _ => hH₀ k)
      (by norm_num [height, rankExcess, scaleFloor, anchor]) (by norm_num [height, rankExcess, scaleFloor, anchor])
      (by norm_num [height, rankExcess, scaleFloor, anchor]) hcard hzero hmiss hbEvent hraw

/-- The actual order-23, order-29 and order-41 branches of the all-420 ramp tripled gate. -/
theorem profile_lt_of_prime {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a t u : ℝ} {p : ℕ} (hp : p = 23 ∨ p = 29 ∨ p = 41) (Q : ActualShortTripledPair U S P a t u p)
    (hP : StandingProfile U S P a) (hmin : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n))
    (ha : shortStart ≤ a) (haU : a ≤ highStart) (hbudget : 3 * (t + u) ≤ 1 + a) :
    P anchor < benchmark :=
  have hp' : p ∈ rampOrders := by rcases hp with rfl | rfl | rfl <;> decide
  profile_lt_of_core hp hP ha haU (ranks hp' Q).1
    (Finset.mem_add.mpr ⟨0, Q.left_zero, 0, Q.right_zero, zero_add _⟩)
    Q.omits (Q.labels.mono fun _ h => h.2.1) (fun _ hk _ hr => repeated_tail hp' Q hP hmin ha haU hbudget hk hr)

/-- An actual pair at an order with checked widths, covered targets and searched
representatives implies the anchor cap. -/
theorem profile_lt_of_searched {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a t u : ℝ} {e k : ℕ} [NeZero e] (he : e ∈ rampOrders) (hk : (e + 1) / 3 = k + 1)
    (checks : WidthChecks e (height e)) {reps : List ℕ} (hcovered : targetsCovered 420 e reps = true)
    (hsearch : ∀ t ∈ reps, t < e ∧ coreSearch e t k = true)
    (hH₀ : ∀ j : ℕ, 0 < j → 0 ≤ (height e j : ℝ)) (hH : anchor ≤ (height e 1 : ℝ))
    (hH₁ : (height e 1 : ℝ) + 2 * anchor < 1) (hH₂ : (height e 2 : ℝ) + anchor < 1)
    (Q : ActualShortTripledPair U S P a t u e) (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n : ℕ in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (ha : shortStart ≤ a) (haU : a ≤ highStart) (hbudget : 3 * (t + u) ≤ 1 + a) :
    P anchor < benchmark :=
  profile_lt_of_covered_core hP ha haU checks hH₀ hH hH₁ hH₂ hcovered hsearch ((ranks he Q).1.trans hk)
    (Finset.mem_add.mpr ⟨0, Q.left_zero, 0, Q.right_zero, zero_add _⟩) Q.omits Q.aperiodic
    (hclass.mono fun _ h => h.1) (Q.labels.mono fun _ h => h.2.1)
    (fun _ hj _ hr => repeated_tail he Q hP (hclass.mono fun _ h => h.2) ha haU hbudget hj hr)

/-- The actual composite-order branches of the all-420 ramp tripled gate. -/
theorem profile_lt_of_composite {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a t u : ℝ} {e : ℕ} (he : e ∈ compositeOrders) (Q : ActualShortTripledPair U S P a t u e)
    (hP : StandingProfile U S P a) (hclass : ∀ᶠ n : ℕ in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (ha : shortStart ≤ a) (haU : a ≤ highStart) (hbudget : 3 * (t + u) ≤ 1 + a) :
    P anchor < benchmark := by
  have hH₀ := height_nonneg he
  simp only [compositeOrders, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · exact profile_lt_of_searched (k := 4) (by decide) (by norm_num) width_checks16 (reps := [4, 8])
      (by decide +kernel) (by simpa using ⟨coreSearch16_4, coreSearch16_8⟩) (fun j _ => hH₀ j)
      (by norm_num [height, rankExcess, scaleFloor, anchor])
      (by norm_num [height, rankExcess, scaleFloor, anchor])
      (by norm_num [height, rankExcess, scaleFloor, anchor]) Q hP hclass ha haU hbudget
  · exact profile_lt_of_searched (k := 5) (by decide) (by norm_num) width_checks18 (reps := [6])
      (by decide +kernel) (by simpa using coreSearch18_6) (fun j _ => hH₀ j)
      (by norm_num [height, rankExcess, scaleFloor, anchor])
      (by norm_num [height, rankExcess, scaleFloor, anchor])
      (by norm_num [height, rankExcess, scaleFloor, anchor]) Q hP hclass ha haU hbudget
  · exact profile_lt_of_searched (k := 7) (by decide) (by norm_num) width_checks24 (reps := [12])
      (by decide +kernel) (by simpa using coreSearch24_12) (fun j _ => hH₀ j)
      (by norm_num [height, rankExcess, scaleFloor, anchor])
      (by norm_num [height, rankExcess, scaleFloor, anchor])
      (by norm_num [height, rankExcess, scaleFloor, anchor]) Q hP hclass ha haU hbudget
  · exact profile_lt_of_searched (k := 8) (by decide) (by norm_num) width_checks26 (reps := [2])
      (by decide +kernel) (by simpa using coreSearch26_2) (fun j _ => hH₀ j)
      (by norm_num [height, rankExcess, scaleFloor, anchor])
      (by norm_num [height, rankExcess, scaleFloor, anchor])
      (by norm_num [height, rankExcess, scaleFloor, anchor]) Q hP hclass ha haU hbudget
  · exact profile_lt_of_searched (k := 10) (by decide) (by norm_num) width_checks32 (reps := [4, 8, 16])
      (by decide +kernel) (by simpa using ⟨coreSearch32_4, coreSearch32_8, coreSearch32_16⟩)
      (fun j _ => hH₀ j)
      (by norm_num [height, rankExcess, scaleFloor, anchor])
      (by norm_num [height, rankExcess, scaleFloor, anchor])
      (by norm_num [height, rankExcess, scaleFloor, anchor]) Q hP hclass ha haU hbudget
  · exact profile_lt_of_searched (k := 12) (by decide) (by norm_num) width_checks38 (reps := [2])
      (by decide +kernel) (by simpa using coreSearch38_2) (fun j _ => hH₀ j)
      (by norm_num [height, rankExcess, scaleFloor, anchor])
      (by norm_num [height, rankExcess, scaleFloor, anchor])
      (by norm_num [height, rankExcess, scaleFloor, anchor]) Q hP hclass ha haU hbudget

end Erdos361.Row20.DeepPrime
