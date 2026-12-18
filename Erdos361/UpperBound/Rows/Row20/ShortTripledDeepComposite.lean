module

public import Erdos361.UpperBound.Rows.Row20.ShortTripledCompositeWidths
public import Erdos361.UpperBound.Rows.Row20.ShortTripledCompositeWidthsLarge
public import Erdos361.UpperBound.Rows.Row20.ShortTripledSearch
public import Erdos361.Certificates.T6TripledWidths.SearchSmall
public import Erdos361.Certificates.T6TripledWidths.Search32
public import Erdos361.Certificates.T6TripledWidths.Search38

import Erdos361.UpperBound.Anchors.A15.TripledHeights
import Mathlib.Tactic.NormNum

/-! # The physical tripled comparison at the composite deep ramp orders

At orders 16, 18, 24, 26, 32 and 38 the target is a multiple of the greatest common divisor
with 420. A unit carries it to one searched representative, and the search sends the core
to a listed key.
-/

@[expose] public section

open Filter
open scoped Pointwise
open OpenMathAgents (sumFinset)

namespace Erdos361.Row20.DeepPrime

open Shared A15 T6 TripledPrime Erdos361.Certificates.T6TripledWidths

/-- The composite deep ramp orders. -/
def compositeOrders : List ℕ := [16, 18, 24, 26, 32, 38]

/-- An actual pair at an order with checked widths, covered targets and searched
representatives implies the anchor cap. -/
theorem profile_le_of_searched {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a t u : ℝ} {e k : ℕ} [NeZero e] (he : e ∈ rampOrders) (hk : (e + 1) / 3 = k + 1)
    (checks : WidthChecks e (height e)) {reps : List ℕ} (hcovered : targetsCovered 420 e reps = true)
    (hsearch : ∀ t ∈ reps, t < e ∧ coreSearch e t k = true)
    (hH₀ : ∀ j : ℕ, 0 < j → 0 ≤ (height e j : ℝ)) (hH : anchor ≤ (height e 1 : ℝ))
    (hH₁ : (height e 1 : ℝ) + 2 * anchor < 1) (hH₂ : (height e 2 : ℝ) + anchor < 1)
    (Q : ActualShortTripledPair U S P a t u e) (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n : ℕ in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (ha : shortStart ≤ a) (haU : a ≤ highStart) (hbudget : 3 * (t + u) ≤ 1 + a) :
    P anchor ≤ benchmark :=
  profile_le_of_covered_core hP ha haU checks hH₀ hH hH₁ hH₂ hcovered hsearch ((ranks he Q).1.trans hk)
    (Finset.mem_add.mpr ⟨0, Q.left_zero, 0, Q.right_zero, zero_add _⟩) Q.omits Q.aperiodic
    (hclass.mono fun _ h => h.1) (Q.labels.mono fun _ h => h.2.1)
    (fun _ hj _ hr => repeated_tail he Q hP (hclass.mono fun _ h => h.2) ha haU hbudget hj hr)

private theorem height_nonneg {e : ℕ} (he : e ∈ compositeOrders) (j : ℕ) : 0 ≤ (height e j : ℝ) := by
  have h : 0 ≤ height e j := by
    unfold height
    split_ifs
    · norm_num
    · simp only [compositeOrders, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact mul_nonneg (Nat.cast_nonneg _) (by norm_num [rankExcess, scaleFloor])
  exact_mod_cast h

/-- The actual composite-order branches of the all-420 ramp tripled gate. -/
theorem profile_le_of_composite {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a t u : ℝ} {e : ℕ} (he : e ∈ compositeOrders) (Q : ActualShortTripledPair U S P a t u e)
    (hP : StandingProfile U S P a) (hclass : ∀ᶠ n : ℕ in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (ha : shortStart ≤ a) (haU : a ≤ highStart) (hbudget : 3 * (t + u) ≤ 1 + a) :
    P anchor ≤ benchmark := by
  have hH₀ := height_nonneg he
  simp only [compositeOrders, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · exact profile_le_of_searched (k := 4) (by decide) (by norm_num) width_checks16 (reps := [4, 8])
      (by decide +kernel) (by simpa using ⟨coreSearch16_4, coreSearch16_8⟩) (fun j _ => hH₀ j)
      (by norm_num [height, rankExcess, scaleFloor, anchor])
      (by norm_num [height, rankExcess, scaleFloor, anchor])
      (by norm_num [height, rankExcess, scaleFloor, anchor]) Q hP hclass ha haU hbudget
  · exact profile_le_of_searched (k := 5) (by decide) (by norm_num) width_checks18 (reps := [6])
      (by decide +kernel) (by simpa using coreSearch18_6) (fun j _ => hH₀ j)
      (by norm_num [height, rankExcess, scaleFloor, anchor])
      (by norm_num [height, rankExcess, scaleFloor, anchor])
      (by norm_num [height, rankExcess, scaleFloor, anchor]) Q hP hclass ha haU hbudget
  · exact profile_le_of_searched (k := 7) (by decide) (by norm_num) width_checks24 (reps := [12])
      (by decide +kernel) (by simpa using coreSearch24_12) (fun j _ => hH₀ j)
      (by norm_num [height, rankExcess, scaleFloor, anchor])
      (by norm_num [height, rankExcess, scaleFloor, anchor])
      (by norm_num [height, rankExcess, scaleFloor, anchor]) Q hP hclass ha haU hbudget
  · exact profile_le_of_searched (k := 8) (by decide) (by norm_num) width_checks26 (reps := [2])
      (by decide +kernel) (by simpa using coreSearch26_2) (fun j _ => hH₀ j)
      (by norm_num [height, rankExcess, scaleFloor, anchor])
      (by norm_num [height, rankExcess, scaleFloor, anchor])
      (by norm_num [height, rankExcess, scaleFloor, anchor]) Q hP hclass ha haU hbudget
  · exact profile_le_of_searched (k := 10) (by decide) (by norm_num) width_checks32 (reps := [4, 8, 16])
      (by decide +kernel) (by simpa using ⟨coreSearch32_4, coreSearch32_8, coreSearch32_16⟩)
      (fun j _ => hH₀ j)
      (by norm_num [height, rankExcess, scaleFloor, anchor])
      (by norm_num [height, rankExcess, scaleFloor, anchor])
      (by norm_num [height, rankExcess, scaleFloor, anchor]) Q hP hclass ha haU hbudget
  · exact profile_le_of_searched (k := 12) (by decide) (by norm_num) width_checks38 (reps := [2])
      (by decide +kernel) (by simpa using coreSearch38_2) (fun j _ => hH₀ j)
      (by norm_num [height, rankExcess, scaleFloor, anchor])
      (by norm_num [height, rankExcess, scaleFloor, anchor])
      (by norm_num [height, rankExcess, scaleFloor, anchor]) Q hP hclass ha haU hbudget

end Erdos361.Row20.DeepPrime
