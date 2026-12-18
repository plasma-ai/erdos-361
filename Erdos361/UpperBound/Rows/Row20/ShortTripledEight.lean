module

public import Erdos361.UpperBound.Rows.Row20.ShortTripledEightKernel

import Erdos361.UpperBound.Anchors.A15.TripledTails
import Erdos361.UpperBound.Rows.Row2.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The order-eight gate on the ramp -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Row20

open Shared A15

private theorem oddPairs_fill_even (r s : ZMod 8) (hr : (4 : ZMod 8) * r = 4)
    (hs : (4 : ZMod 8) * s = 4) (hne : r ≠ s) (hcomp : r + s ≠ 4) :
    ({2, 6} : Finset (ZMod 8)) ⊆ ({r, s} : Finset (ZMod 8)) + {r, s} := by
  have h : ∀ r s : ZMod 8, (4 : ZMod 8) * r = 4 → (4 : ZMod 8) * s = 4 → r ≠ s → r + s ≠ 4 →
      ({2, 6} : Finset (ZMod 8)) ⊆ ({r, s} : Finset (ZMod 8)) + {r, s} := by decide +kernel
  exact h r s hr hs hne hcomp

private theorem fineTails_of_thin_zero {S : AddSubmonoid ℕ} {n x T V : ℕ} {u : ℝ} {r s : ZMod 8}
    (thin : EightThinZero S n x T V r s) (hx : x ∈ S) (hdiv : 8 ∣ x)
    (hxU : 500 * x ≤ 21 * n) (hbudget : 3 * (T + V) + 1 ≤ n + x)
    (hV : (V : ℝ) ≤ (u + 1 / 1000) * n)
    (hr : (4 : ZMod 8) * r = 4) (hs : (4 : ZMod 8) * s = 4) (hne : r ≠ s) (hcomp : r + s ≠ 4)
    (hfine : EightFineZero S n) :
    EightFineTails S n ({0, r, s} : Finset (ZMod 8)) u := by
  refine ⟨?_, ?_, hfine⟩
  · intro z hz hq hq₀
    have hz' : (2 : ℝ) * n ≤ 5 * z := by linarith only [hz]
    have hz'' : 2 * n ≤ 5 * z := by exact_mod_cast hz'
    have hfit : T + V ≤ z := by omega
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with h | h | h
    · exact (hq₀ h).elim
    · exact pair_tail_of_holes hx (by decide : 0 < 8) hdiv thin.left_r (by simpa using h) hfit
    · exact pair_tail_of_holes hx (by decide : 0 < 8) hdiv thin.left_s (by simpa using h) hfit
  · intro z hz hq
    have hfit' : (2 : ℝ) * V ≤ z := by linarith only [hV, hz]
    have hfit : 2 * V ≤ z := by exact_mod_cast hfit'
    obtain ⟨p, hp, q, hq', hpq⟩ := Finset.mem_add.mp (oddPairs_fill_even r s hr hs hne hcomp hq)
    have hdouble (v : ZMod 8) (hv : v ∈ ({r, s} : Finset (ZMod 8))) :
        windowHoles S x 8 V v + windowHoles S x 8 V v < x / 8 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with h | h
      · simpa only [h] using thin.double_r
      · simpa only [h] using thin.double_s
    have hh : windowHoles S x 8 V p + windowHoles S x 8 V q < x / 8 := by
      have := hdouble p hp
      have := hdouble q hq'
      omega
    exact pair_tail_of_holes hx (by decide : 0 < 8) hdiv hh hpq.symm (by omega)

/-- Every actual order-eight pair falls into one of the checked physical
score comparisons, including when the limiting minimum is zero. -/
theorem ActualOrderEightPair.profile_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a u : ℝ} (Q : ActualOrderEightPair U S u) (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n : ℕ in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (haU : a ≤ highStart) (hu : u ≤ right) : P anchor ≤ benchmark := by
  have hclass' := hclass.mono fun _ h => h.1
  obtain ⟨hb, hX, hcard, hodd, -⟩ := Q.orderEight_labels hclass'
  let x (n : ℕ) := leastPositive (S n)
  have hn : ∀ᶠ n : ℕ in U, (n : ZMod 8) = 4 := Q.labels.mono fun _ hn => hn.2.1.trans hb
  have hmod : ∀ᶠ n : ℕ in U, (x n : ZMod 8) = 0 :=
    Q.labels.mono fun _ hn => (ZMod.natCast_eq_zero_iff _ _).mpr hn.1
  have hx₀ : ∀ᶠ n : ℕ in U, 0 < x n := hclass.mono fun _ h => h.2
  have hPu := hP.scale.eventually (gt_mem_nhds (haU.trans_lt (by norm_num [highStart] : highStart < 21 / 500)))
  have hxU : ∀ᶠ n : ℕ in U, 500 * x n ≤ 21 * n := by
    filter_upwards [hPu, hP.le_atTop (eventually_gt_atTop 0)] with n hpU hn₀
    have hn₀' : (0 : ℝ) < n := by exact_mod_cast hn₀
    have hl := (div_lt_iff₀ hn₀').mp hpU
    exact_mod_cast (show (500 : ℝ) * x n ≤ 21 * n by linarith only [hl])
  have hzero (htail : ∀ᶠ n : ℕ in U, EightZeroTail (S n) n) : P anchor ≤ benchmark :=
    orderEight_profile_le_of_zero_tail hP haU hx₀ hmod hn htail
  rcases hcard with h2 | h3
  · apply hzero
    filter_upwards [hP.omits, hx₀, hxU, hn, Q.labels, Q.budget, Q.finite_excess] with n hom hp hpU hbn hQ hbu hex
    exact orderEight_three_slots_tail hom (Row2.leastPositive_mem hp) hp hQ.1 hpU hbn hbu.2
      (hQ.2.2.1.trans hX) hQ.2.2.2 Q.right_zero h2 hodd hex
  obtain ⟨r, s, hY, hne, hcomp, hr, hs⟩ := Q.exists_orderEight_support hclass' h3
  have hV := Q.larger_limit.eventually (gt_mem_nhds (lt_add_of_pos_right u (by norm_num : (0 : ℝ) < 1 / 1000)))
  have hV' : ∀ᶠ n : ℕ in U, (Q.larger n : ℝ) ≤ (u + 1 / 1000) * n := by
    filter_upwards [hV, hP.le_atTop (eventually_gt_atTop 0)] with n h hn₀
    have hn₀' : (0 : ℝ) < n := by exact_mod_cast hn₀
    exact ((div_lt_iff₀ hn₀').mp h).le
  have hcases : ∀ᶠ n : ℕ in U, EightZeroTail (S n) n ∨
      EightDoubleTails (S n) n ({0, r, s} : Finset (ZMod 8)) ∨
      EightFineTails (S n) n Q.rightLabels u ∧ n < Q.smaller n + 4 * Q.larger n := by
    filter_upwards [hP.omits, hx₀, hxU, hn, Q.labels, Q.budget, Q.finite_excess, hV'] with n hom hp hpU hbn hQ hbu hex hVn
    have hpS := Row2.leastPositive_mem hp
    have hXn := hQ.2.2.1.trans hX
    rcases orderEight_four_slots_tails hom hpS hp hQ.1 hpU hbn hbu.2 hXn (hQ.2.2.2.trans hY)
      hne hr hs hex with hzero' | hdouble | hthin
    · exact Or.inl hzero'
    · refine Or.inr (Or.inl fun z hz hzr => hdouble z ?_ hzr)
      have huₙ := mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α := ℝ) n)
      norm_num [right] at huₙ
      exact_mod_cast (show (2 : ℝ) * Q.larger n ≤ z by linarith only [hVn, huₙ, hz])
    · rcases hthin.zero_tail_split hpS hp hQ.1 hpU hbu.2 hXn with hzero' | hfine
      · exact Or.inl hzero'
      · refine Or.inr (Or.inr ⟨?_, hthin.height⟩)
        rw [hY]
        exact fineTails_of_thin_zero hthin hpS hQ.1 hpU hbu.2 hVn hr hs hne hcomp hfine
  rcases Ultrafilter.eventually_or.mp hcases with hzero' | hother
  · exact hzero hzero'
  rcases Ultrafilter.eventually_or.mp hother with hdouble | hfine
  · exact orderEight_profile_le_of_double_tails hP hr hs hne hcomp hn hdouble
  have hu₀ : (1 / 5 : ℝ) ≤ u := by
    apply ge_of_tendsto Q.larger_limit
    filter_upwards [hfine, Q.budget, hP.le_atTop (eventually_gt_atTop 0)] with n h hb' hn₀
    have hn₀' : (0 : ℝ) < n := by exact_mod_cast hn₀
    have hle : (n : ℝ) ≤ 5 * Q.larger n := by exact_mod_cast (show n ≤ 5 * Q.larger n by omega)
    exact (le_div_iff₀ hn₀').mpr (by linarith only [hle])
  exact Q.profile_le_of_fine_tails hP hclass' hu₀ hu h3 (hfine.mono fun _ h => h.1)

namespace Joint

/-- Every actual order-eight ramp pair falls into one of the checked physical score comparisons. -/
theorem rampOrderEightGate : RampOrderEightGate := by
  intro U S P a t u hP hclass _ haU _ _ _ hu _ Q
  exact Q.orderEight.profile_le hP hclass haU hu

/-- The comparison at higher orders suffices for the ramp on multiples of 420. -/
theorem RampTripledGate.of_deep (hdeep : DeepTripledGate) : RampTripledGate :=
  RampTripledGate.of_reduced (ReducedRampTripledGate.of_deep_and_eight hdeep rampOrderEightGate)

end Joint

end Erdos361.Row20
