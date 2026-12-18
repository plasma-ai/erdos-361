module

public import Erdos361.UpperBound.Rows.Row20.ShortTripledEightKernel

import Erdos361.UpperBound.Anchors.A15.TripledTails
import Erdos361.UpperBound.Shared.Triples
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Row 26: the physical tails of an order-eight tripled pair

Row 20's slot analysis (`Row20/ShortTripledEightTails.lean`) states
its tails from `2n/5`, which is too late at cutoffs above `3/10`. The same analysis gives the
tails from the pair sum: the zero tail from `T + V` in the three-slot branch and in the dense
four-slot branches, the doubled larger support from `2V`, and in the thin branch the odd tails
from `T + V` and the even tails from `2V`.
-/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Row26

open Shared A15

private theorem orderEight_hole_budget {S : AddSubmonoid ℕ} {x T V : ℕ} (hx : x ∈ S) (hx₀ : 0 < x)
    (hdiv : 8 ∣ x) {Y : Finset (ZMod 8)}
    (hX : (rowResidues S x T).image (ZMod.cast : ZMod x → ZMod 8) = {0})
    (hY : (rowResidues S x V).image (ZMod.cast : ZMod x → ZMod 8) = Y)
    (hex : (179 / 500 : ℝ) * x < (rowResidues S x T).card + (rowResidues S x V).card) :
    (500 : ℝ) * ((windowHoles S x 8 T 0 : ℝ) + (∑ r ∈ Y, windowHoles S x 8 V r : ℕ)) <
      (500 * (1 + (Y.card : ℝ)) - 1432) * ((x / 8 : ℕ) : ℝ) := by
  have hLeft := sum_windowHoles (T := T) hx hx₀ (by decide : 0 < 8) hdiv
  have hRight := sum_windowHoles (T := V) hx hx₀ (by decide : 0 < 8) hdiv
  rw [hX, Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, one_mul] at hLeft
  rw [hY] at hRight
  have hdiv' : (8 : ℝ) * ((x / 8 : ℕ) : ℝ) = x := by exact_mod_cast Nat.mul_div_cancel' hdiv
  rw [Nat.cast_sum]
  nlinarith only [hLeft, hRight, hdiv', hex]

private theorem mixed_odd_forces_height {S : AddSubmonoid ℕ} {n x T V : ℕ} {r : ZMod 8}
    (hom : n ∉ S) (hx : x ∈ S) (hdiv : 8 ∣ x) (hb : (n : ZMod 8) = 4)
    (hr : r ∈ (rowResidues S x V).image (ZMod.cast : ZMod x → ZMod 8)) (hword : (4 : ZMod 8) * r = 4)
    (hholes : windowHoles S x 8 T 0 + windowHoles S x 8 V r < x / 8) : n < T + 4 * V := by
  by_contra! hle
  obtain ⟨q, hq, hqr⟩ := Finset.mem_image.mp hr
  obtain ⟨z, hzS, hzV, rfl⟩ := Row20.exists_row_member hq
  rw [ZMod.cast_natCast hdiv] at hqr
  have hfit : 3 * z ≤ n := by omega
  have hz : ((n - 3 * z : ℕ) : ZMod 8) = (0 : ZMod 8) + r := by
    rw [Nat.cast_sub hfit, Nat.cast_mul, hb, hqr, ← hword]
    norm_num
    ring
  have hfill := pair_tail_of_holes hx (by decide : 0 < 8) hdiv hholes hz (by omega)
  have h3z : 3 * z ∈ S := by simpa [nsmul_eq_mul] using nsmul_mem hzS 3
  exact hom (by simpa [Nat.add_sub_of_le hfit] using S.add_mem h3z hfill)

/-- The three-slot branch has a zero tail from the pair sum: the small zero slot is more than
half full. -/
theorem three_slots_zero_tail {S : AddSubmonoid ℕ} {x T V : ℕ} {Y : Finset (ZMod 8)}
    (hx : x ∈ S) (hx₀ : 0 < x) (hdiv : 8 ∣ x) (hTV : T ≤ V)
    (hX : (rowResidues S x T).image (ZMod.cast : ZMod x → ZMod 8) = {0})
    (hY : (rowResidues S x V).image (ZMod.cast : ZMod x → ZMod 8) = Y) (hcard : Y.card = 2)
    (hex : (179 / 500 : ℝ) * x < (rowResidues S x T).card + (rowResidues S x V).card) :
    ∀ z : ℕ, T + V ≤ z → (z : ZMod 8) = 0 → z ∈ S := by
  have hD := orderEight_hole_budget hx hx₀ hdiv hX hY hex
  rw [hcard] at hD
  norm_num at hD
  have hDN : 500 * (windowHoles S x 8 T 0 + ∑ q ∈ Y, windowHoles S x 8 V q) < 68 * (x / 8) := by
    exact_mod_cast hD
  intro z hz hzr
  have hholes : windowHoles S x 8 T 0 + windowHoles S x 8 T 0 < x / 8 := by omega
  exact pair_tail_of_holes hx (by decide : 0 < 8) hdiv hholes (by simpa using hzr) (by omega)

/-- The four-slot branch splits into a zero tail from the pair sum, a doubled larger support
from `2V`, or two thin zero slots with dense odds. -/
theorem four_slots_tails {S : AddSubmonoid ℕ} {n x T V : ℕ} {r s : ZMod 8}
    (hom : n ∉ S) (hx : x ∈ S) (hx₀ : 0 < x) (hdiv : 8 ∣ x) (hb : (n : ZMod 8) = 4) (hTV : T ≤ V)
    (hX : (rowResidues S x T).image (ZMod.cast : ZMod x → ZMod 8) = {0})
    (hY : (rowResidues S x V).image (ZMod.cast : ZMod x → ZMod 8) = {0, r, s})
    (hne : r ≠ s) (hr : (4 : ZMod 8) * r = 4) (hs : (4 : ZMod 8) * s = 4)
    (hex : (179 / 500 : ℝ) * x < (rowResidues S x T).card + (rowResidues S x V).card) :
    (∀ z : ℕ, T + V ≤ z → (z : ZMod 8) = 0 → z ∈ S) ∨ (∀ z : ℕ, 2 * V ≤ z → (z : ZMod 8) ∈
      ({0, r, s} : Finset (ZMod 8)) + {0, r, s} → z ∈ S) ∨ Row20.EightThinZero S n x T V r s := by
  have hr₀ : r ≠ 0 := by
    intro h
    rw [h, mul_zero] at hr
    exact (by decide : (0 : ZMod 8) ≠ 4) hr
  have hs₀ : s ≠ 0 := by
    intro h
    rw [h, mul_zero] at hs
    exact (by decide : (0 : ZMod 8) ≠ 4) hs
  let φ := x / 8
  let c := windowHoles S x 8 T 0
  let d := windowHoles S x 8 V 0
  let f := windowHoles S x 8 V r
  let g := windowHoles S x 8 V s
  have hcard : ({0, r, s} : Finset (ZMod 8)).card = 3 := by simp [Ne.symm hr₀, Ne.symm hs₀, hne]
  have hsum : (∑ q ∈ ({0, r, s} : Finset (ZMod 8)), windowHoles S x 8 V q) = d + f + g := by
    simp [d, f, g, Ne.symm hr₀, Ne.symm hs₀, hne, add_assoc]
  have hD := orderEight_hole_budget hx hx₀ hdiv hX hY hex
  rw [hcard, hsum] at hD
  norm_num at hD
  have hDN : 500 * (c + (d + f + g)) < 568 * φ := by exact_mod_cast hD
  have hD' : 500 * (c + d + f + g) < 568 * φ := by simpa only [add_assoc] using hDN
  by_cases hall : 2 * d < φ ∧ 2 * f < φ ∧ 2 * g < φ
  · refine Or.inr (Or.inl fun z hz hzr => ?_)
    have hhalf (q : ZMod 8) (hq : q ∈ ({0, r, s} : Finset (ZMod 8))) : 2 * windowHoles S x 8 V q < φ := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with h | h | h <;> rw [h]
      · exact hall.1
      · exact hall.2.1
      · exact hall.2.2
    obtain ⟨q, hq, v, hv, hqv⟩ := Finset.mem_add.mp hzr
    exact pair_tail_of_holes (T := V) (V := V) hx (by decide : 0 < 8) hdiv
      (by have := hhalf q hq; have := hhalf v hv; omega) hqv.symm (by omega)
  have hthin : φ ≤ 2 * d ∨ φ ≤ 2 * f ∨ φ ≤ 2 * g := by omega
  have hmix : c + f < φ ∨ c + g < φ := by omega
  have hcut : n < T + 4 * V := by
    rcases hmix with h | h
    · exact mixed_odd_forces_height (T := T) hom hx hdiv hb (by rw [hY]; simp) hr h
    · exact mixed_odd_forces_height (T := T) hom hx hdiv hb (by rw [hY]; simp) hs h
  by_cases hc : c + c < φ
  · refine Or.inl fun z hz hzr => ?_
    exact pair_tail_of_holes hx (by decide : 0 < 8) hdiv hc (by simpa using hzr) (by omega)
  by_cases hcd : c + d < φ
  · refine Or.inl fun z hz hzr => ?_
    exact pair_tail_of_holes hx (by decide : 0 < 8) hdiv hcd (by simpa using hzr) hz
  have hd : φ ≤ 2 * d := by omega
  have hcount := sum_card_windowFiber (T := T) hx hx₀ hdiv
  rw [hX, Finset.sum_singleton] at hcount
  have hcCount : c + (rowResidues S x T).card = φ := by
    have hle := card_windowFiber_le_div (S := S) (by decide : 0 < 8) hdiv T (0 : ZMod 8)
    dsimp [c, windowHoles, φ]
    omega
  exact Or.inr (Or.inr ⟨hcut, by omega, by omega, by omega, by omega, by omega⟩)

private theorem rated_orderEight_hole_budget {S : AddSubmonoid ℕ} {x T V : ℕ} (hx : x ∈ S) (hx₀ : 0 < x)
    (hdiv : 8 ∣ x) {Y : Finset (ZMod 8)}
    (hX : (rowResidues S x T).image (ZMod.cast : ZMod x → ZMod 8) = {0})
    (hY : (rowResidues S x V).image (ZMod.cast : ZMod x → ZMod 8) = Y)
    (hex : (71 / 200 : ℝ) * x < (rowResidues S x T).card + (rowResidues S x V).card) :
    (50 : ℝ) * ((windowHoles S x 8 T 0 : ℝ) + (∑ r ∈ Y, windowHoles S x 8 V r : ℕ)) <
      (50 * (1 + (Y.card : ℝ)) - 142) * ((x / 8 : ℕ) : ℝ) := by
  have hLeft := sum_windowHoles (T := T) hx hx₀ (by decide : 0 < 8) hdiv
  have hRight := sum_windowHoles (T := V) hx hx₀ (by decide : 0 < 8) hdiv
  rw [hX, Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, one_mul] at hLeft
  rw [hY] at hRight
  have hdiv' : (8 : ℝ) * ((x / 8 : ℕ) : ℝ) = x := by exact_mod_cast Nat.mul_div_cancel' hdiv
  rw [Nat.cast_sum]
  nlinarith only [hLeft, hRight, hdiv', hex]

/-- Two thin zero fibers at the lowest rated threshold. -/
structure RatedThinZero (S : AddSubmonoid ℕ) (n x T V : ℕ) (r s : ZMod 8) : Prop where
  height : n < T + 4 * V
  small_density : 17 * (x / 8) < 50 * (rowResidues S x T).card
  left_r : windowHoles S x 8 T 0 + windowHoles S x 8 V r < x / 8
  left_s : windowHoles S x 8 T 0 + windowHoles S x 8 V s < x / 8
  double_r : windowHoles S x 8 V r + windowHoles S x 8 V r < x / 8
  double_s : windowHoles S x 8 V s + windowHoles S x 8 V s < x / 8

/-- The three-slot branch has a zero tail from the pair sum: the small zero slot is more than
half full. -/
theorem rated_three_slots_zero_tail {S : AddSubmonoid ℕ} {x T V : ℕ} {Y : Finset (ZMod 8)}
    (hx : x ∈ S) (hx₀ : 0 < x) (hdiv : 8 ∣ x) (hTV : T ≤ V)
    (hX : (rowResidues S x T).image (ZMod.cast : ZMod x → ZMod 8) = {0})
    (hY : (rowResidues S x V).image (ZMod.cast : ZMod x → ZMod 8) = Y) (hcard : Y.card = 2)
    (hex : (71 / 200 : ℝ) * x < (rowResidues S x T).card + (rowResidues S x V).card) :
    ∀ z : ℕ, T + V ≤ z → (z : ZMod 8) = 0 → z ∈ S := by
  have hD := rated_orderEight_hole_budget hx hx₀ hdiv hX hY hex
  rw [hcard] at hD
  norm_num at hD
  have hDN : 50 * (windowHoles S x 8 T 0 + ∑ q ∈ Y, windowHoles S x 8 V q) < 8 * (x / 8) := by
    exact_mod_cast hD
  intro z hz hzr
  have hholes : windowHoles S x 8 T 0 + windowHoles S x 8 T 0 < x / 8 := by omega
  exact pair_tail_of_holes hx (by decide : 0 < 8) hdiv hholes (by simpa using hzr) (by omega)

/-- The four-slot branch splits into a zero tail from the pair sum, a doubled larger support
from `2V`, or two thin zero slots with dense odds. -/
theorem rated_four_slots_tails {S : AddSubmonoid ℕ} {n x T V : ℕ} {r s : ZMod 8}
    (hom : n ∉ S) (hx : x ∈ S) (hx₀ : 0 < x) (hdiv : 8 ∣ x) (hb : (n : ZMod 8) = 4) (hTV : T ≤ V)
    (hX : (rowResidues S x T).image (ZMod.cast : ZMod x → ZMod 8) = {0})
    (hY : (rowResidues S x V).image (ZMod.cast : ZMod x → ZMod 8) = {0, r, s})
    (hne : r ≠ s) (hr : (4 : ZMod 8) * r = 4) (hs : (4 : ZMod 8) * s = 4)
    (hex : (71 / 200 : ℝ) * x < (rowResidues S x T).card + (rowResidues S x V).card) :
    (∀ z : ℕ, T + V ≤ z → (z : ZMod 8) = 0 → z ∈ S) ∨ (∀ z : ℕ, 2 * V ≤ z → (z : ZMod 8) ∈
      ({0, r, s} : Finset (ZMod 8)) + {0, r, s} → z ∈ S) ∨ RatedThinZero S n x T V r s := by
  have hr₀ : r ≠ 0 := by
    intro h
    rw [h, mul_zero] at hr
    exact (by decide : (0 : ZMod 8) ≠ 4) hr
  have hs₀ : s ≠ 0 := by
    intro h
    rw [h, mul_zero] at hs
    exact (by decide : (0 : ZMod 8) ≠ 4) hs
  let φ := x / 8
  let c := windowHoles S x 8 T 0
  let d := windowHoles S x 8 V 0
  let f := windowHoles S x 8 V r
  let g := windowHoles S x 8 V s
  have hcard : ({0, r, s} : Finset (ZMod 8)).card = 3 := by simp [Ne.symm hr₀, Ne.symm hs₀, hne]
  have hsum : (∑ q ∈ ({0, r, s} : Finset (ZMod 8)), windowHoles S x 8 V q) = d + f + g := by
    simp [d, f, g, Ne.symm hr₀, Ne.symm hs₀, hne, add_assoc]
  have hD := rated_orderEight_hole_budget hx hx₀ hdiv hX hY hex
  rw [hcard, hsum] at hD
  norm_num at hD
  have hDN : 50 * (c + (d + f + g)) < 58 * φ := by exact_mod_cast hD
  have hD' : 50 * (c + d + f + g) < 58 * φ := by simpa only [add_assoc] using hDN
  by_cases hall : 2 * d < φ ∧ 2 * f < φ ∧ 2 * g < φ
  · refine Or.inr (Or.inl fun z hz hzr => ?_)
    have hhalf (q : ZMod 8) (hq : q ∈ ({0, r, s} : Finset (ZMod 8))) : 2 * windowHoles S x 8 V q < φ := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with h | h | h <;> rw [h]
      · exact hall.1
      · exact hall.2.1
      · exact hall.2.2
    obtain ⟨q, hq, v, hv, hqv⟩ := Finset.mem_add.mp hzr
    exact pair_tail_of_holes (T := V) (V := V) hx (by decide : 0 < 8) hdiv
      (by have := hhalf q hq; have := hhalf v hv; omega) hqv.symm (by omega)
  have hthin : φ ≤ 2 * d ∨ φ ≤ 2 * f ∨ φ ≤ 2 * g := by omega
  have hmix : c + f < φ ∨ c + g < φ := by omega
  have hcut : n < T + 4 * V := by
    rcases hmix with h | h
    · exact mixed_odd_forces_height (T := T) hom hx hdiv hb (by rw [hY]; simp) hr h
    · exact mixed_odd_forces_height (T := T) hom hx hdiv hb (by rw [hY]; simp) hs h
  by_cases hc : c + c < φ
  · refine Or.inl fun z hz hzr => ?_
    exact pair_tail_of_holes hx (by decide : 0 < 8) hdiv hc (by simpa using hzr) (by omega)
  by_cases hcd : c + d < φ
  · refine Or.inl fun z hz hzr => ?_
    exact pair_tail_of_holes hx (by decide : 0 < 8) hdiv hcd (by simpa using hzr) hz
  have hd : φ ≤ 2 * d := by omega
  have hcount := sum_card_windowFiber (T := T) hx hx₀ hdiv
  rw [hX, Finset.sum_singleton] at hcount
  have hcCount : c + (rowResidues S x T).card = φ := by
    have hle := card_windowFiber_le_div (S := S) (by decide : 0 < 8) hdiv T (0 : ZMod 8)
    dsimp [c, windowHoles, φ]
    omega
  exact Or.inr (Or.inr ⟨hcut, by omega, by omega, by omega, by omega, by omega⟩)

private theorem oddPairs_fill_even (r s : ZMod 8) (hr : (4 : ZMod 8) * r = 4)
    (hs : (4 : ZMod 8) * s = 4) (hne : r ≠ s) (hcomp : r + s ≠ 4) :
    ({2, 6} : Finset (ZMod 8)) ⊆ ({r, s} : Finset (ZMod 8)) + {r, s} := by
  have h : ∀ r s : ZMod 8, (4 : ZMod 8) * r = 4 → (4 : ZMod 8) * s = 4 → r ≠ s → r + s ≠ 4 →
      ({2, 6} : Finset (ZMod 8)) ⊆ ({r, s} : Finset (ZMod 8)) + {r, s} := by decide +kernel
  exact h r s hr hs hne hcomp

/-- The tails of the thin four-slot branch: the odd labels from the pair sum, the even labels
`2, 6` from `2V`, and fine zero tails. The larger cutoff stays above a fifth of `n`. -/
structure ThinTails (S : AddSubmonoid ℕ) (n T V : ℕ) (r s : ZMod 8) : Prop where
  odd : ∀ z : ℕ, T + V ≤ z → ((z : ZMod 8) = r ∨ (z : ZMod 8) = s) → z ∈ S
  even : ∀ z : ℕ, 2 * V ≤ z → (z : ZMod 8) ∈ ({2, 6} : Finset (ZMod 8)) → z ∈ S
  zero : Row20.EightFineZero S n
  height : n < T + 4 * V

/-- Two thin zero slots supply the odd and even tails of the dense odd slots, and fine zero
tails from the small triple. An ordinary zero tail is the fine tail of order eight. -/
theorem thinTails_of_thinZero {S : AddSubmonoid ℕ} {n x T V : ℕ} {r s : ZMod 8}
    (thin : Row20.EightThinZero S n x T V r s) (hx : x ∈ S) (hx₀ : 0 < x) (hdiv : 8 ∣ x)
    (hxU : 500 * x ≤ 21 * n) (hbudget : 3 * (T + V) + 1 ≤ n + x)
    (hX : (rowResidues S x T).image (ZMod.cast : ZMod x → ZMod 8) = {0})
    (hr : (4 : ZMod 8) * r = 4) (hs : (4 : ZMod 8) * s = 4) (hne : r ≠ s) (hcomp : r + s ≠ 4) :
    ThinTails S n T V r s := by
  have hzero : Row20.EightFineZero S n := by
    rcases thin.zero_tail_split hx hx₀ hdiv hxU hbudget hX with htail | hfine
    · refine ⟨8, {0}, by decide, dvd_rfl, by decide, by simp, fun q hq => ?_, fun z hz hzF => ?_⟩
      · rw [Finset.mem_singleton.mp hq, ZMod.cast_zero]
      · exact htail z hz (Finset.mem_singleton.mp hzF)
    · exact hfine
  refine ⟨fun z hz hq => ?_, fun z hz hq => ?_, hzero, thin.height⟩
  · rcases hq with h | h
    · exact pair_tail_of_holes hx (by decide : 0 < 8) hdiv thin.left_r (by simpa using h) hz
    · exact pair_tail_of_holes hx (by decide : 0 < 8) hdiv thin.left_s (by simpa using h) hz
  · obtain ⟨p, hp, q, hq', hpq⟩ := Finset.mem_add.mp (oddPairs_fill_even r s hr hs hne hcomp hq)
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

end Erdos361.Row26
