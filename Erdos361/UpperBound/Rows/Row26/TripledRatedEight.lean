module

public import Erdos361.UpperBound.Rows.Row26.TripledRated
import Erdos361.UpperBound.Anchors.A15.TripledTails
import Erdos361.UpperBound.Rows.Row26.TripledRatedEightKernel
import Erdos361.UpperBound.Rows.Row20.ShortTripledEightWidths
import Erdos361.UpperBound.Rows.Row2.Basic
import Erdos361.UpperBound.Shared.Receiver
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The order-eight comparison at all four tripled rates -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Row26

open Shared A15 Row20

private theorem oddPairs_fill_even (r s : ZMod 8) (hr : (4 : ZMod 8) * r = 4)
    (hs : (4 : ZMod 8) * s = 4) (hne : r ≠ s) (hcomp : r + s ≠ 4) :
    ({2, 6} : Finset (ZMod 8)) ⊆ ({r, s} : Finset (ZMod 8)) + {r, s} := by
  have h : ∀ r s : ZMod 8, (4 : ZMod 8) * r = 4 → (4 : ZMod 8) * s = 4 → r ≠ s → r + s ≠ 4 →
      ({2, 6} : Finset (ZMod 8)) ⊆ ({r, s} : Finset (ZMod 8)) + {r, s} := by decide +kernel
  exact h r s hr hs hne hcomp

private theorem rated_thin_tails {S : AddSubmonoid ℕ} {n x T V : ℕ} {r s : ZMod 8}
    (thin : RatedThinZero S n x T V r s) (hx : x ∈ S) (hx₀ : 0 < x) (hdiv : 8 ∣ x)
    (hxU : 500 * x ≤ 21 * n) (hbudget : 3 * (T + V) + 1 ≤ n + x)
    (hX : (rowResidues S x T).image (ZMod.cast : ZMod x → ZMod 8) = {0})
    (hr : (4 : ZMod 8) * r = 4) (hs : (4 : ZMod 8) * s = 4) (hne : r ≠ s) (hcomp : r + s ≠ 4) :
    ThinTailsAt S n T V 400 r s := by
  have hzero : FineZeroAt S n 400 := by
    rcases rated_fine_zero thin.height thin.small_density hx hx₀ hdiv hxU hbudget hX with htail | hfine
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

/-- The three physical tail alternatives give the same score at the lower rates. -/
theorem RatedTripledPair.profile_le_of_rated_eight {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a t u s rate : ℝ} (Q : RatedTripledPair U S P a t u rate 8)
    (hP : StandingProfile U S P a) (hclass : ∀ᶠ n in U, 4620 ∣ n ∧ 0 < leastPositive (S n))
    (hrate : 71 / 200 ≤ rate) (ha₀ : 0 < a) (ha : a ≤ 1 / 25)
    (hs₀ : 133 / 440 ≤ s) (hs₁ : s ≤ 11 / 36) (hu : u ≤ s) : P s ≤ bound s := by
  have h420 := hclass.mono fun _ h => (by decide : 420 ∣ 4620).trans h.1
  have hx₀ := hclass.mono fun _ h => h.2
  have hs₀' : (3 / 10 : ℝ) < s := by linarith only [hs₀]
  have hs₁' : s ≤ (43 / 140 : ℝ) := by linarith only [hs₁]
  have hf : ∀ᶠ n in U, (71 / 200 : ℝ) * (leastPositive (S n) : ℝ) <
      (rowResidues (S n) (leastPositive (S n)) (Q.smaller n)).card +
        (rowResidues (S n) (leastPositive (S n)) (Q.larger n)).card :=
    Q.finite_excess.mono fun n h =>
      (mul_le_mul_of_nonneg_right hrate (Nat.cast_nonneg _)).trans_lt h
  suffices 8 * P s ≤ 7 * s / 2 - 5 / 8 by unfold bound; linarith only [this, hs₁]
  obtain ⟨hb, hX, hcard, hodd, hcomp4⟩ := Q.eight_labels hP ha₀ hrate h420
  let x (n : ℕ) := leastPositive (S n)
  have hn : ∀ᶠ n : ℕ in U, (n : ZMod 8) = 4 := Q.labels.mono fun _ h => h.2.1.trans hb
  have hmod : ∀ᶠ n : ℕ in U, (x n : ZMod 8) = 0 :=
    Q.labels.mono fun _ h => (ZMod.natCast_eq_zero_iff _ _).mpr h.1
  have hpos := hP.le_atTop (eventually_ge_atTop 100)
  have hxU : ∀ᶠ n : ℕ in U, 500 * x n ≤ 21 * n := by
    filter_upwards [hP.scale.eventually (gt_mem_nhds (ha.trans_lt (by norm_num : (1 / 25 : ℝ) < 21 / 500))),
      hpos] with n h hn₀
    have hn₀' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have h' := (div_lt_iff₀ hn₀').mp h
    exact_mod_cast (show (500 : ℝ) * x n ≤ 21 * n by linarith only [h'])
  have hT : Tendsto (fun n : ℕ => (⌊s * n⌋₊ : ℝ) / n) U (𝓝 s) :=
    tendsto_div_of_abs_sub_le hP.le_atTop (Eventually.of_forall (abs_floor_sub_le (by linarith)))
  have hlarge : ∀ᶠ n : ℕ in U, ⌊s * n⌋₊ + 2 * Q.larger n ≤ n := by
    have h := (hT.add (Q.larger_limit.const_mul 2)).eventually
      (gt_mem_nhds (show s + 2 * u < 1 by linarith))
    filter_upwards [h, hpos] with n h hn₀
    have hn₀' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have h' : ((⌊s * n⌋₊ + 2 * Q.larger n : ℕ) : ℝ) / n < 1 := by
      push_cast
      rwa [add_div, mul_div_assoc]
    exact_mod_cast ((div_lt_one hn₀').mp h').le
  have hgap : ∀ᶠ n : ℕ in U, 2 * ⌊s * n⌋₊ + (Q.smaller n + Q.larger n) ≤ n ∧
      4 * ⌊(1 / 4 : ℝ) * n⌋₊ + 2 * x n + (Q.smaller n + Q.larger n) ≤ n + 2 * ⌊s * n⌋₊ ∧
      5 * ⌊s * n⌋₊ ≤ 3 * n := by
    filter_upwards [Q.budget, hxU, hpos] with n hbu hxn hn₀
    have hn' : (100 : ℝ) ≤ n := by exact_mod_cast hn₀
    have hTn := Nat.floor_le (mul_nonneg (by linarith : (0 : ℝ) ≤ s) (Nat.cast_nonneg (α := ℝ) n))
    have hTn' := Nat.lt_floor_add_one (s * n)
    have hLn := Nat.floor_le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) (Nat.cast_nonneg (α := ℝ) n))
    have hbu' : (3 : ℝ) * (Q.smaller n + Q.larger n) + 1 ≤ n + x n := by exact_mod_cast hbu.2
    have hxn' : (500 : ℝ) * x n ≤ 21 * n := by exact_mod_cast hxn
    have hsn := mul_le_mul_of_nonneg_right hs₁' (Nat.cast_nonneg (α := ℝ) n)
    have hsn' := mul_le_mul_of_nonneg_right hs₀'.le (Nat.cast_nonneg (α := ℝ) n)
    refine ⟨?_, ?_, ?_⟩
    · exact_mod_cast (show (2 : ℝ) * ⌊s * n⌋₊ + (Q.smaller n + Q.larger n) ≤ n by
        linarith only [hTn, hbu', hxn', hsn, hn'])
    · exact_mod_cast (show (4 : ℝ) * ⌊(1 / 4 : ℝ) * n⌋₊ + 2 * x n + (Q.smaller n + Q.larger n) ≤
          n + 2 * ⌊s * n⌋₊ by linarith only [hTn', hLn, hbu', hxn', hsn', hn'])
    · exact_mod_cast (show (5 : ℝ) * ⌊s * n⌋₊ ≤ 3 * n by linarith only [hTn, hsn, hn'])
  have hzero (htail : ∀ᶠ n : ℕ in U, ∀ z : ℕ, Q.smaller n + Q.larger n ≤ z →
      (z : ZMod 8) = 0 → z ∈ S n) : 8 * P s ≤ 7 * s / 2 - 5 / 8 := by
    have h := profile_le_of_zeroTail hP (by linarith) hx₀ hmod hn (hgap.mono fun _ h => ⟨h.1, h.2.1⟩)
      htail
    linarith only [h, hs₀']
  rcases hcard with h2 | h3
  · apply hzero
    filter_upwards [hx₀, Q.labels, Q.budget, hf] with n hp hQ hbu hex
    exact rated_three_slots_zero_tail (Row2.leastPositive_mem hp) hp hQ.1 hbu.1 (hQ.2.2.1.trans hX)
      hQ.2.2.2 h2 hex
  have hErase : (Q.rightLabels.erase 0).card = 2 := by rw [Finset.card_erase_of_mem Q.right_zero, h3]
  obtain ⟨r, q, hne, hEq⟩ := Finset.card_eq_two.mp hErase
  have hrr : r ∈ Q.rightLabels.erase 0 := by rw [hEq]; simp
  have hqq : q ∈ Q.rightLabels.erase 0 := by rw [hEq]; simp
  have hY : Q.rightLabels = {0, r, q} := by rw [← Finset.insert_erase Q.right_zero, hEq]
  have hr := hodd r (Finset.mem_erase.mp hrr).2 (Finset.mem_erase.mp hrr).1
  have hq := hodd q (Finset.mem_erase.mp hqq).2 (Finset.mem_erase.mp hqq).1
  have hcomp : r + q ≠ 4 := by
    intro h
    have heq : 4 - r = q := by rw [← h]; ring
    exact hcomp4 r (Finset.mem_erase.mp hrr).2 (heq.symm ▸ (Finset.mem_erase.mp hqq).2)
  have hcases : ∀ᶠ n : ℕ in U,
      (∀ z : ℕ, Q.smaller n + Q.larger n ≤ z → (z : ZMod 8) = 0 → z ∈ S n) ∨
      (∀ z : ℕ, 2 * Q.larger n ≤ z → (z : ZMod 8) ∈ ({0, r, q} : Finset (ZMod 8)) + {0, r, q} →
        z ∈ S n) ∨ ThinTailsAt (S n) n (Q.smaller n) (Q.larger n) 400 r q := by
    filter_upwards [hP.omits, hx₀, hxU, hn, Q.labels, Q.budget, hf] with
      n hom hp hpU hbn hQ hbu hex
    have hpS := Row2.leastPositive_mem hp
    have hXn := hQ.2.2.1.trans hX
    rcases rated_four_slots_tails hom hpS hp hQ.1 hbn hbu.1 hXn (hQ.2.2.2.trans hY) hne hr hq
      hex with h | h | thin
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (rated_thin_tails thin hpS hp hQ.1 hpU hbu.2 hXn hr hq hne hcomp))
  rcases Ultrafilter.eventually_or.mp hcases with hzero' | hother
  · exact hzero hzero'
  rcases Ultrafilter.eventually_or.mp hother with hdouble | hthin
  · have h := profile_le_of_doubleTails hP (by linarith) hu hr hq hne hcomp hn Q.larger_limit hlarge
      hdouble
    linarith only [h, hs₀']
  have hu₀ : (1 / 5 : ℝ) ≤ u := by
    apply ge_of_tendsto Q.larger_limit
    filter_upwards [hthin, Q.budget, hP.le_atTop (eventually_gt_atTop 0)] with n h hb' hn₀
    have hn₀' : (0 : ℝ) < n := by exact_mod_cast hn₀
    have hle : (n : ℝ) ≤ 5 * Q.larger n := by
      exact_mod_cast (show n ≤ 5 * Q.larger n by have := h.height; omega)
    exact (le_div_iff₀ hn₀').mpr (by linarith only [hle])
  have hno : (4 : ZMod 8) ∉ Q.rightLabels := by
    have h := hcomp4 0 Q.right_zero
    rw [sub_zero] at h
    exact h
  have hlate : ∀ᶠ n : ℕ in U, ∀ z ∈ labelMembers (S n) ⌊s * n⌋₊ 8 4, Q.larger n ≤ z := by
    filter_upwards [Q.labels] with n hQ z hz
    by_contra! hbad
    have hzM := Shared.mem_labelMembers.mp hz
    have hzP := natCast_mem_rowResidues (x := x n) hzM.2.1 hbad.le
    have hrow : (z : ZMod 8) ∈ Q.rightLabels := by
      rw [← hQ.2.2.2]
      exact Finset.mem_image.mpr ⟨_, hzP, ZMod.cast_natCast hQ.1 z⟩
    exact hno (hzM.2.2 ▸ hrow)
  exact profile_le_of_thinTailsAt hP hs₀' (by linarith) hu hu₀ hr hq hne hcomp hn
    Q.larger_limit (by
      filter_upwards [hgap, hlarge] with n hg hl
      exact ⟨by omega, hl, hg.2.2⟩) hthin hlate

end Erdos361.Row26
