module

public import Erdos361.UpperBound.Rows.Row3.EightGate
import Erdos361.UpperBound.Rows.Row3.EightThin
import Erdos361.UpperBound.Rows.Row2.Basic
import Erdos361.UpperBound.Rows.Row20.ShortTripledEightWidths
import Erdos361.UpperBound.Outer.Rows
import Erdos361.UpperBound.Shared.Receiver
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Row 3: the order-eight tripled gate -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Row3

open Shared A15

/-- The physical comparisons for the four occupied slots bound the row prefix. -/
theorem eightFourSlots : EightFourSlots := by
  intro U S P a u Q hP hclass ha₀ ha' _ hu hcard hfinite
  let x (n : ℕ) := leastPositive (S n)
  let C (n : ℕ) := ⌊67 / 220 * (n : ℝ)⌋₊
  have h420 : ∀ᶠ n : ℕ in U, 420 ∣ n := hclass.mono fun _ h => (by norm_num : 420 ∣ 60060).trans h.1
  obtain ⟨hb, hX, -, -, hcomp4⟩ := Q.orderEight_labels h420
  obtain ⟨r, s, hY, hne, hcomp, hr, hs⟩ := Q.exists_orderEight_support h420 hcard
  have hn : ∀ᶠ n : ℕ in U, (n : ZMod 8) = 4 := Q.labels.mono fun _ h => h.2.1.trans hb
  have hscale : ∀ᶠ n : ℕ in U, 5 * (n + x n) ≤ 6 * n := by
    filter_upwards [hP.scale.eventually (gt_mem_nhds (by linarith : a < 1 / 5)),
      hP.le_atTop (eventually_gt_atTop 0)] with n h hn₀
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn₀
    have h' := (div_lt_iff₀ hn').mp h
    exact_mod_cast (show (5 : ℝ) * (n + x n) ≤ 6 * n by linarith)
  have hcases : ∀ᶠ n : ℕ in U,
      (∀ z : ℕ, Q.smaller n + Q.larger n ≤ z → (z : ZMod 8) = 0 → z ∈ S n) ∨
      (∀ z : ℕ, 2 * Q.larger n ≤ z → (z : ZMod 8) ∈ ({0, r, s} : Finset (ZMod 8)) + {0, r, s} →
        z ∈ S n) ∨
      Row26.ThinTails (S n) n (Q.smaller n) (Q.larger n) r s ∧
        2 * (n + x n) ≤ 9 * Q.larger n ∧
        x n / 8 ≤ 2 * windowHoles (S n) (x n) 8 (Q.larger n) 0 := by
    filter_upwards [hP.omits, hclass, hscale, hn, Q.labels, Q.budget, Q.finite_excess] with
      n hom hc hx hbn hl hbu hex
    have hpS := Row2.leastPositive_mem hc.2
    have hXn := hl.2.2.1.trans hX
    rcases orderEight_four_slots_tails hom hpS hc.2 hl.1 hbn hbu.1 hXn (hl.2.2.2.trans hY)
      hne hr hs hex with h | h | ⟨thin, hcut, hzero⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · have hbud := hbu.2
      dsimp only [x] at hx ⊢
      exact Or.inr (Or.inr ⟨eight_thin_tails thin hpS hc.2 hl.1 hbu.1 (by omega) (by omega)
        hXn hr hs hne hcomp, by omega, hzero⟩)
  rcases Ultrafilter.eventually_or.mp hcases with hzero | hother
  · have hz : P (67 / 220) ≤ 383 / 7040 := by
      apply profile_le_of_eight_zero_tail hP ha₀ hn
      intro ε hε
      have hscale := hP.scale.eventually (gt_mem_nhds (by linarith : a < 19 / 440 + 3 * ε))
      filter_upwards [hzero, Q.budget, hscale, hP.le_atTop (eventually_gt_atTop 0)] with n h hz hs hn₀ z hq hh
      rw [one_mul] at hq
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn₀
      have hs' := (div_lt_iff₀ hn').mp hs
      have hbud : (3 : ℝ) * ((Q.smaller n : ℝ) + Q.larger n) + 1 ≤ n + x n := by exact_mod_cast hz.2
      exact h z (by exact_mod_cast (show (Q.smaller n : ℝ) + Q.larger n ≤ z by linarith)) hq
    linarith
  rcases Ultrafilter.eventually_or.mp hother with hdouble | hthin
  · have hd : P (67 / 220) ≤ 91 / 1760 := by
      apply profile_le_of_eight_double_tails hP ha₀ hr hs hne hcomp hn
      filter_upwards [hdouble, hfinite] with n hd hf z hz hh
      have hV : (Q.larger n : ℝ) ≤ 67 / 220 * (n : ℝ) :=
        (Nat.cast_le.mpr hf.1).trans (Nat.floor_le (by positivity))
      exact hd z (by exact_mod_cast (show (2 : ℝ) * Q.larger n ≤ z by linarith)) hz
    linarith
  have hlo : 2 * (1 + a) / 9 ≤ u := by
    have h := le_of_tendsto_of_tendsto ((tendsto_const_nhds.add hP.scale).const_mul 2)
      (Q.larger_limit.const_mul 9) (by
        filter_upwards [hthin, hP.le_atTop (eventually_gt_atTop 0)] with n ht hn₀
        have hn' : (0 : ℝ) < n := by exact_mod_cast hn₀
        have hl : (2 : ℝ) * ((n : ℝ) + x n) ≤ 9 * Q.larger n := by exact_mod_cast ht.2.1
        simpa only [add_div, div_self hn'.ne', mul_div_assoc] using div_le_div_of_nonneg_right hl hn'.le)
    linarith
  have hgap : ∀ᶠ n : ℕ in U, C n + (Q.smaller n + Q.larger n) ≤ n ∧
      C n + 2 * Q.larger n ≤ n ∧ 5 * C n ≤ 3 * n := by
    filter_upwards [Q.budget, hfinite] with n hb hf
    have hC := Nat.floor_le (show (0 : ℝ) ≤ 67 / 220 * (n : ℝ) by positivity)
    change (C n : ℝ) ≤ 67 / 220 * (n : ℝ) at hC
    have hCn : 220 * C n ≤ 67 * n := by
      exact_mod_cast (show (220 : ℝ) * C n ≤ 67 * (n : ℝ) by linarith)
    have hV : Q.larger n ≤ C n := hf.1
    have hTV := hb.1
    omega
  have hno : (4 : ZMod 8) ∉ Q.rightLabels := by simpa only [sub_zero] using hcomp4 0 Q.right_zero
  have hlate : ∀ᶠ n : ℕ in U, ∀ z ∈ labelMembers (S n) (C n) 8 4, Q.larger n ≤ z := by
    filter_upwards [Q.labels] with n hl z hz
    by_contra! hbad
    have hzM := Shared.mem_labelMembers.mp hz
    have hzP := natCast_mem_rowResidues (x := x n) hzM.2.1 hbad.le
    have hrow : (z : ZMod 8) ∈ Q.rightLabels := by
      rw [← hl.2.2.2]
      exact Finset.mem_image.mpr ⟨_, hzP, ZMod.cast_natCast hl.1 z⟩
    exact hno (hzM.2.2 ▸ hrow)
  have hholes : ∀ᶠ n : ℕ in U, x n ∈ S n ∧ 0 < x n ∧ 8 ∣ x n ∧ Q.larger n ≤ C n ∧
      x n / 8 ≤ 2 * windowHoles (S n) (x n) 8 (Q.larger n) 0 := by
    filter_upwards [hclass, Q.labels, hfinite, hthin] with n hc hl hf ht
    exact ⟨Row2.leastPositive_mem hc.2, hc.2, hl.1, hf.1, ht.2.2⟩
  have h := profile_le_of_eight_thin_tails hP (by norm_num) (by norm_num) hu hlo hr hs hne hcomp hn
    Q.larger_limit hgap (hthin.mono fun _ ht => ht.1) hlate hholes
  linarith

/-- The order-eight case of the finite tripled gate on the full small-scale range. -/
theorem eightGate : EightGate :=
  eightGate_of_four_slots eightFourSlots

end Erdos361.Row3
