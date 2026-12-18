module

public import Erdos361.Exact.TenSideLowestData
import Erdos361.UpperBound.Anchors.A15.TripledTailLimits
import Erdos361.UpperBound.Rows.Row2.Basic
import Erdos361.UpperBound.Rows.Row3.EightThin
import Erdos361.UpperBound.Rows.Row3.EightZero
import Erdos361.UpperBound.Rows.Row20.ShortTripledEightWidths
import Erdos361.UpperBound.Rows.Row20.ShortTripledProfile
import Erdos361.UpperBound.Outer.Rows
import Erdos361.UpperBound.Shared.KneserQuotient
import Erdos361.UpperBound.Shared.Receiver
import Erdos361.UpperBound.Shared.Triples
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The order-eight tripled pair at the end of the order-ten plateau -/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Erdos361.Reciprocal.TenSideLowest

open Shared A15

/-- Three occupied slots give a zero tail. With four slots the zero, double
and thin tail estimates all give strict bounds at the plateau endpoint. -/
private theorem profile_lt_of_eight {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a u : ℝ} (Q : Row20.ActualOrderEightPair U S u) (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n in U, 60060 ∣ n ∧ 0 < leastPositive (S n)) (ha₀ : 0 ≤ a)
    (ha' : a ≤ 19 / 440) (hu : u ≤ 67 / 220)
    (hcut : ∀ᶠ n : ℕ in U, Q.larger n ≤ ⌊67 / 220 * (n : ℝ)⌋₊) :
    P (67 / 220) < 3 / 55 := by
  let x (n : ℕ) := leastPositive (S n)
  let C (n : ℕ) := ⌊67 / 220 * (n : ℝ)⌋₊
  have h420 : ∀ᶠ n : ℕ in U, 420 ∣ n := hclass.mono fun _ h => (by decide : 420 ∣ 60060).trans h.1
  obtain ⟨hb, hX, hcard, -, hcomp4⟩ := Q.orderEight_labels h420
  have hn : ∀ᶠ n : ℕ in U, (n : ZMod 8) = 4 := Q.labels.mono fun _ h => h.2.1.trans hb
  have hzero_tail (htail : ∀ᶠ n : ℕ in U,
      ∀ z : ℕ, Q.smaller n + Q.larger n ≤ z → (z : ZMod 8) = 0 → z ∈ S n) :
      P (67 / 220) < 3 / 55 := by
    refine lt_of_le_of_lt (Row3.profile_le_of_eight_zero_tail hP ha₀ hn ?_) (by norm_num)
    intro ε hε
    have hscale := hP.scale.eventually (gt_mem_nhds (by linarith : a < 19 / 440 + 3 * ε))
    filter_upwards [htail, Q.budget, hscale, hP.le_atTop (eventually_gt_atTop 0)] with
      n h hz hs hn₀ z hq hh
    rw [one_mul] at hq
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn₀
    have hs' := (div_lt_iff₀ hn').mp hs
    have hbud : (3 : ℝ) * ((Q.smaller n : ℝ) + Q.larger n) + 1 ≤ n + x n := by exact_mod_cast hz.2
    exact h z (by exact_mod_cast (show (Q.smaller n : ℝ) + Q.larger n ≤ z by linarith)) hq
  rcases hcard with hcard | hcard
  · apply hzero_tail
    filter_upwards [hclass, Q.labels, Q.budget, Q.finite_excess] with n hc hl hbu hex
    exact Row26.three_slots_zero_tail (Row2.leastPositive_mem hc.2) hc.2 hl.1 hbu.1
      (hl.2.2.1.trans hX) hl.2.2.2 hcard hex
  obtain ⟨r, s, hY, hne, hcomp, hr, hs⟩ := Q.exists_orderEight_support h420 hcard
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
    rcases Row3.orderEight_four_slots_tails hom hpS hc.2 hl.1 hbn hbu.1 hXn (hl.2.2.2.trans hY)
      hne hr hs hex with h | h | ⟨thin, hcut, hzero⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · have hbud := hbu.2
      dsimp only [x] at hx ⊢
      exact Or.inr (Or.inr ⟨Row3.eight_thin_tails thin hpS hc.2 hl.1 hbu.1 (by omega) (by omega)
        hXn hr hs hne hcomp, by omega, hzero⟩)
  rcases Ultrafilter.eventually_or.mp hcases with hzero | hother
  · exact hzero_tail hzero
  rcases Ultrafilter.eventually_or.mp hother with hdouble | hthin
  · have hd : P (67 / 220) ≤ 91 / 1760 := by
      apply Row3.profile_le_of_eight_double_tails hP ha₀ hr hs hne hcomp hn
      filter_upwards [hdouble, hcut] with n hd hf z hz hh
      have hV : (Q.larger n : ℝ) ≤ 67 / 220 * (n : ℝ) :=
        (Nat.cast_le.mpr hf).trans (Nat.floor_le (by positivity))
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
    filter_upwards [Q.budget, hcut] with n hb hf
    have hC := Nat.floor_le (show (0 : ℝ) ≤ 67 / 220 * (n : ℝ) by positivity)
    change (C n : ℝ) ≤ 67 / 220 * (n : ℝ) at hC
    have hCn : 220 * C n ≤ 67 * n := by
      exact_mod_cast (show (220 : ℝ) * C n ≤ 67 * (n : ℝ) by linarith)
    have hV : Q.larger n ≤ C n := hf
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
    filter_upwards [hclass, Q.labels, hcut, hthin] with n hc hl hf ht
    exact ⟨Row2.leastPositive_mem hc.2, hc.2, hl.1, hf, ht.2.2⟩
  have h := Row3.profile_le_of_eight_thin_tails hP (by norm_num) (by norm_num) hu hlo
    hr hs hne hcomp hn Q.larger_limit hgap (hthin.mono fun _ ht => ht.1) hlate hholes
  linarith

/-- A finite excess at the rate `1791/5000` supplies an order-eight pair
at the rate `179/500`, contradicting equality of the profile. -/
theorem eightGate : EightGate := by
  classical
  intro U S P a hP hclass ha ha' hm η hη
  let x (n : ℕ) := leastPositive (S n)
  let good (n T V : ℕ) : Prop :=
    T ≤ V ∧ V ≤ ⌊67 / 220 * (n : ℝ)⌋₊ ∧ 3 * (T + V) + 1 ≤ n + x n ∧
      ActualTripledQuotient (S n) n (x n) 8 T V ∧
      (179 / 500 : ℝ) * x n < (rowResidues (S n) (x n) T).card + (rowResidues (S n) (x n) V).card
  have hsymm {n T V : ℕ} (h : ActualTripledQuotient (S n) n (x n) 8 T V) :
      ActualTripledQuotient (S n) n (x n) 8 V T := by
    have hcomm {d : ℕ} (A B : Finset (ZMod d)) : tripled A B = tripled B A := by
      unfold tripled
      rw [add_comm A B]
    unfold ActualTripledQuotient at h ⊢
    simpa only [hcomm (rowResidues (S n) (x n) T) (rowResidues (S n) (x n) V),
      hcomm ((rowResidues (S n) (x n) T).image (ZMod.cast : ZMod (x n) → ZMod 8))
        ((rowResidues (S n) (x n) V).image (ZMod.cast : ZMod (x n) → ZMod 8))] using h
  suffices hgood : ∀ᶠ n : ℕ in U, ¬ ∃ T V, good n T V by
    filter_upwards [hgood] with n hn T V hT hV hbud hQ
    by_contra! hviol
    have hlow : (179 / 500 : ℝ) * x n < (rowResidues (S n) (x n) T).card +
        (rowResidues (S n) (x n) V).card := by
      exact (mul_le_mul_of_nonneg_right (by linarith only [hη] :
        (179 / 500 : ℝ) ≤ 1791 / 5000 + η) (Nat.cast_nonneg _)).trans_lt hviol
    rcases le_total T V with h | h
    · exact hn ⟨T, V, h, hV, hbud, hQ, hlow⟩
    · exact hn ⟨V, T, h, hT, by simpa only [add_comm V T] using hbud, hsymm hQ,
        by simpa only [add_comm ((rowResidues (S n) (x n) V).card : ℝ)] using hlow⟩
  by_contra hnot
  have hbad : ∀ᶠ n : ℕ in U, ∃ T V, good n T V := by
    simpa only [not_not] using (Ultrafilter.eventually_not.mpr hnot)
  let T (n : ℕ) := if h : ∃ T V, good n T V then h.choose else 0
  have hT : ∀ᶠ n : ℕ in U, ∃ V, good n (T n) V := by
    filter_upwards [hbad] with n hn
    rw [show T n = hn.choose from dite_eq_left hn]
    exact hn.choose_spec
  let V (n : ℕ) := if h : ∃ V, good n (T n) V then h.choose else 0
  have hgood : ∀ᶠ n : ℕ in U, good n (T n) (V n) := by
    filter_upwards [hT] with n hn
    rw [show V n = hn.choose from dite_eq_left hn]
    exact hn.choose_spec
  obtain ⟨u, -, hu, hlim⟩ := boundedTendsto U (fun n => (V n : ℝ) / n) 0 (67 / 220) (by
    filter_upwards [hgood, hP.le_atTop (eventually_gt_atTop 0)] with n hn hpos
    have hpos' : (0 : ℝ) < n := by exact_mod_cast hpos
    refine ⟨div_nonneg (Nat.cast_nonneg _) hpos'.le, (div_le_iff₀ hpos').mpr ?_⟩
    exact (Nat.le_floor_iff (mul_nonneg (by norm_num) hpos'.le)).mp hn.2.1)
  obtain ⟨b, X, Y, hX, hY, hmiss, haper, hlabels⟩ :=
    exists_fixed_tripled_labels (hgood.mono fun _ h => h.2.2.2.1)
  have hfinite : ∀ᶠ n : ℕ in U, (179 / 500 : ℝ) * x n <
      (rowResidues (S n) (x n) (T n)).card + (rowResidues (S n) (x n) (V n)).card :=
    hgood.mono fun _ h => h.2.2.2.2
  have hslot : 8 * 179 < 500 * (X.card + Y.card) := by
    obtain ⟨n, hn, hlab, hfin⟩ := (hclass.and (hlabels.and hfinite)).exists
    have : NeZero (x n) := ⟨hn.2.ne'⟩
    let π := (ZMod.castHom hlab.1 (ZMod 8)).toAddMonoidHom
    have hrow (W : ℕ) : (rowResidues (S n) (x n) W).card * 8 ≤
        ((rowResidues (S n) (x n) W).image (ZMod.cast : ZMod (x n) → ZMod 8)).card * x n := by
      have h := card_mul_card_le_card_image_mul π (ZMod.castHom_surjective hlab.1)
        (rowResidues (S n) (x n) W)
      simp only [ZMod.card] at h
      exact h
    have hrows := add_le_add (hrow (T n)) (hrow (V n))
    rw [hlab.2.2.1, hlab.2.2.2, ← Nat.add_mul, ← Nat.add_mul] at hrows
    have hfin' : 179 * x n < 500 * ((rowResidues (S n) (x n) (T n)).card +
        (rowResidues (S n) (x n) (V n)).card) := by
      exact_mod_cast (show (179 : ℝ) * x n < 500 * (((rowResidues (S n) (x n) (T n)).card : ℝ) +
        (rowResidues (S n) (x n) (V n)).card) by linarith only [hfin])
    apply Nat.lt_of_mul_lt_mul_right (a := x n)
    rw [mul_assoc 500]
    exact lt_of_lt_of_le (by omega) (Nat.mul_le_mul_left 500 hrows)
  let Q : Row20.ActualOrderEightPair U S u :=
    ⟨T, V, b, X, Y, hX, hY, hmiss, haper, hslot, hlim, hlabels,
      hgood.mono fun _ h => ⟨h.1, h.2.2.1⟩, hfinite⟩
  exact hm.not_lt (profile_lt_of_eight Q hP hclass ha ha' hu (hgood.mono fun _ h => h.2.1))

end Erdos361.Reciprocal.TenSideLowest
