module

public import Erdos361.UpperBound.Shared.Basic
import all Erdos361.Exact.SevenProfileMid
import Erdos361.UpperBound.Anchors.A10.Fourfold
import Erdos361.UpperBound.General.SaturatedPair
import Erdos361.UpperBound.Rows.Row2.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Middle minima on the order-seven ramp

A small retained prefix forces the last two windows to saturate.
Labels seen in both windows have more room than the other labels.
At the switch `3a = s` these extra sites exactly balance the cost of
including the label in the shorter window.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

private theorem seven_range_pair_count {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {s a : ℝ} {e : ℕ} {A B : Finset (ZMod e)} {x T V : ℕ → ℕ}
    (hP : StandingProfile U S P a) (ha : 0 ≤ a) (has : 2 * a ≤ s)
    (he : 0 < e) (hAB : A ⊆ B)
    (hT : Tendsto (fun n => (T n : ℝ) / n) U (𝓝 (s - a)))
    (hV : Tendsto (fun n => (V n : ℝ) / n) U (𝓝 s))
    (hsat : ∀ᶠ n in U, SaturatedWindowPair (S n) n (x n) (T n) (V n) e A B) :
    (e : ℝ) * P s ≤ A.card * (s - 2 * a) + B.card * a := by
  classical
  let _ : NeZero e := ⟨he.ne'⟩
  have hs : 0 ≤ s := by linarith
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile U (S := S) hs e
  have hbound (r : ZMod e) : μ r ≤ (if r ∈ A then s - 2 * a else 0) +
      (if r ∈ B then a else 0) := by
    by_cases hr : 0 < μ r
    · obtain ⟨hupper, hlower⟩ := labelPacking he hP hs hL hr
      by_cases h : r ∈ A
      · rw [ite_eq_left h, ite_eq_left (hAB h)]
        linarith
      have hB := seven_label_mem (x := x) (A := B) hL hr hV
        (hsat.mono fun _ hn => ⟨hn.orderDvd, hn.longProjection⟩) (by linarith)
      have hmin : s - a ≤ lam r :=
        le_of_not_gt fun hlt => h (seven_label_mem (x := x) hL hr hT
          (hsat.mono fun _ hn => ⟨hn.orderDvd, hn.shortProjection⟩) hlt)
      rw [ite_eq_right h, ite_eq_left hB]
      linarith
    · split_ifs <;> linarith
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun r _ => hbound r
  rw [sum_labelMass hP.toIsProfile hL, Finset.sum_add_distrib, ← Finset.sum_filter,
    ← Finset.sum_filter, show (Finset.univ.filter (· ∈ A)) = A by ext; simp,
    show (Finset.univ.filter (· ∈ B)) = B by ext; simp] at hsum
  simpa only [Finset.sum_const, nsmul_eq_mul] using hsum

private theorem seven_range_pair_impossible {s a e u v : ℝ} (hl : 8 / 27 ≤ s)
    (ha : 17 / 200 ≤ a) (ha' : a < 2 * ((2 * s - 1 / 6) / 7))
    (he : 7 ≤ e) (hu : 1 ≤ u) (huv : u ≤ v) (hrank : 2 * (u + v) = e + 1)
    (hm : e * ((2 * s - 1 / 6) / 7) ≤ u * (s - 2 * a) + v * a) : False := by
  have hr := congrArg (fun t : ℝ => t * a) hrank
  rcases le_total (3 * a) s with h | h
  · have hu' : u ≤ (e + 1) / 4 := by linarith
    have hprod := mul_le_mul_of_nonneg_right hu' (sub_nonneg.mpr h)
    have hlim := mul_le_mul_of_nonneg_left ha (show 0 ≤ e + 1 by linarith)
    have hs := mul_le_mul_of_nonneg_left hl (show 0 ≤ e - 7 by linarith)
    linarith
  · have hprod := mul_le_mul_of_nonpos_right hu (sub_nonpos.mpr h)
    have hlim := mul_le_mul_of_nonneg_left ha'.le (show 0 ≤ e - 5 by linarith)
    linarith

/-- For middle minima the two windows cannot hold the ramp mass when
the retained prefix leaves more than half a period uncovered. -/
theorem seven_range_mid {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {s a : ℝ} (hP : StandingProfile U S P a)
    (hx : ∀ᶠ n in U, 0 < leastPositive (S n)) (hd : ∀ᶠ n in U, 60 ∣ n)
    (hl : 8 / 27 ≤ s) (hu : s ≤ 256 / 825) (hm : (2 * s - 1 / 6) / 7 ≤ P s)
    (ha : 17 / 200 ≤ a) (ha' : a < 2 * ((2 * s - 1 / 6) / 7))
    (hp : P (s - 2 * a) + a / 2 < (2 * s - 1 / 6) / 7) : False := by
  have heven : ∀ᶠ n : ℕ in U, Even n :=
    hd.mono fun _ hn => even_iff_two_dvd.mpr ((by decide : 2 ∣ 60).trans hn)
  have hperiod := Row2.minimumPeriod hP hx (by linarith)
  have hsum : windowMass P a (s - a) + windowMass P a s =
      a / 2 + (P s - P (s - 2 * a) - a / 2) := by
    unfold windowMass
    rw [show s - a - a = s - 2 * a by ring]
    ring
  obtain ⟨e, _, A, B, T, V, _, _, he, _, _, _, hzero, hAB, _, hrank, _, hT, hV, _, hsat⟩ :=
    saturatedWindowPair_profile hP heven hperiod (by linarith) (by linarith) (by linarith)
      hsum (by linarith)
  obtain ⟨n, hn, hn'⟩ := (hd.and hsat).exists
  have h7 := A10.seven_le_of_not_dvd_sixty he fun h => hn'.2.1.targetNotDvd (h.trans hn)
  have hbound := seven_range_pair_count hP (by linarith) (by linarith) he hAB hT hV
    (x := fun n => leastPositive (S n)) (hsat.mono fun _ hn => hn.2.1)
  refine seven_range_pair_impossible hl ha ha' (by exact_mod_cast h7 : (7 : ℝ) ≤ e) (u := A.card)
    (v := B.card) ?_ ?_ ?_ ((mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg e)).trans hbound)
  · exact_mod_cast (Finset.card_pos.mpr ⟨0, hzero⟩ : 1 ≤ A.card)
  · exact_mod_cast Finset.card_le_card hAB
  · exact_mod_cast hrank

end Erdos361.Reciprocal
