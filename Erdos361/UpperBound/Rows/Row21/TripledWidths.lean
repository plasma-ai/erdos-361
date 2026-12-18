module

public import Erdos361.UpperBound.Rows.Row21.TripledSaturated

import Erdos361.Certificates.Row21Widths.Small
import Erdos361.UpperBound.Anchors.A15.TripledHeights
import Erdos361.UpperBound.Rows.Row2.Basic
import Erdos361.UpperBound.Rows.Row26.Widths
import Erdos361.UpperBound.Rows.T5b.Widths
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The width comparison at the five remaining tripled orders of row 21 -/

@[expose] public section

open Filter Topology
open scoped Pointwise
open OpenMathAgents (sumFinset mem_sumFinset_iff)

namespace Erdos361.Row21

open Shared A15 Certificates Certificates.MovingWidths Certificates.T6TripledWidths

private def fiberRate (e : ℕ) : ℚ := 4 * (e : ℚ) / 11 - ((e + 1) / 3 : ℕ) + 1

private theorem fiberRate_facts {e : ℕ} (he : e ∈ Row21Widths.orders) :
    3 / 2 ≤ fiberRate e ∧ fiberRate e ≤ 2 ∧ Row26.fiberRate e ≤ fiberRate e := by
  have h : ∀ e ∈ Row21Widths.orders,
      3 / 2 ≤ fiberRate e ∧ fiberRate e ≤ 2 ∧ Row26.fiberRate e ≤ fiberRate e := by
    decide +kernel
  exact h e he

private theorem orders_of_mem {e : ℕ} (he : e ∈ Row21Widths.orders) : e ∈ Row26.tripledOrders := by
  have h : ∀ e ∈ Row21Widths.orders, e ∈ Row26.tripledOrders := by decide +kernel
  exact h e he

private theorem listed_target {e n : ℕ} {b : ZMod e} (he : e ∈ Row21Widths.orders)
    (hn : 420 ∣ n) (hb : (n : ZMod e) = b) : ∃ m : ℕ, 4620 ∣ m ∧ (m : ZMod e) = b := by
  have hinv : ∀ e ∈ Row21Widths.orders, ∃ k : Fin 24, (11 : ZMod e) * (k.val : ZMod e) = 1 := by
    decide +kernel
  obtain ⟨k, hk⟩ := hinv e he
  obtain ⟨n, rfl⟩ := hn
  refine ⟨4620 * (k.val * n), dvd_mul_right _ _, ?_⟩
  rw [← hb]
  push_cast
  calc
    (4620 : ZMod e) * ((k.val : ZMod e) * n) =
        420 * (11 * (k.val : ZMod e)) * n := by ring
    _ = 420 * n := by rw [hk, mul_one]

private theorem remaining_ranks {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a t u : ℝ} {e : ℕ} (Q : Row20.ActualShortTripledPair U S P a t u e)
    (he₈ : e ≠ 8) (he₃ : e < 11 ∨ e % 3 ≠ 2) :
    e ∈ Row21Widths.orders ∧ (Q.leftLabels + Q.rightLabels).card = (e + 1) / 3 ∧
      Q.leftLabels.card + Q.rightLabels.card = (Q.leftLabels + Q.rightLabels).card + 1 := by
  rcases Q.ranks with h | ⟨h, -, -⟩ | ⟨h, hcard, hslots⟩
  · exact (he₈ h).elim
  · omega
  have horder : ∀ e ∈ Row20.rampTripledDeepOrders, e < 11 ∨ e % 3 ≠ 2 →
      e ∈ Row21Widths.orders := by decide +kernel
  exact ⟨horder e h he₃, hcard, hslots⟩

private theorem profile_tail {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s t u : ℝ} {e : ℕ} (Q : Row20.ActualShortTripledPair U S P a t u e)
    (hP : StandingProfile U S P a) (hx₀ : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n))
    (ha : 0 < a) (he : e ∈ Row21Widths.orders)
    (hcard : (Q.leftLabels + Q.rightLabels).card = (e + 1) / 3)
    (hslots : Q.leftLabels.card + Q.rightLabels.card = (Q.leftLabels + Q.rightLabels).card + 1)
    (hs : s ≤ 43 / 140) (hb : 3 * (t + u) ≤ 1 + a)
    (hsum : t + u ≤ s + 2 * a ∨ (1 - 3 * s) / 5 ≤ a)
    {k : ℕ} (hk : 0 < k) {r : ZMod e}
    (hr : r ∈ sumFinset (fun _ : Fin k => Q.leftLabels + Q.rightLabels)) :
    ProfileTail U S (1 : ZMod e) r (Row26.tailHeight e k s ((1 - 3 * s) / 5)) := by
  have hx := Row2.minimumPeriod hP hx₀ ha
  have hQ : ∀ᶠ n : ℕ in U, 0 < leastPositive (S n) ∧ e ∣ leastPositive (S n) ∧
      (rowResidues (S n) (leastPositive (S n)) (Q.smaller n)).image
        (ZMod.cast : ZMod (leastPositive (S n)) → ZMod e) = Q.leftLabels ∧
      (rowResidues (S n) (leastPositive (S n)) (Q.larger n)).image
        (ZMod.cast : ZMod (leastPositive (S n)) → ZMod e) = Q.rightLabels := by
    filter_upwards [hx₀, Q.labels] with n hn hQ
    exact ⟨hn, hQ.1, hQ.2.2⟩
  rw [hcard] at hslots
  have hslots' : (Q.leftLabels.card : ℝ) + Q.rightLabels.card = ((e + 1) / 3 : ℕ) + 1 := by
    exact_mod_cast hslots
  let f : ℝ := fiberRate e
  have hf : f = 2 - ((Q.leftLabels.card : ℝ) + Q.rightLabels.card - 4 / 11 * e) := by
    dsimp [f, fiberRate]
    push_cast
    rw [hslots']
    ring
  obtain ⟨hf₁, hf₂, hf₃⟩ := fiberRate_facts he
  have hf₁' : (3 / 2 : ℝ) ≤ f := by
    simpa only [f, Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hf₁
  have hf₂' : f ≤ 2 := by dsimp only [f]; exact_mod_cast hf₂
  have hf₃' : (Row26.fiberRate e : ℝ) ≤ f := by dsimp only [f]; exact_mod_cast hf₃
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hrank : (Q.leftLabels.card : ℝ) + Q.rightLabels.card - 1 ≤ 4 / 11 * e := by linarith
  obtain ⟨-, hshort⟩ := repeated_core_profile_tails Q.order_pos hx hP.le_atTop
    Q.smaller_limit Q.larger_limit Q.left_mass Q.right_mass hQ hrank Q.excess hk hr
  have hshort' := hshort (by
    have hfit := mul_nonneg (sub_nonneg.mpr hk') (show 0 ≤ f - 1 by linarith)
    nlinarith only [hf₁', hfit, congrArg (fun z : ℝ => 2 * (k : ℝ) * z) hf])
  refine ProfileTail.transport hshort' ?_ (fun _ h => h)
  rw [← hf]
  have hbase : t + u - f * a ≤ s + (2 - f) * ((1 - 3 * s) / 5) := by
    rcases hsum with hsum | hA
    · rcases le_total a ((1 - 3 * s) / 5) with hA | hA
      · nlinarith only [hsum, hA, hf₂']
      · nlinarith only [hb, hA, hf₁']
    · nlinarith only [hb, hA, hf₁']
  have hA : 0 ≤ (1 - 3 * s) / 5 := by linarith
  have hk₀ : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  unfold Row26.tailHeight
  split_ifs
  · apply mul_le_mul_of_nonneg_left _ hk₀
    exact hbase.trans (by nlinarith only [mul_nonneg (sub_nonneg.mpr hf₃') hA])
  · have hw : s + (2 - f) * ((1 - 3 * s) / 5) ≤ (1 + (1 - 3 * s) / 5) / 3 := by
      nlinarith only [mul_nonneg (show 0 ≤ f by linarith) hA]
    have h := mul_le_mul_of_nonneg_left (hbase.trans hw) hk₀
    linarith only [h]

private theorem width_cert {e : ℕ} (key : CoreKey) (hkey : key ∈ knownKeys)
    (heq : key.order = e) (he : e ∈ Row21Widths.orders) : ∃ K : CoreCert,
    coreOK (Row21Widths.setting e) Row21Widths.leftCutoff Row21Widths.rightCutoff K = true ∧
    K.target = key.target ∧ K.support = key.support ∧ 0 ∈ K.support := by
  have hcov := List.all_eq_true.mp Row26Widths.small_covered key hkey
  have horder : Row26Widths.orders.contains e = true := by
    have h : ∀ e ∈ Row21Widths.orders, Row26Widths.orders.contains e = true := by decide +kernel
    exact h e he
  rw [heq, horder, Bool.not_true, Bool.false_or] at hcov
  obtain ⟨p, hp, hpe⟩ := List.any_eq_true.mp hcov
  simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hpe
  obtain ⟨⟨⟨hp', hb⟩, hC⟩, h0⟩ := hpe
  obtain rfl : p.1 = e := hp'
  exact ⟨Row21Widths.extendCert p.2, Row21Widths.extendCert_ok he hp, hb, hC, h0⟩

/-- The remaining five actual tripled orders satisfy the row 21 benchmark. -/
theorem profile_le_of_tripled_widths {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s t u : ℝ} {e : ℕ} (Q : Row20.ActualShortTripledPair U S P a t u e)
    (hP : StandingProfile U S P a) (hclass : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (ha : 0 < a) (hs₀ : 3 / 10 ≤ s) (hs₁ : s ≤ 43 / 140) (hb : 3 * (t + u) ≤ 1 + a)
    (hsum : t + u ≤ s + 2 * a ∨ (1 - 3 * s) / 5 ≤ a) (he₈ : e ≠ 8) (he₃ : e < 11 ∨ e % 3 ≠ 2) :
    P s ≤ bound s := by
  obtain ⟨he, hcard, hslots⟩ := remaining_ranks Q he₈ he₃
  have he' := orders_of_mem he
  obtain ⟨n, hn, hQ⟩ := (hclass.and Q.labels).exists
  obtain ⟨m, hm, hmb⟩ := listed_target he hn.1 hQ.2.1
  have hzero : (0 : ZMod e) ∈ Q.leftLabels + Q.rightLabels :=
    Finset.mem_add.mpr ⟨0, Q.left_zero, 0, Q.right_zero, zero_add _⟩
  obtain ⟨key, hkey, w, heq, hw, htarget, himage⟩ :=
    Row26.core_listed he' hcard hzero Q.omits Q.aperiodic hm hmb
  obtain ⟨K, hK, htarget', hsupport, h0⟩ := width_cert key hkey heq he
  have hclass' : ∀ᶠ n : ℕ in U, (w : ZMod e) * (n : ZMod e) = K.target := by
    filter_upwards [Q.labels] with n hn
    rw [hn.2.1, htarget', htarget]
  have hheight (k : ℕ) (hk : 1 ≤ k) (hk₃ : k ≤ 3) :
      ((Row21Widths.setting e).height k).val s = Row26.tailHeight e k s ((1 - 3 * s) / 5) :=
    Row26.smallSetting_height he' (by interval_cases k <;> simp) s
  have hbounds (k : ℕ) (hk : 1 ≤ k) := Row26.tailHeight_facts he' hk hs₁
    (by linarith : 0 ≤ (1 - 3 * s) / 5) (by linarith : (1 - 3 * s) / 5 ≤ 7 / 250)
  have h₁ := hbounds 1 le_rfl
  have h₂ := hbounds 2 (by norm_num)
  have hsLeft : (Row21Widths.leftCutoff.val : ℝ) ≤ s := by
    rw [Row21Widths.leftCutoff, NQ.val_ofFrac _ (by norm_num)]
    push_cast
    exact hs₀
  have hsRight : s ≤ (Row21Widths.rightCutoff.val : ℝ) := by
    rw [Row21Widths.rightCutoff, NQ.val_ofFrac _ (by norm_num)]
    push_cast
    exact hs₁
  have htail (k : ℕ) (hk : 1 ≤ k) (hk₃ : k ≤ 3) {r : ZMod e}
      (hr : r ∈ sumFinset (fun _ : Fin k => T5b.coreSet e K.support)) :
      ProfileTail U S (w : ZMod e) r (((Row21Widths.setting e).height k).val s) := by
    rw [hheight k hk hk₃]
    change r ∈ sumFinset (fun _ : Fin k => K.support.toFinset.image (Nat.cast : ℕ → ZMod e)) at hr
    rw [hsupport, himage] at hr
    obtain ⟨f, hf, rfl⟩ := (mem_sumFinset_iff _ r).mp hr
    choose g hg hgf using fun i => Finset.mem_image.mp (hf i)
    have heq : (∑ i, f i) = w * ∑ i, g i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => (hgf i).symm
    rw [heq]
    have hmem : (∑ i, g i) ∈ sumFinset (fun _ : Fin k => Q.leftLabels + Q.rightLabels) :=
      (mem_sumFinset_iff _ _).mpr ⟨g, hg, rfl⟩
    have htail := profile_tail Q hP (hclass.mono fun _ h => h.2) ha he hcard hslots hs₁ hb hsum
      (by omega : 0 < k) hmem
    intro ε hε
    filter_upwards [htail ε hε] with n hn z hz hzH
    exact hn z (by rw [one_mul]; exact hw.mul_left_cancel hz) hzH

  have h := T5b.profile_le_of_core hP hK hw hclass' h0 hsLeft hsRight (by linarith)
    (fun k hk hk₃ => by
      rw [hheight k hk hk₃]
      exact (mul_nonneg (Nat.cast_nonneg k) (by linarith)).trans (hbounds k hk).1)
    (by rw [hheight 1 le_rfl (by norm_num)]; simpa using h₁.1)
    (by rw [hheight 2 (by norm_num) (by norm_num)]; linarith [h₂.2])
    (by rw [hheight 1 le_rfl (by norm_num)]; linarith [h₁.2])
    (fun k hk hk₃ r hr => htail k hk hk₃ hr)
    (by simpa [Row21Widths.setting, Row26Widths.smallSetting, Affine.val, SQ.val_ofNat] using ha.le)
    (by
      have hzero : s - min a s ≤ s := sub_le_self _ (le_min ha.le (by linarith))
      simpa [Row21Widths.setting, Row26Widths.smallSetting, Affine.val, SQ.val_ofNat] using hzero)
  have he₀ : (0 : ℝ) < e := by exact_mod_cast Q.order_pos
  have hbench : ((Row21Widths.setting e).bench.val s) = e * bound s := by
    simp only [Row21Widths.setting, Affine.val, SQ.val_negate, SQ.val_ofNQ,
      NQ.val_ofFrac _ (by norm_num : 0 < 55), NQ.val_ofFrac _ (by norm_num : 0 < 11)]
    push_cast
    unfold bound
    ring
  change e * P s ≤ (Row21Widths.setting e).bench.val s at h
  rw [hbench] at h
  exact le_of_mul_le_mul_left h he₀

end Erdos361.Row21
