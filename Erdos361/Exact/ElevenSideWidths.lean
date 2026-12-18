module

public import Erdos361.UpperBound.Rows.Row21.TripledSaturated

import Erdos361.Exact.ElevenSideWidthsCert
import all Erdos361.UpperBound.Rows.Row21.TripledWidths
import Erdos361.UpperBound.Anchors.A15.TripledHeights
import Erdos361.UpperBound.Rows.Row2.Basic
import Erdos361.UpperBound.Rows.Row26.Widths
import Erdos361.UpperBound.Rows.T5b.Widths
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Strictness of the five extended width comparisons above 3/10 -/

@[expose] public section

open Filter Topology
open scoped Pointwise
open OpenMathAgents (sumFinset mem_sumFinset_iff)

namespace Erdos361.Row21

open Shared A15 Certificates Certificates.MovingWidths Certificates.T6TripledWidths

private theorem side_width_cert {e : ℕ} (key : CoreKey) (hkey : key ∈ knownKeys)
    (heq : key.order = e) (he : e ∈ Row21Widths.orders) : ∃ K : CoreCert,
    coreOK (Row21Widths.sideSetting e) Row21Widths.leftCutoff Row21Widths.rightCutoff K = true ∧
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
  exact ⟨Row21Widths.extendCert p.2, Row21Widths.side_extendCert_ok he hp, hb, hC, h0⟩

/-- A zero cap of 3/10 rules out equality at each remaining tripled order above 3/10. -/
theorem eleven_side_widths {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s t u : ℝ} {e : ℕ} (Q : Row20.ActualShortTripledPair U S P a t u e)
    (hP : StandingProfile U S P a) (hclass : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (ha : 0 < a) (hs₀ : 3 / 10 < s) (hs₁ : s ≤ 43 / 140) (hb : 3 * (t + u) ≤ 1 + a)
    (hsum : t + u ≤ s + 2 * a ∨ (1 - 3 * s) / 5 ≤ a) (he₈ : e ≠ 8) (he₃ : e < 11 ∨ e % 3 ≠ 2)
    (hzero : s - a < 3 / 10) : P s < bound s := by
  obtain ⟨he, hcard, hslots⟩ := remaining_ranks Q he₈ he₃
  have he' := orders_of_mem he
  obtain ⟨n, hn, hQ⟩ := (hclass.and Q.labels).exists
  obtain ⟨m, hm, hmb⟩ := listed_target he hn.1 hQ.2.1
  have hmem₀ : (0 : ZMod e) ∈ Q.leftLabels + Q.rightLabels :=
    Finset.mem_add.mpr ⟨0, Q.left_zero, 0, Q.right_zero, zero_add _⟩
  obtain ⟨key, hkey, w, heq, hw, htarget, himage⟩ :=
    Row26.core_listed he' hcard hmem₀ Q.omits Q.aperiodic hm hmb
  obtain ⟨K, hK, htarget', hsupport, h0⟩ := side_width_cert key hkey heq he
  have hclass' : ∀ᶠ n : ℕ in U, (w : ZMod e) * (n : ZMod e) = K.target := by
    filter_upwards [Q.labels] with n hn
    rw [hn.2.1, htarget', htarget]
  have hheight (k : ℕ) (hk : 1 ≤ k) (hk₃ : k ≤ 3) :
      ((Row21Widths.sideSetting e).height k).val s = Row26.tailHeight e k s ((1 - 3 * s) / 5) :=
    Row26.smallSetting_height he' (by interval_cases k <;> simp) s
  have hbounds (k : ℕ) (hk : 1 ≤ k) := Row26.tailHeight_facts he' hk hs₁
    (by linarith : 0 ≤ (1 - 3 * s) / 5) (by linarith : (1 - 3 * s) / 5 ≤ 7 / 250)
  have h₁ := hbounds 1 le_rfl
  have h₂ := hbounds 2 (by norm_num)
  have hsLeft : (Row21Widths.leftCutoff.val : ℝ) ≤ s := by
    rw [Row21Widths.leftCutoff, NQ.val_ofFrac _ (by norm_num)]
    push_cast
    exact hs₀.le
  have hsRight : s ≤ (Row21Widths.rightCutoff.val : ℝ) := by
    rw [Row21Widths.rightCutoff, NQ.val_ofFrac _ (by norm_num)]
    push_cast
    exact hs₁
  have htail (k : ℕ) (hk : 1 ≤ k) (hk₃ : k ≤ 3) {r : ZMod e}
      (hr : r ∈ sumFinset (fun _ : Fin k => T5b.coreSet e K.support)) :
      ProfileTail U S (w : ZMod e) r (((Row21Widths.sideSetting e).height k).val s) := by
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
    (by simpa [Row21Widths.sideSetting, Row21Widths.setting, Row26Widths.smallSetting,
      Affine.val, SQ.val_ofNat] using ha.le)
    (by
      have hcap : s - min a s ≤ 3 / 10 := by
        rcases le_total a s with h | h
        · rw [min_eq_left h]; exact hzero.le
        · rw [min_eq_right h]; linarith
      rw [Row21Widths.sideSetting, Affine.val]
      simp only [Row21Widths.leftCutoff, SQ.val_ofNQ, SQ.val_ofNat,
        NQ.val_ofFrac _ (by norm_num : 0 < 10)]
      push_cast
      linarith only [hcap])
  have he₀ : (0 : ℝ) < e := by exact_mod_cast Q.order_pos
  have hbench : (Row21Widths.sideSetting e).bench.val s = e * bound s - (s - 3 / 10) / 3 := by
    simp only [Row21Widths.sideSetting, Row21Widths.setting, Affine.val, SQ.val_add, SQ.val_sub,
      SQ.val_negate, SQ.val_ofNQ, NQ.val_ofFrac _ (by norm_num : 0 < 55),
      NQ.val_ofFrac _ (by norm_num : 0 < 11), NQ.val_ofFrac _ (by norm_num : 0 < 10),
      NQ.val_ofFrac _ (by norm_num : 0 < 3)]
    push_cast
    unfold bound
    ring
  change e * P s ≤ (Row21Widths.sideSetting e).bench.val s at h
  rw [hbench] at h
  exact lt_of_mul_lt_mul_left (by linarith only [h, hs₀]) he₀.le

end Erdos361.Row21
