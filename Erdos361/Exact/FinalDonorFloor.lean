module

public import Erdos361.UpperBound.Rows.Row6.O2DonorFloor
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.Row6.O2NineSupports
import Erdos361.UpperBound.Rows.Row24.Triple
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The O2 donor floor at equality

On the lower range the comparison for the order-thirteen triple is strict.
The general donor floor overlaps it before its equality threshold.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

open Row6

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- Every order from ten to twelve divides the target class. -/
private theorem middleOrder_dvd {e : ℕ} (he₁ : 10 ≤ e) (he₂ : e ≤ 12) : e ∣ 4620 := by
  interval_cases e <;> norm_num

/-- On multiples of `4620`, the W26 consecutive triple has no remaining quotient below `13`. -/
private theorem o2_order_bound (hP : StandingProfile U S P a) (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n)
    (ha : 0 < a) {s : ℝ} (hs : 2 * s < 1 + a) (hs' : s - a ≤ 1) :
    Row24.W26OrderBound U S s a 13 := by
  intro e b A T he hb h₀ h₁₀ h₂₁ hcard hno hC hclass' hholes htop hbud
  by_contra! hlt
  rcases eq_or_lt_of_le he with h | h
  swap
  · have hd := middleOrder_dvd (e := e) (by omega) (by omega)
    obtain ⟨n, hn, hnb⟩ := (hclass.and hclass').exists
    exact hb (hnb.2.symm.trans ((ZMod.natCast_eq_zero_iff n e).mpr (hd.trans hn)))
  obtain rfl : e = 9 := h.symm
  have hx := leastPositive_actualPeriod hP ha
  have hbt : ∀ᶠ n in U, (2 * s) * n < n + leastPositive (S n) := by
    filter_upwards [hP.scale.eventually (lt_mem_nhds (show 2 * s - 1 < a by linarith)),
      hP.le_atTop (eventually_gt_atTop 0)] with n hn hn₀
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn₀
    rw [lt_div_iff₀ hn'] at hn
    nlinarith only [hn]
  have hnx : ∀ᶠ n in U, 0 < n ∧ 0 < leastPositive (S n) := by
    filter_upwards [hP.scale.eventually (lt_mem_nhds ha), hP.le_atTop (eventually_gt_atTop 0)]
      with n hx hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [lt_div_iff₀ hn', zero_mul] at hx
    exact ⟨hn, by exact_mod_cast hx⟩
  obtain ⟨n, hnD, ⟨h9, hnb⟩, hxS, hnS, hH, ht₀, ht₁, hn, hx₀⟩ :=
    (hclass.and
      (hclass'.and (hx.mem.and (hP.omits.and (hholes.and (hbt.and (hbud.and hnx))))))).exists
  have hbval : b.val = 3 ∨ b.val = 6 := by
    have h3 : 3 ∣ n := (by norm_num : 3 ∣ 4620).trans hnD
    have h3' : 3 ∣ b.val := by
      rw [← hnb, ZMod.val_natCast]
      exact (Nat.dvd_mod_iff (by norm_num : 3 ∣ 9)).mpr h3
    have hb₀ : b.val ≠ 0 := fun h => hb (by rw [← ZMod.natCast_zmod_val b, h, Nat.cast_zero])
    have hb₉ := ZMod.val_lt b
    obtain ⟨k, hk⟩ := h3'
    omega
  have hhit := nineWordHit_of_supports hbval h₀ h₁₀ h₂₁ hcard hC hno
  refine false_of_nineWordHit (T := fun i => T i n) hxS hx₀ hnS h9 ?_ ht₁ ?_ hH ?_
  · have h : ((T 0 n + T 0 n : ℕ) : ℝ) < n + leastPositive (S n) := by
      push_cast
      linarith [(htop n).1]
    exact_mod_cast h
  · have hn' : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hh := mul_le_mul_of_nonneg_right hs' hn'
    have h : (T 1 n : ℝ) ≤ n := (htop n).2.trans (by simpa only [one_mul] using hh)
    exact_mod_cast h
  · rwa [hnb]

private theorem lower_triple (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n) (ha₁ : 2 / 21 ≤ a) (ha₂ : a ≤ 32 / 315)
    (hm : 3 / 28 ≤ P (37 / 84)) :
    leastWindow P (37 / 84) a 0 + leastWindow P (37 / 84) a 1 +
      leastWindow P (37 / 84) a 2 ≤ a := by
  have h420 : ∀ᶠ n : ℕ in U, 420 ∣ n :=
    hclass.mono fun _ hn => (by norm_num : 420 ∣ 4620).trans hn
  refine Row24.consecutiveTriple_W26_of_order_bound hP h420 (s := 37 / 84) (m := 13)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by norm_num)
    (o2_order_bound hP hclass (by linarith) (by linarith) (by linarith)) le_rfl ?_
  rw [max_eq_right (by linarith)]
  linarith

/-- The prefix through the first three remaining windows has mass at least the deficit. -/
theorem final_donor_floor (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n) (ha₁ : 2 / 21 ≤ a) (ha₂ : a ≤ 16 / 147)
    (hm : 3 / 28 ≤ P (37 / 84)) : 3 / 28 - a ≤ P (37 / 84 - 3 * a) := by
  rcases le_or_gt a (32 / 315) with ha | ha
  swap
  · linarith [o2_profile_le_donor_add_scale hP hclass ha ha₂]
  have h := lower_triple hP hclass ha₁ ha hm
  simp only [leastWindow, leastWindowTop, windowMass, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
    zero_mul, one_mul, sub_zero] at h
  rw [show (37 / 84 : ℝ) - a - a = 37 / 84 - 2 * a by ring,
    show (37 / 84 : ℝ) - 2 * a - a = 37 / 84 - 3 * a by ring] at h
  linarith


end Erdos361.Reciprocal
