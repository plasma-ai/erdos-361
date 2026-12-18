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

/-! # The consecutive triple on the lower O2 band

On multiples of `4620`, orders `10`, `11` and `12` divide the target. The checked two-word
rule removes order nine. The W26 surplus bound with divisor `13` then gives the donor floor
through `8/77`, overlapping the direct consecutive triple proof at `32/315`. -/

@[expose] public section

open Filter Topology

namespace Erdos361.Row6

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
    filter_upwards [hP.scale.eventually (lt_mem_nhds ha), hP.le_atTop (eventually_gt_atTop 0)] with n hx hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [lt_div_iff₀ hn', zero_mul] at hx
    exact ⟨hn, by exact_mod_cast hx⟩
  obtain ⟨n, hnD, ⟨h9, hnb⟩, hxS, hnS, hH, ht₀, ht₁, hn, hx₀⟩ :=
    (hclass.and (hclass'.and (hx.mem.and (hP.omits.and (hholes.and (hbt.and (hbud.and hnx))))))).exists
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

/-- Under excess, the three consecutive least windows carry at most `a` on the lower O2 band. -/
theorem consecutiveTriple_o2_lower (hP : StandingProfile U S P a) (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n)
    (ha₁ : 2 / 21 ≤ a) (ha₂ : a ≤ 8 / 77) (hexcess : 3 / 28 < P (37 / 84)) :
    leastWindow P (37 / 84) a 0 + leastWindow P (37 / 84) a 1 + leastWindow P (37 / 84) a 2 ≤ a := by
  have h420 : ∀ᶠ n : ℕ in U, 420 ∣ n := hclass.mono fun _ hn => (by norm_num : 420 ∣ 4620).trans hn
  refine Row24.consecutiveTriple_W26_of_order_bound hP h420 (s := 37 / 84) (m := 13)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by norm_num)
    (o2_order_bound hP hclass (by linarith) (by linarith) (by linarith)) ?_ hexcess
  rw [max_eq_right (by linarith)]
  linarith

/-- Strict excess on O2 from `2/21` onward leaves at most `a` outside the donor. -/
theorem o2_profile_le_donor_add_scale_of_excess (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n) (ha₁ : 2 / 21 ≤ a) (ha₂ : a ≤ 16 / 147)
    (hexcess : 3 / 28 < P (37 / 84)) : P (37 / 84) ≤ P (37 / 84 - 3 * a) + a := by
  rcases le_or_gt a (8 / 77) with ha | ha
  swap
  · exact o2_profile_le_donor_add_scale hP hclass (by linarith) ha₂
  have h := consecutiveTriple_o2_lower hP hclass ha₁ ha hexcess
  simp only [leastWindow, leastWindowTop, windowMass, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
    zero_mul, one_mul, sub_zero] at h
  rw [show (37 / 84 : ℝ) - a - a = 37 / 84 - 2 * a by ring,
    show (37 / 84 : ℝ) - 2 * a - a = 37 / 84 - 3 * a by ring] at h
  linarith

/-- On the left O2 band, move the cutoff down to `1/4 + 2a`. The order-thirteen bound applies
there and the trimmed part costs at most its length. -/
theorem o2_left_trimmed_donor_bound (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n in U, 4620 ∣ n) (ha₁ : 4633 / 50000 ≤ a) (ha₂ : a ≤ 2 / 21)
    (hexcess : 3 / 28 < P (37 / 84)) : P (37 / 84) ≤ P (1 / 4 - a) - a + 4 / 21 := by
  let s : ℝ := 1 / 4 + 2 * a
  have ha : 0 < a := by linarith
  have hs : s ≤ 37 / 84 := by dsimp [s]; linarith
  have hsite := Shared.profile_sub_le hP.toIsProfile hs
  have hPs : 2 * a - 1 / 12 < P s := by
    dsimp [s] at hsite
    linarith
  have h420 : ∀ᶠ n in U, 420 ∣ n := hclass.mono fun _ hn => (by norm_num : 420 ∣ 4620).trans hn
  have hcap : a + (max 0 (4 * s - 1 - 7 * a) / 2 + (s - 4 * a)) / 13 ≤ 2 * a - 1 / 12 := by
    rw [show 4 * s - 1 - 7 * a = a by dsimp [s]; ring, max_eq_right ha.le]
    dsimp [s]
    linarith
  have hthree := Row24.consecutiveTriple_W26_of_order_bound hP h420 ha (s := s)
    (B := 2 * a - 1 / 12) (by dsimp [s]; linarith) (by dsimp [s]; linarith)
    (by dsimp [s]; linarith) (by dsimp [s]; linarith) (m := 13) (by norm_num)
    (o2_order_bound hP hclass ha (by dsimp [s]; linarith) (by dsimp [s]; linarith)) hcap hPs
  simp only [leastWindow, leastWindowTop, windowMass, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
    zero_mul, one_mul, sub_zero] at hthree
  rw [show s - a - a = s - 2 * a by ring, show s - 2 * a - a = 1 / 4 - a by dsimp [s]; ring] at hthree
  dsimp [s] at hthree hsite
  linarith

/-- The shortened W26 bound excludes every small donor on the left O2 band, including an empty
donor. -/
theorem profile_le_o2_left_of_small_donor (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n in U, 4620 ∣ n) (ha₁ : 4633 / 50000 ≤ a) (ha₂ : a ≤ 2 / 21)
    (hp : P (37 / 84 - 3 * a) ≤ (37 / 84 - 4 * a) / 8) : P (37 / 84) ≤ 3 / 28 := by
  refine le_of_not_gt fun hexcess => ?_
  have h := o2_left_trimmed_donor_bound hP hclass ha₁ ha₂ hexcess
  have hmono := Shared.profile_monotone hP.toIsProfile (show 1 / 4 - a ≤ 37 / 84 - 3 * a by linarith)
  linarith

end Erdos361.Row6
