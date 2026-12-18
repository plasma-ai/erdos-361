module

public import Erdos361.UpperBound.Rows.Row21.LeftShells
public import Erdos361.UpperBound.Rows.Row21.Top
public import Erdos361.UpperBound.Rows.Row21.TripledGate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The seventh, eighth and ninth scale wedges of Row 21 -/

@[expose] public section

open Filter

namespace Erdos361.Row21

open Shared

/-- The short pure-eight cap used in the upper eighth wedge. -/
def EighthWindowGate : Prop :=
  ∀ (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a s t : ℝ),
    StandingProfile U S P a → (∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n)) →
    7 / 205 ≤ a → a ≤ 39 / 1000 → 3 / 10 ≤ s → s ≤ 7 / 23 → bound s < P s →
    0 ≤ t → t ≤ 53 / 410 → 8 * t ≤ 1 + a → windowMass P a t ≤ a / 7

private theorem residual_wedges (hdouble : DoubledGate (11 / 500)) (height : EighthWindowGate)
    {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {s a : ℝ}
    (hP : StandingProfile U S P a) (hclass : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (hs₀ : 3 / 10 ≤ s) (hs₁ : s ≤ 7 / 23) (ha₀ : s / 10 < a) (ha₁ : a ≤ 39 / 1000)
    (hex : bound s < P s) : False := by
  have ha : 0 < a := by linarith
  have htrip : TripledGateOn s (s / 10) (39 / 1000) :=
    tripledGate hs₀ (by linarith) (by linarith) le_rfl
  have htop : TopGateOn s (s / 10) (39 / 1000) :=
    topGate hs₀ (by linarith) (by linarith) le_rfl
  have htrip := htrip U S P a hP hclass ha₀.le ha₁ hex
  have hreverse := fun t u ht htu hu hb hsum => htrip t u ht htu hu hb (Or.inl hsum)
  have hdouble := hdouble U S P a s hP hclass (by linarith) (by linarith) hs₀ hs₁ hex
  have hD : ∀ᶠ n in U, 420 ∣ n := hclass.mono fun _ hn => hn.1
  let z (i : ℕ) := windowMass P a (s - (i : ℝ) * a)
  have hdoubleSlot (i j : ℕ) (hi : 0 ≤ s - (i : ℝ) * a) (hj : 0 ≤ s - (j : ℝ) * a)
      (hb : 2 * ((s - (i : ℝ) * a) + (s - (j : ℝ) * a)) ≤ 1 + a) :
      z i + z j ≤ a / 2 :=
    hdouble _ _ hi (by nlinarith [Nat.cast_nonneg (α := ℝ) i]) hj
      (by nlinarith [Nat.cast_nonneg (α := ℝ) j]) hb
  have htripSlot (i j : ℕ) (hi : 0 ≤ s - (i : ℝ) * a) (hij : j ≤ i)
      (hb : 3 * ((s - (i : ℝ) * a) + (s - (j : ℝ) * a)) ≤ 1 + a) :
      z i + z j ≤ 4 / 11 * a :=
    htrip _ _ hi (by nlinarith [show (j : ℝ) ≤ i by exact_mod_cast hij])
      (by nlinarith [Nat.cast_nonneg (α := ℝ) j]) hb (Or.inr (by linarith))
  have hsix (i : ℕ) (hi : 0 ≤ s - (i : ℝ) * a) (hb : 6 * (s - (i : ℝ) * a) ≤ 1 + a) :
      z i ≤ (2 / 11 : ℝ) * a :=
    pureSix_of_excess hP hclass (by linarith) (by linarith) hs₀ hs₁ hex hi hb
  have hsum (k : ℕ) : ∑ i ∈ Finset.range k, z i = P s - P (s - (k : ℝ) * a) :=
    sum_windowMass_range P a s k
  have hzero (k : ℕ) (hk : s - (k : ℝ) * a ≤ a) : P (s - (k : ℝ) * a) = 0 :=
    profileZeroBelowScale (U : Filter ℕ) S P a hP.toIsProfile hP.scale _ hk
  -- Only scales strictly between the reverse and top-separate bounds need further rows.
  have htrim := trimmed_profile_le hP ha (by linarith) (by linarith) hreverse
  have hk₀ : (⌊s / a⌋₊ : ℝ) * a ≤ s := (le_div_iff₀ ha).mp (Nat.floor_le (by positivity))
  have hk₁ : s < ((⌊s / a⌋₊ : ℝ) + 1) * a :=
    (div_lt_iff₀ ha).mp (Nat.lt_floor_add_one (s / a))
  have h7 : 7 ≤ ⌊s / a⌋₊ := Nat.le_floor (by rw [le_div_iff₀ ha]; push_cast; linarith)
  have h9 : ⌊s / a⌋₊ ≤ 9 := by
    have h : s / a < (10 : ℕ) := (div_lt_iff₀ ha).mpr (by push_cast; linarith)
    have h' := (Nat.floor_lt (by positivity : 0 ≤ s / a)).mpr h
    omega
  have hsep := topSeparate_profile_le hP ha (by omega) hk₀ hk₁ (by linarith)
    (htop U S P a hP hclass ha₀.le ha₁ hex (by linarith)) hreverse
  generalize ⌊s / a⌋₊ = K at htrim hsep hk₀ hk₁ h7 h9
  have hex' := hex
  unfold bound at hex'
  rcases le_total ((2 * s - ((K : ℝ) - 1) * a - (1 + a) / 3) / 2) 0 with hd | hd
  · rw [max_eq_left hd] at htrim
    linarith only [htrim, hk₀, hs₀, hex']
  rw [max_eq_right hd] at htrim
  rcases (show K = 7 ∨ K = 8 ∨ K = 9 by omega) with rfl | rfl | rfl <;>
    norm_num at htrim hsep hk₀ hk₁
  · have hL : 12 * s - 9 / 5 < 47 * a := by linarith only [hsep, hex']
    have h03 := hdoubleSlot 0 3 (by norm_num; linarith) (by norm_num; linarith)
      (by norm_num; linarith)
    have h36 := htripSlot 4 3 (by norm_num; linarith) (by decide) (by norm_num; linarith)
    rcases le_total a (22 * bound s / 31) with hr | hr
    · have h16 := htripSlot 6 1 (by norm_num; linarith) (by decide) (by norm_num; linarith)
      have h25 := htripSlot 5 2 (by norm_num; linarith) (by decide) (by norm_num; linarith)
      have h4 := hsix 4 (by norm_num; linarith) (by norm_num; linarith)
      have hsum := hsum 7
      have hzero := hzero 7 (by norm_num; linarith)
      norm_num [Finset.sum_range_succ, Finset.sum_range_zero] at hsum hzero
      unfold bound at hr
      linarith only [h03, h16, h25, h4, hsum, hzero, hr, hex']
    · have hthree := trimmedThree_profile hP ha.le hs₁ hdouble
      have htail : z 3 + z 4 = P (s - 3 * a) - P (s - 5 * a) := by
        norm_num [z, windowMass]
        rw [show s - 3 * a - a = s - 4 * a by ring, show s - 4 * a - a = s - 5 * a by ring]
        ring
      unfold bound at hr
      have hs : s ≤ 2409 / 8000 := by linarith
      have ha : 6 / 155 ≤ a := by linarith
      rcases le_total (s - 1 / 4 - 5 * a / 4) 0 with h | h
      · rw [max_eq_left h] at hthree
        have hp := seventhFlat_prefix hP hD hs₀ hs ha ha₁
        linarith only [hthree, htail, h36, hp, hex]
      · rw [max_eq_right h] at hthree
        have hp := seventhTrim_prefix hP hD hs₀ hs ha ha₁
        linarith only [hthree, htail, h36, hp, hex]
  · have hL : 12 * s - 9 / 5 < 53 * a := by linarith only [hsep, hex']
    have hU : 730 * a < 210 * s - 37 := by linarith only [htrim, hex']
    have h03 := hdoubleSlot 0 3 (by norm_num; linarith) (by norm_num; linarith)
      (by norm_num; linarith)
    have h4 := hsix 4 (by norm_num; linarith) (by norm_num; linarith)
    rcases le_total a ((s - 53 / 410) / 5) with hr | hr
    · have h17 := htripSlot 7 1 (by norm_num; linarith) (by decide) (by norm_num; linarith)
      have h26 := htripSlot 6 2 (by norm_num; linarith) (by decide) (by norm_num; linarith)
      have h5 := hsix 5 (by norm_num; linarith) (by norm_num; linarith)
      have hsum := hsum 8
      have hzero := hzero 8 (by norm_num; linarith)
      norm_num [Finset.sum_range_succ, Finset.sum_range_zero] at hsum hzero
      linarith only [h03, h17, h26, h4, h5, hsum, hzero, hr, hs₀, hs₁, hex']
    · have h12 := hdoubleSlot 1 2 (by norm_num; linarith) (by norm_num; linarith)
        (by norm_num; linarith)
      have ha : 7 / 205 ≤ a := by linarith
      have h5 : z 5 ≤ a / 7 := by
        simpa [z] using height U S P a s (s - 5 * a) hP hclass ha ha₁ hs₀ hs₁ hex
          (by linarith) (by linarith) (by linarith)
      have hp := eighth_prefix hP hD hs₀ hs₁ ha (by linarith) (by linarith)
      have hsum := hsum 6
      norm_num [Finset.sum_range_succ, Finset.sum_range_zero] at hsum
      linarith only [h03, h12, h4, h5, hsum, hp, hex]
  · have hL : 12 * s - 9 / 5 < 59 * a := by linarith only [hsep, hex']
    have hU : 835 * a < 210 * s - 37 := by linarith only [htrim, hex']
    have h03 := hdoubleSlot 0 3 (by norm_num; linarith) (by norm_num; linarith)
      (by norm_num; linarith)
    have h12 := hdoubleSlot 1 2 (by norm_num; linarith) (by norm_num; linarith)
      (by norm_num; linarith)
    have h45 := htripSlot 5 4 (by norm_num; linarith) (by decide) (by norm_num; linarith)
    have hp := ninth_prefix hP hD hs₀ hs₁ (by linarith) (by linarith) (by linarith) (by linarith)
    have hsum := hsum 6
    norm_num [Finset.sum_range_succ, Finset.sum_range_zero] at hsum
    linarith only [h03, h12, h45, hsum, hp, hex]

/-- The translated prefixes and the pure-eight gate close the short left wedges. -/
theorem wedges (hdouble : DoubledGate (11 / 500)) (height : EighthWindowGate) {s : ℝ}
    (hs₀ : 3 / 10 ≤ s) (hs₁ : s ≤ 7 / 23) :
    ScaledPrefixBound 420 s (bound s) (s / 10) (39 / 1000) := by
  refine scaledPrefixBound_of_profiles fun U S P a hP hclass _ ha₀ ha₁ hex => ?_
  rcases ha₀.eq_or_lt with rfl | hlt
  · have ht : TripledGateOn s (s / 11) (s / 10) :=
      tripledGate hs₀ (by linarith) (by linarith) (by linarith)
    exact hex.not_ge ((lowTen hs₀ hs₁ hdouble ht).profile_le hP hclass (by linarith) le_rfl)
  · exact residual_wedges hdouble height hP hclass hs₀ hs₁ hlt ha₁ hex

end Erdos361.Row21
