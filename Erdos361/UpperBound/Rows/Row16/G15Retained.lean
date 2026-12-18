module

public import Erdos361.UpperBound.Rows.Row16.G15RetainedConductor
import Erdos361.UpperBound.Rows.Row16.G15RetainedPrime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The G15 retained-prefix bounds for both nearest-window strips -/

@[expose] public section

open Filter

namespace Erdos361.Row16

private theorem g15_eight_width {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s C : ℝ} (hP : StandingProfile U S P a) (h60 : ∀ᶠ n in U, 60 ∣ n)
    (hs : 11 / 40 ≤ s) (hC : 0 ≤ C) (hbudget : 2 * s < 1 - C) (htail : LabelTail U S 8 0 C) :
    P s ≤ (3 * s - (1 - C) / 2) / 8 := by
  have h := r40_prefix_eight hP h60 (by linarith only [hs]) hC hbudget htail
  rwa [max_eq_right (by linarith only [hs, hC])] at h

private theorem g15_nine_width {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s C : ℝ} (hP : StandingProfile U S P a) (h60 : ∀ᶠ n in U, 60 ∣ n)
    (hs : 11 / 40 ≤ s) (hC : 0 ≤ C) (hbudget : 3 * s < 1 - C) (htail : LabelTail U S 9 0 C) :
    P s ≤ (2 * s - (1 - C) / 6) / 9 := by
  have h := g15_prefix_nine hP h60 (by linarith only [hs]) hC hbudget htail
  rw [max_eq_right (by linarith only [hs, hC])] at h
  linarith only [h]

/-- In the lower strip, full-cutoff mass above the order-seven ramp
forces the retained prefix to obey the rational Lev cap. -/
theorem g15_lower_retained_prefix {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s p : ℝ} (hP : StandingProfile U S P a) (h60 : ∀ᶠ n in U, 60 ∣ n)
    (hs : 11 / 40 ≤ s) (hs' : s ≤ 7 / 24) (hp : 11 / 120 ≤ p) (hp' : p ≤ 39 / 200)
    (hex : (2 * s - 1 / 6) / 7 < P s) : P p ≤ g15PrefixCap p := by
  by_contra! h
  obtain ⟨d, hd, htail⟩ := g15_lower_retained_conductor hP h60 hp hp' h
  rcases hd with rfl | rfl | rfl | rfl
  · norm_num [g15LowerConductor] at htail
    exact hex.not_ge (r40_prefix_seven hP (by linarith only [hs]) (by norm_num)
      (by linarith only [hs]) (by linarith only [hs']) htail)
  · norm_num [g15LowerConductor] at htail
    have h := g15_eight_width hP h60 hs (by norm_num) (by linarith only [hs']) htail
    linarith only [h, hs, hs', hex]
  · norm_num [g15LowerConductor] at htail
    have h := g15_nine_width hP h60 hs (by norm_num) (by linarith only [hs']) htail
    linarith only [h, hs, hs', hex]
  · let _ : Fact (Nat.Prime 11) := ⟨by decide +kernel⟩
    norm_num [g15LowerConductor] at htail
    have h := g15_prefix_prime (s := 7 / 24) hP (Or.inl rfl) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) htail
    have hm := Shared.profile_monotone hP.toIsProfile hs'
    norm_num at h
    linarith only [h, hm, hs, hex]

/-- In the upper strip, full-cutoff mass above the order-seven ramp
forces the retained prefix to obey the maximum of the rational and order cap. -/
theorem g15_upper_retained_prefix {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s p : ℝ} (hP : StandingProfile U S P a) (h60 : ∀ᶠ n in U, 60 ∣ n)
    (hs : 7 / 24 ≤ s) (hs' : s ≤ 8 / 27) (hp : 2 / 27 ≤ p) (hp' : p ≤ 19 / 120)
    (hex : (2 * s - 1 / 6) / 7 < P s) : P p ≤ max (g15PrefixCap p) (p / 14) := by
  by_contra! h
  have hs₀ : 11 / 40 ≤ s := by linarith only [hs]
  obtain ⟨d, hd, htail⟩ := g15_upper_retained_conductor hP h60 hp hp' h
  rcases hd with rfl | rfl | rfl | rfl | rfl
  · norm_num [g15UpperConductor] at htail
    exact hex.not_ge (r40_prefix_seven hP (by linarith only [hs]) (by norm_num)
      (by linarith only [hs]) (by linarith only [hs']) htail)
  · norm_num [g15UpperConductor] at htail
    have h := g15_eight_width hP h60 hs₀ (by norm_num) (by linarith only [hs']) htail
    linarith only [h, hs, hs', hex]
  · norm_num [g15UpperConductor] at htail
    have h := g15_nine_width hP h60 hs₀ (by norm_num) (by linarith only [hs']) htail
    linarith only [h, hs, hs', hex]
  · let _ : Fact (Nat.Prime 11) := ⟨by decide +kernel⟩
    norm_num [g15UpperConductor] at htail
    have h := g15_prefix_prime (s := 8 / 27) hP (Or.inl rfl) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) htail
    have hm := Shared.profile_monotone hP.toIsProfile hs'
    norm_num at h
    linarith only [h, hm, hs, hex]
  · let _ : Fact (Nat.Prime 13) := ⟨by decide +kernel⟩
    norm_num [g15UpperConductor] at htail
    have h := g15_prefix_prime (s := 8 / 27) hP (Or.inr rfl) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) htail
    have hm := Shared.profile_monotone hP.toIsProfile hs'
    norm_num at h
    linarith only [h, hm, hs, hex]

end Erdos361.Row16
