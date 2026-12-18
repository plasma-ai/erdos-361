module

public import Erdos361.UpperBound.Shared.Scaled
import Erdos361.UpperBound.Anchors.A10.Donor
import Erdos361.UpperBound.Anchors.A10.P7
import Erdos361.UpperBound.Anchors.A10.P7Large
import Erdos361.UpperBound.Anchors.A10.P8
import Erdos361.UpperBound.MiddleInverse
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The large-minimum parts of the Row 16 G15 range -/

@[expose] public section

open Filter

namespace Erdos361.Row16

/-- The lower G15 cutoff strip follows from the P8 anchor with a possible cutoff extension. -/
theorem g15_lower_large_scaled {s : ℝ} (hs₀ : 11 / 40 ≤ s) (hs₁ : s ≤ 7 / 24) :
    ScaledPrefixBound 60 s ((2 * s - 1 / 6) / 7) (1 / 15) s := by
  apply Shared.scaledPrefixBound_of_profiles
  intro U S P a hP hS _ ha _ hex
  have hp : P (2 / 7) ≤ 3 / 56 := by
    by_cases ha' : a ≤ 2 / 7
    · exact A10.p8_scaled.profile_le hP hS ha ha'
    · rw [Shared.profileZeroBelowScale U S P a hP.toIsProfile hP.scale _ (le_of_not_ge ha')]
      norm_num
  by_cases hs : s ≤ 2 / 7
  · have hmono := Shared.profile_monotone hP.toIsProfile hs
    linarith only [hmono, hp, hs₀, hex]
  · have hwidth := Shared.profile_sub_le hP.toIsProfile (le_of_not_ge hs)
    linarith only [hwidth, hp, hs₁, hex]

/-- Between the two upper-strip P7 anchor ranges, the full donor gives a
strict translated Lev hit in one of three parameter types. -/
private theorem g15_excess_no_donor {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 60 ∣ n ∧ 0 < leastPositive (S n))
    (hs₀ : 7 / 24 ≤ s) (hs₁ : s ≤ 8 / 27)
    (ha₀ : 2 * ((2 * s - 1 / 6) / 7) ≤ a) (ha₁ : a ≤ 3 / 20)
    (hex : (2 * s - 1 / 6) / 7 < P s) : False := by
  have hm : 5 / 84 < P s := by linarith only [hs₀, hex]
  have ha : 5 / 42 ≤ a := by linarith only [hs₀, ha₀]
  have hs : 0 ≤ s := by linarith only [hs₀]
  obtain ⟨D⟩ := A10.exists_prefixDonor hP hs (by linarith only [hm])
  have hquarter :=
    ((middleThreshold_twelve_fifth (s := 1 / 4) (by norm_num) le_rfl).scaledPrefixBound 0 (3 / 20)).restrict
      (by decide : 12 ∣ 60)
  have hPq := hquarter.profile_le hP hS (by linarith only [ha]) ha₁
  have hPq' : P (1 / 4) ≤ 1 / 20 := by norm_num at hPq; exact hPq
  have hqb : 1 / 4 ≤ D.b := by
    by_contra! h
    have hmono := Shared.profile_monotone hP.toIsProfile h.le
    rw [← D.mass_eq] at hmono
    linarith only [hmono, hPq', hm]
  have hb : P s + 1 / 5 ≤ D.b := by
    have hp := Shared.profile_sub_le hP.toIsProfile hqb
    rw [← D.mass_eq] at hp
    linarith only [hp, hPq']
  have hdk : D.d * D.k ≤ 2 := by
    by_contra! h
    have hprod : (3 : ℝ) ≤ (D.d : ℝ) * D.k := by
      exact_mod_cast (show 3 ≤ D.d * D.k by omega)
    have hle := mul_le_mul_of_nonneg_right hprod (show 0 ≤ P s by linarith only [hm])
    have hspan := D.span
    linarith only [hle, hspan, D.b_le, ha₀, hs₀, hex]
  have hd₂ := (Nat.le_mul_of_pos_right D.d D.k_pos).trans hdk
  have hk₂ := (Nat.le_mul_of_pos_left D.k D.d_pos).trans hdk
  have htypes : (D.d = 2 ∧ D.k = 1) ∨ (D.d = 1 ∧ D.k = 1) ∨ (D.d = 1 ∧ D.k = 2) := by
    have hd := D.d_pos
    have hk := D.k_pos
    by_cases hd' : D.d = 2
    · rw [hd'] at hdk
      exact Or.inl ⟨hd', by omega⟩
    · omega
  have hdvd (j : ℕ) (hj : j ∣ 60) : ∀ᶠ n in U, j ∣ n := hS.mono fun _ hn => hj.trans hn.1
  rcases htypes with ⟨hd, hk⟩ | ⟨hd, hk⟩ | ⟨hd, hk⟩
  · apply D.no_straddle_of_dvd hP (h := 6) (by simp [hk]) (by simp [hd])
      (hdvd _ (by simp [hd]))
    norm_num [A10.PrefixDonor.left, A10.PrefixDonor.right, hd, hk]
    exact ⟨by linarith only [ha₁, hs₁, D.b_le, hm], by linarith only [ha, hb, hm]⟩
  · apply D.no_straddle_of_dvd hP (h := 5) (by simp [hk]) (by simp [hd])
      (hdvd _ (by simp [hd]))
    norm_num [A10.PrefixDonor.left, A10.PrefixDonor.right, hd, hk]
    exact ⟨by linarith only [ha₁, hs₁, D.b_le, hm], by linarith only [ha, hb, hm]⟩
  · apply D.no_straddle_of_dvd hP (h := 5) (by simp [hk]) (by simp [hd])
      (hdvd _ (by simp [hd]))
    norm_num [A10.PrefixDonor.left, A10.PrefixDonor.right, hd, hk]
    exact ⟨by linarith only [ha₁, hs₁, D.b_le, hm], by linarith only [ha, hb, hm]⟩

/-- The upper G15 cutoff strip follows from P7 and the translated Lev donor. -/
theorem g15_upper_large_scaled {s : ℝ} (hs₀ : 7 / 24 ≤ s) (hs₁ : s ≤ 8 / 27) :
    ScaledPrefixBound 60 s ((2 * s - 1 / 6) / 7) (17 / 200) s := by
  apply Shared.scaledPrefixBound_of_profiles
  intro U S P a hP hS _ ha has hex
  have hs : s ≤ 3 / 10 := by linarith only [hs₁]
  have hmono := Shared.profile_monotone hP.toIsProfile hs
  by_cases hlarge : 3 / 20 ≤ a
  · have hcap := A10.p7Large_scaled.profile_le hP hS hlarge (has.trans hs)
    linarith only [hcap, hmono, hs₀, hex]
  have ha₁ : a ≤ 3 / 20 := le_of_not_ge hlarge
  by_cases hsmall : a ≤ 2 * ((2 * s - 1 / 6) / 7)
  · have hcap := (A10.p7_scaled ha ha₁).profile_le hP hS ha le_rfl
    have htarget : max (3 / 55) (a / 2) ≤ (2 * s - 1 / 6) / 7 :=
      max_le (by linarith only [hs₀]) (by linarith only [hsmall])
    exact hex.not_ge (hmono.trans (hcap.trans htarget))
  exact g15_excess_no_donor hP hS hs₀ hs₁ (le_of_not_ge hsmall) ha₁ hex

end Erdos361.Row16
