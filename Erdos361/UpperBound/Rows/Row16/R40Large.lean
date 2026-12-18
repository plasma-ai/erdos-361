module

public import Erdos361.UpperBound.Shared.Scaled
import Erdos361.UpperBound.Anchors.A10.Fourfold
import Erdos361.UpperBound.Anchors.A10.P8Power
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.Row20.Exterior
import Erdos361.UpperBound.Shared.KneserQuotient
import Erdos361.UpperBound.Shared.Primes
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The large-minimum part of the Row 16 R40 range -/

@[expose] public section

open Filter
open scoped Pointwise

namespace Erdos361.Row16

/-- A fourfold word in its stabilizer quotient has support rate at most two sevenths. -/
private theorem fourfoldRankCap : A10.PowerRankCap 4 (2 / 7) := by
  intro n e _ C h60 he hno _ hmiss _ hpart
  have h₇ := A10.seven_le_of_not_dvd_sixty he fun hd => hno (hd.trans h60)
  have hEven := even_iff_two_dvd.mpr ((by decide : 2 ∣ 60).trans h60)
  rw [show (4 : ℕ) • C = 2 • C + 2 • C by rw [← add_nsmul]] at hmiss
  have hhalf := Shared.halfWordZMod e n (2 • C) hmiss
  have hk := hpart 2 (by decide) (by decide)
  have hC : 7 * C.card ≤ 2 * e := by
    rcases Nat.even_or_odd e with h | h
    · have hh := hhalf.2 h hEven
      omega
    · have hh := hhalf.1 h
      omega
  have hC' : 7 * (C.card : ℝ) ≤ 2 * e := by exact_mod_cast hC
  exact (div_le_iff₀ (Nat.cast_pos.mpr he)).mpr (by linarith only [hC'])

/-- The R40 benchmark holds when the full prefix fits in its last least-period window. -/
theorem r40_large_profile {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 60 ∣ n ∧ 0 < leastPositive (S n))
    (hs₀ : 31 / 120 ≤ s) (hs₁ : s ≤ 8 / 29) (ha : s / 2 ≤ a) (has : a ≤ s) :
    P s ≤ (2 * s - 1 / 6) / 7 := by
  have ha₀ : 0 < a := by linarith only [ha, hs₀]
  have hs : 0 ≤ s := by linarith only [hs₀]
  have hgoal : (1 / 20 : ℝ) ≤ (2 * s - 1 / 6) / 7 := by linarith only [hs₀]
  apply le_trans _ hgoal
  by_cases hmin : a ≤ 1 / 5
  · have hbudget : (4 : ℝ) * s ≤ 1 + a := by linarith only [ha, hs₁]
    have hwindow := A10.projectedPower_window hP hS ha₀ hs (by decide)
      (by simpa only [Nat.cast_ofNat] using hbudget) fourfoldRankCap
    rw [windowMass, Shared.profileZeroBelowScale U S P a hP.toIsProfile hP.scale (s - a)
      (by linarith only [ha]), sub_zero, max_eq_right (sub_nonneg.mpr has)] at hwindow
    refine hwindow.trans (max_le ?_ ?_)
    · apply (min_le_left _ _).trans
      norm_num
      linarith only [hmin]
    · exact (mul_le_mul_of_nonneg_left (min_le_right a (s - a)) (by norm_num)).trans
        (by linarith only [ha, hs₁])
  · let ρ := max (1 / 4 - a) (s - 1 / 4)
    have hlow : 1 / 4 - ρ ≤ a := by linarith only [le_max_left (1 / 4 - a) (s - 1 / 4)]
    have hhigh : s ≤ 1 / 4 + ρ := by linarith only [le_max_right (1 / 4 - a) (s - 1 / 4)]
    have hρ : 0 ≤ ρ := by linarith only [hs₀, hhigh]
    have hcap := Row20.centered_le_radius hP ha₀ (h := 4) (by decide)
      hρ (by simpa only [Nat.cast_ofNat] using hlow)
      (by simpa only [Nat.cast_ofNat] using has.trans hhigh)
    norm_num only [Nat.cast_ofNat] at hcap
    rw [Shared.profileZeroBelowScale U S P a hP.toIsProfile hP.scale _ hlow, sub_zero] at hcap
    exact (Shared.profile_monotone hP.toIsProfile hhigh).trans
      (hcap.trans (max_le (by linarith only [le_of_not_ge hmin]) (by linarith only [hs₁])))

/-- On the R40 cutoff strip, all limiting minima at least half the cutoff satisfy the bound. -/
theorem r40_large_scaled {s : ℝ} (hs₀ : 31 / 120 ≤ s) (hs₁ : s ≤ 8 / 29) :
    ScaledPrefixBound 60 s ((2 * s - 1 / 6) / 7) (s / 2) s := by
  apply Shared.scaledPrefixBound_of_profiles
  intro U S P a hP hS _ ha has hex
  exact hex.not_ge (r40_large_profile hP hS hs₀ hs₁ ha has)

end Erdos361.Row16
