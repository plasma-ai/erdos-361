module

public import Erdos361.UpperBound.Shared.Scaled
import Erdos361.UpperBound.Anchors.A9.Anchor
import Erdos361.UpperBound.Anchors.A10.Fourfold
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.Row13.Deletion
import Erdos361.UpperBound.Rows.Row20.Exterior
import Erdos361.UpperBound.Shared.Primes
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The small and large minimum ranges in Row 15 -/

@[expose] public section

open Filter

namespace Erdos361.Row15

/-- Removing complete least periods costs at most two sevenths of the removed width. -/
private theorem profile_le_after_periods {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (hP : StandingProfile U S P a) (h60 : ∀ᶠ n in U, 60 ∣ n)
    (ha : 0 < a) (hs : s ≤ 37 / 150) (j : ℕ) (hbottom : 1 / 6 ≤ s - (j : ℝ) * a) :
    P s ≤ P (s - (j : ℝ) * a) + 2 * (j : ℝ) * a / 7 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.cast_succ, add_mul, one_mul] at hbottom
    have hj : 0 ≤ (j : ℝ) * a := by positivity
    have hprev : 1 / 6 ≤ s - (j : ℝ) * a := by linarith
    have ht : 0 ≤ s - (j : ℝ) * a := by linarith
    have hbudget : 4 * (s - (j : ℝ) * a) ≤ 1 + a := by linarith
    have hwin := A10.fourfold_window hP (leastPositive_actualPeriod hP ha) h60 ht hbudget
    rw [windowMass, show s - (j : ℝ) * a - a = s - (j * a + a) by ring] at hwin
    rw [Nat.cast_succ, add_mul, one_mul]
    have hbefore := ih hprev
    linarith

/-- A positive least element up to `s-1/6` can be removed in complete periods down to A9. -/
private theorem small_positive_profile {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 60 ∣ n ∧ 0 < leastPositive (S n))
    (hs₀ : 5 / 24 ≤ s) (hs₁ : s ≤ 37 / 150) (ha : 0 < a) (has : a ≤ s - 1 / 6) :
    P s ≤ (2 * s - 1 / 6) / 7 := by
  have h60 := hS.mono fun _ hn => hn.1
  obtain ⟨j, hjlo, hjhi⟩ : ∃ j : ℕ, 1 / 6 ≤ s - (j : ℝ) * a ∧ s - (j : ℝ) * a ≤ 5 / 24 := by
    by_cases ha' : a ≤ 1 / 24
    · let q := (s - 5 / 24) / a
      have hq : 0 ≤ q := div_nonneg (sub_nonneg.mpr hs₀) ha.le
      have hremoved := (div_le_iff₀ ha).mp (Nat.le_ceil q)
      have hleft := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one hq) ha
      rw [add_mul, one_mul, show q * a = s - 5 / 24 from div_mul_cancel₀ _ ha.ne'] at hleft
      exact ⟨⌈q⌉₊, by linarith, by linarith⟩
    · exact ⟨1, by norm_num; linarith, by norm_num; linarith⟩
  have hA := (anchorA9 hjlo hjhi).profile_le hP hS ha.le (by linarith)
  have hperiods := profile_le_after_periods hP h60 ha hs₁ j hjlo
  linarith

/-- On the cutoff range above the A9 anchor, small minima satisfy the Row 15 ramp. -/
theorem small_minimum_scaled {s : ℝ} (hs₀ : 5 / 24 ≤ s) (hs₁ : s ≤ 37 / 150) :
    ScaledPrefixBound 60 s ((2 * s - 1 / 6) / 7) 0 (s - 1 / 6) := by
  apply Shared.scaledPrefixBound_of_profiles
  intro U S P a hP hS ha _ has hex
  rcases ha.eq_or_lt with rfl | ha
  · let ε := min ((s - 1 / 6) / 2) ((P s - (2 * s - 1 / 6) / 7) / 2)
    have hε : 0 < ε := lt_min (by linarith) (by linarith)
    obtain ⟨S', P', hP', hmin', hloss⟩ := exists_deletedProfile hP (hS.mono fun _ hn => hn.2) hε
    have h60 := hS.mono fun _ hn => hn.1
    have hεs : ε ≤ s - 1 / 6 := (min_le_left _ _).trans (by linarith)
    have hsmall := small_positive_profile hP' (h60.and hmin') hs₀ hs₁ hε hεs
    linarith only [hsmall, hloss s, min_le_right ((s - 1 / 6) / 2)
      ((P s - (2 * s - 1 / 6) / 7) / 2), hex]
  · exact hex.not_ge (small_positive_profile hP hS hs₀ hs₁ ha has)

/-- A large minimum places the prefix inside a fivefold centered interval whose radius
is at most the Row 15 ramp. -/
theorem large_minimum_scaled {s : ℝ} (hs₀ : 5 / 24 ≤ s) (hs₁ : s ≤ 37 / 150) :
    ScaledPrefixBound 60 s ((2 * s - 1 / 6) / 7) (1 / 5 - (2 * s - 1 / 6) / 7) s := by
  apply Shared.scaledPrefixBound_of_profiles
  intro U S P a hP _ _ ha has hex
  let ρ := max (1 / 5 - a) (s - 1 / 5)
  have hρs : s - 1 / 5 ≤ ρ := le_max_right _ _
  have hρa : 1 / 5 - a ≤ ρ := le_max_left _ _
  have hρ : 0 ≤ ρ := by linarith
  have hrad : ρ ≤ (2 * s - 1 / 6) / 7 := max_le (by linarith) (by linarith)
  have hlo : 1 / 5 - ρ ≤ a := by linarith
  have hhi : a ≤ 1 / 5 + ρ := by linarith
  have hcenter := Row20.centered_le_radius hP (by linarith : 0 < a)
    (h := 5) (by decide) hρ (by simpa using hlo) (by simpa using hhi)
  norm_num at hcenter
  rw [Shared.profileZeroBelowScale U S P a hP.toIsProfile hP.scale _ hlo, add_zero] at hcenter
  have hmono := Shared.profile_monotone hP.toIsProfile (show s ≤ 1 / 5 + ρ by linarith)
  exact hex.not_ge (hmono.trans (hcenter.trans hrad))

end Erdos361.Row15
