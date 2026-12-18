module

public import Erdos361.Exact.OuterLowSplit
import Erdos361.Exact.OuterLowResidualSix
import Erdos361.Exact.OuterLowResidualSeven
import Erdos361.Exact.OuterLowResidualEight
import Erdos361.Exact.OuterLowResidualNine
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Competitive low bands at the larger cutoff -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
  {P : ℝ → ℝ} {a s : ℝ} {k : ℕ}

private theorem outer_low_div (D : OuterProfileData U S P a s k) (hk : k ≤ 9)
    (h9 : k = 9 → ∀ᶠ n : ℕ in U, 11 ∣ n) : ∀ᶠ n : ℕ in U, outerLowMod k ∣ n := by
  have h11 : ∀ᶠ n : ℕ in U, k = 9 → 11 ∣ n := by
    by_cases h : k = 9
    · exact (h9 h).mono fun _ hn _ => hn
    · exact Eventually.of_forall fun _ he => (h he).elim
  filter_upwards [D.hd, h11] with n hd hn
  have hk6 := D.hk
  have h420 : 420 ∣ n := Nat.lcm_dvd (Nat.lcm_dvd (hd 4 (by decide) (by omega))
    (hd 3 (by decide) (by omega))) (Nat.lcm_dvd (hd 5 (by decide) (by omega))
      (hd 7 (by decide) (by omega)))
  rcases eq_or_lt_of_le hk6 with rfl | hk7
  · exact h420
  have h840 : 840 ∣ n := Nat.lcm_dvd h420 (hd 8 (by decide) (by omega))
  rcases eq_or_lt_of_le (show 7 ≤ k by omega) with rfl | hk8
  · exact h840
  have h2520 : 2520 ∣ n := Nat.lcm_dvd h840 (hd 9 (by decide) (by omega))
  rcases eq_or_lt_of_le (show 8 ≤ k by omega) with rfl | hk9
  · exact h2520
  have he : k = 9 := by omega
  subst k
  exact Nat.lcm_dvd h2520 (hn rfl)

/-- The larger cutoff preserves primitivity and gives both normalizations
of the competitive mass bound. -/
theorem outer_low_data (D : OuterProfileData U S P a s k) (hg : OuterGcd U S s)
    (hk : k ≤ 9) (h9 : k = 9 → ∀ᶠ n : ℕ in U, 11 ∣ n) :
    OuterLowData U S P a (max s (bandJoin k)) k := by
  have hk6 := D.hk
  have hJoin : bandJoin k < 1 / (k : ℝ) := by
    interval_cases k <;> norm_num [bandJoin, bandBaseline]
  have hst : s ≤ max s (bandJoin k) := le_max_left _ _
  have hm : max s (bandJoin k) - 1 / ((k : ℝ) + 1) ≤ P (max s (bandJoin k)) := by
    rcases le_total s (bandJoin k) with hl | hu
    · rw [max_eq_right hl]
      have hj := D.hj
      interval_cases k <;> norm_num [bandJoin, bandBaseline] at hj ⊢ <;> linarith
    · rw [max_eq_left hu]
      exact le_trans (le_max_right _ _) D.hm
  refine ⟨D.hP, D.hk, hk, D.hx, ?_, outer_low_div D hk h9, le_max_right _ _,
    max_lt D.hu hJoin, D.hs.trans hst, ?_, hm⟩
  · filter_upwards [hg] with n hn
    apply Nat.eq_one_of_dvd_one
    rw [← hn]
    apply Finset.dvd_gcd
    intro z hz
    obtain ⟨⟨hz0, hzs⟩, hzS⟩ := mem_prefixMembers.mp hz
    exact Finset.gcd_dvd (f := id) (mem_prefixMembers.mpr ⟨⟨hz0,
      hzs.trans (Nat.floor_mono (mul_le_mul_of_nonneg_right hst (Nat.cast_nonneg _)))⟩, hzS⟩)
  · apply le_trans _ hm
    have hl : bandJoin k ≤ max s (bandJoin k) := le_max_right _ _
    interval_cases k <;> norm_num only [bandJoin, bandBaseline, Nat.cast_ofNat] at hl ⊢ <;> linarith

/-- Below the large-scale threshold, no large top quotient remains
after the shifted cases are excluded. -/
theorem outer_low_not_residual (D : OuterProfileData U S P a s k) (hk : k ≤ 9)
    (ha : ¬ OuterLargeScale k a s) (hdiv : ∀ᶠ n : ℕ in U, outerLowMod k ∣ n)
    (R : OuterLowResidual U S k) : False := by
  have hb : a ≤ ((k : ℝ) + 3 - ((k + 1) / 2 : ℕ)) * bandBaseline k :=
    le_of_not_gt fun h => ha (Or.inl ⟨hk, h⟩)
  have hk6 := D.hk
  interval_cases k
  · exact outer_low_residual_six D hdiv (by norm_num [bandBaseline] at hb ⊢; linarith) R
  · exact outer_low_residual_seven D hdiv (by norm_num [bandBaseline] at hb ⊢; linarith) R
  · exact outer_low_residual_eight D hdiv (by norm_num [bandBaseline] at hb ⊢; linarith) R
  · exact outer_low_residual_nine D hdiv (by norm_num [bandBaseline] at hb ⊢; linarith) R

end Erdos361.Reciprocal
