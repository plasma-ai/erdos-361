module

public import Erdos361.Exact.SevenEarlyIntegralBound
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Strictness of the rank integral below eight twenty-sevenths

At the four prime orders below twenty-one only the full quotient
contributes. All larger odd orders admit the same seven rate bounds
and save at least one twenty-first on the two-label interval.
-/

@[expose] public section

namespace Erdos361.Reciprocal

private noncomputable def primeRate (e h : ℕ) : ℝ :=
  (sevenEarlyRank e h e : ℝ) / e

private theorem prime_rate_bound {e : ℕ} (he : 11 ≤ e) (hp : Nat.Prime e)
    (h : ℕ) (_hl : 1 ≤ h) (hu : h ≤ 10) :
    sevenEarlyRate e h ≤ primeRate e (min h 7) := by
  apply seven_early_rate_le he (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  intro l hd hn
  rcases (Nat.dvd_prime hp).mp hd with rfl | rfl
  · exact (hn (by decide)).elim
  rw [div_mul_cancel₀ _ (Nat.cast_pos.mpr hp.pos).ne']
  change (sevenEarlyRank l h l : ℝ) ≤ _
  apply Nat.cast_le.mpr
  rcases le_or_gt h 7 with h' | h'
  · rw [min_eq_left h']
  · interval_cases h <;> norm_num [sevenEarlyRank] <;> omega

private theorem prime_rate_decreasing {e : ℕ} (he : 11 ≤ e)
    (h : ℕ) (hl : 1 ≤ h) (hu : h ≤ 6) : primeRate e (h + 1) ≤ primeRate e h := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg e)
  apply Nat.cast_le.mpr
  interval_cases h <;> norm_num [sevenEarlyRank] <;> omega

private def largeRatio : ℕ → ℕ × ℕ
  | 1 => (4, 11)
  | 2 => (2, 7)
  | 3 => (2, 9)
  | 4 => (2, 11)
  | 5 => (2, 13)
  | _ => (1, 7)

private noncomputable def largeRate (h : ℕ) : ℝ :=
  ((largeRatio h).1 : ℝ) / (largeRatio h).2

private theorem large_rate_bound {e : ℕ} (he : 21 ≤ e) (ho : Odd e)
    (h : ℕ) (hl : 1 ≤ h) (hu : h ≤ 10) :
    sevenEarlyRate e h ≤ largeRate (min h 7) := by
  apply seven_early_rate_le (by omega) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  intro l hd hn
  have hl₇ : 7 ≤ l := by
    have hl₀ := Nat.pos_of_dvd_of_pos hd (by omega : 0 < e)
    by_contra! h
    interval_cases l <;> exact hn (by decide)
  have hpos : 0 < (largeRatio (min h 7)).2 := by
    interval_cases h <;> decide
  have hcount : sevenEarlyRank e h l * (largeRatio (min h 7)).2 ≤
      (largeRatio (min h 7)).1 * l := by
    obtain ⟨k, hk⟩ := Odd.of_dvd_nat ho hd
    have hcases : l = 7 ∨ l = 9 ∨ l = 11 ∨ 13 ≤ l := by omega
    rcases hcases with rfl | rfl | rfl | _
    all_goals
      interval_cases h <;> norm_num [sevenEarlyRank, largeRatio] <;> (try split_ifs) <;> omega
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (Nat.cast_pos.mpr hpos)).mpr
  exact_mod_cast hcount

private theorem large_rate_decreasing (h : ℕ) (hl : 1 ≤ h) (hu : h ≤ 6) :
    largeRate (h + 1) ≤ largeRate h := by
  interval_cases h <;> norm_num [largeRate, largeRatio]

/-- At every eligible odd order at least eleven, the integral of
the rank bounds is strictly below the order-seven construction. -/
theorem seven_early_integral {s a ell : ℝ} {e : ℕ} (hl : 31 / 120 ≤ s) (hu : s ≤ 8 / 27)
    (ha : 0 ≤ a) (hb : a ≤ 7 / 60) (hsa : 27 / 100 ≤ s ∨ 1 / 25 ≤ a)
    (hloss : ell = 2 * s - max 0 (min (3 * a / 4) (4 * s - 1 - 5 * a / 2)))
    (he : 11 ≤ e) (ho : Odd e) (hd : ¬e ∣ 60) :
    sevenEarlyIntegral s a ell e < (2 * s - 1 / 6) / 7 := by
  have has : a ≤ s := by linarith only [hl, hb]
  have hlow : 2 * s - 3 * a / 4 ≤ ell := by
    rw [hloss]
    exact sub_le_sub_left (max_le (by linarith only [ha]) (min_le_left _ _)) _
  have h₀ : 0 ≤ ell := by linarith only [hl, hb, hlow]
  have h₁ : ell ≤ 2 * s := by rw [hloss]; exact sub_le_self _ (le_max_left _ _)
  rcases lt_or_ge e 21 with hsmall | hlarge
  · have hcases : e = 11 ∨ e = 13 ∨ e = 17 ∨ e = 19 := by
      have h15 : e ≠ 15 := by rintro rfl; exact hd (by decide)
      obtain ⟨k, hk⟩ := ho
      omega
    have hp : Nat.Prime e := by rcases hcases with rfl | rfl | rfl | rfl <;> decide
    have h := seven_early_integral_bound (primeRate e) hu has h₀ h₁ (prime_rate_bound he hp)
      (prime_rate_decreasing he) (le_refl 0) (Or.inl rfl)
    rcases hcases with rfl | rfl | rfl | rfl
    all_goals
      norm_num [primeRate, sevenEarlyRank] at h
      rcases hsa with hs | hs <;> linarith only [h, hlow, ha, hl, hs]
  · have hgain : 2 / (e : ℝ) ≤ largeRate 7 - 1 / 21 := by
      have he' : (21 : ℝ) ≤ e := by exact_mod_cast hlarge
      norm_num [largeRate, largeRatio]
      apply (div_le_iff₀ (by linarith only [he'] : (0 : ℝ) < e)).mpr
      linarith only [he']
    have h := seven_early_integral_bound largeRate hu has h₀ h₁ (large_rate_bound hlarge ho)
      large_rate_decreasing (by norm_num) (Or.inr hgain)
    norm_num [largeRate, largeRatio] at h
    rcases le_total (4 * s - 1 - 5 * a / 2) 0 with ht | ht
    · rw [max_eq_left ((min_le_right _ _).trans ht), sub_zero] at hloss
      rcases hsa with hs | hs <;> linarith only [h, hloss, ha, hl, hs]
    · have hlow' : 1 - 2 * s + 5 * a / 2 ≤ ell := by
        have hcap := max_le ht (min_le_right (3 * a / 4) (4 * s - 1 - 5 * a / 2))
        linarith only [hcap, hloss]
      rcases hsa with hs | hs <;> linarith only [h, hlow, hlow', ht, hs]

end Erdos361.Reciprocal
