module

public import Erdos361.Exact.RampFiveWindow
public import Erdos361.Exact.OrderFiveStable
public import Erdos361.Exact.RampFiveReal
import Erdos361.Exact.OrderFiveRank
import Erdos361.Exact.ReciprocalExact
import Erdos361.Exact.ComplementExact
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The two exact counts outside the multiples of thirty

Use the smaller real cutoff s as the parameter. The reflected integer
prefix ends at n minus the larger cutoff minus one. At the quarter and
third, the two endpoint bonuses come from the reciprocal formulas.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- The two columns of the order-five table, with the residue formulas
on targets outside the multiples of six. -/
noncomputable def orderFiveCounts (s : ℝ) (n : ℕ) : ℕ × ℕ :=
  let M := ⌊s * n⌋₊
  let N := n - ⌊(1 - s) * n⌋₊ - 1
  if ¬ 6 ∣ n then (residueValue s n, residueValue (1 - s) n)
  else if s < 1 / 4 ∨ (¬ 4 ∣ n ∧ s < 1 / 3) then
    let q := if 4 ∣ n then 5 else 4
    (M / q + q - 2, n / 2 - N + N / q)
  else if s = 1 / 4 then
    (n / 4 - n / 5 + 4, n / 4 + 1 + n / 20 + if n % 5 = 1 ∨ n % 5 = 2 then 1 else 0)
  else if s = 1 / 3 then
    (n / 3 - n / 4 + 2 + if 4 ∣ n then 1 else 0, n / 4 + 1)
  else if s < 17 / 36 then
    (rampFiveMoreCount M n + 1, n / 2 - N + rampFiveMoreCount N n)
  else (M - n / 3 + 1 + triangularInverse (n - 2 * M), n / 6 + 1)

private theorem order_five_least {n : ℕ} (h6 : 6 ∣ n) (h5 : ¬ 5 ∣ n) :
    leastNondivisor n = if 4 ∣ n then 5 else 4 := by
  have lo := two_le_leastNondivisor n
  have hi : leastNondivisor n ≤ 5 := by
    by_contra! h
    exact h5 (dvd_of_lt_leastNondivisor (by decide) h)
  have hn := leastNondivisor_not_dvd (show 0 < n by omega)
  have h4 : 4 < leastNondivisor n → 4 ∣ n := dvd_of_lt_leastNondivisor (by decide)
  interval_cases leastNondivisor n <;> split <;> omega

/-- At the quarter the extra site in the reflected column depends
on the target modulo five. -/
private theorem order_five_quarter :
    ∀ᶠ n : ℕ in atTop, 6 ∣ n → ¬ 5 ∣ n → 4 ∣ n →
      (maximumSizeReal (1 / 4) n, maximumSizeReal (1 - 1 / 4) n) =
        orderFiveCounts (1 / 4) n := by
  filter_upwards [maximumSizeReal_reciprocal_exact 4 (by decide),
    maximumSizeReal_complement_exact 4 (by decide), eventually_ge_atTop 10] with n hl hu hn
  intro h6 h5 h4
  have hq := order_five_least h6 h5
  rw [ite_eq_left h4] at hq
  norm_num at hl hu
  norm_num [orderFiveCounts, h6, h4, hl, hu, davisValue, intervalFloor, complementValue,
    complementBonus, hq, show Odd 5 from by decide]
  omega

private theorem order_five_third :
    ∀ᶠ n : ℕ in atTop, 6 ∣ n → ¬ 5 ∣ n →
      (maximumSizeReal (1 / 3) n, maximumSizeReal (1 - 1 / 3) n) =
        orderFiveCounts (1 / 3) n := by
  filter_upwards [maximumSizeReal_reciprocal_exact 3 (by decide),
    maximumSizeReal_complement_exact 3 (by decide), eventually_ge_atTop 6] with n hl hu hn
  intro h6 h5
  have hq := order_five_least h6 h5
  norm_num at hl hu
  by_cases h4 : 4 ∣ n <;>
    norm_num [orderFiveCounts, h6, h4, hl, hu, davisValue, intervalFloor, complementValue,
      complementBonus, hq, show ¬ Odd 4 from by decide] <;> omega

private theorem order_five_below {s : ℝ} (hl : 0 < s) (hu : s < 1 / 3) :
    ∀ᶠ n : ℕ in atTop, 6 ∣ n → ¬ 5 ∣ n →
      (maximumSizeReal s n, maximumSizeReal (1 - s) n) = orderFiveCounts s n := by
  have hh : s < 1 / 2 := by linarith
  have hs : s < 1 - s := by linarith
  have ht : ∀ᶠ n in atTop, 1 / 4 < s → ¬ 60 ∣ n →
      maximumSizeReal s n = thirdOuterValue s n ∧
      maximumSizeReal (1 - s) n = thirdOuterValue (1 - s) n := by
    exact eventually_all.mpr fun h => third_outer_exact h hu
  have h₁ : s < 1 := by linarith
  have h₂ : 0 < 1 - s := by linarith
  have h₃ : 1 - s < 1 := by linarith
  filter_upwards [outer_real_exact hl h₁, outer_real_exact h₂ h₃, order_five_quarter,
    ht, eventually_gt_atTop 0] with n hlow hhigh hq ht hn
  intro h6 h5
  by_cases ho : s < 1 / 4 ∨ (¬ 4 ∣ n ∧ s < 1 / 3)
  · have he := order_five_least h6 h5
    have hb : ((leastNondivisor n : ℝ) - 1) * s < 1 := by
      rw [he]
      split
      · next h => norm_num; linarith [ho.resolve_right (fun he => he.1 h)]
      · norm_num; linarith
    rw [hlow ((outer_modulus_iff hl h₁ hn).mpr (by rwa [min_eq_left hs.le])),
      hhigh ((outer_modulus_iff h₂ h₃ hn).mpr (by rwa [sub_sub_cancel, min_eq_right hs.le]))]
    simp only [outerValue, orderFiveCounts, h6, not_true_eq_false, ho, hh.le,
      show ¬ 1 - s ≤ 1 / 2 by linarith, ite_true, ite_false, he]
  have h4 : 4 ∣ n := by
    by_contra h
    exact ho (Or.inr ⟨h, hu⟩)
  rcases (le_of_not_gt (fun h => ho (Or.inl h))).eq_or_lt with he | he
  · subst s
    exact hq h6 h5 h4
  obtain ⟨ha, hb⟩ := ht he (by omega)
  rw [ha, hb]
  have h12 : 12 ∣ n := by omega
  simp only [thirdOuterValue, orderFiveCounts, rampFiveMoreCount, he.not_gt, h6, h4, h12,
    not_true_eq_false, he.ne', hu.ne, show s < 17 / 36 by linarith, hh,
    show ¬ 1 - s < 1 / 2 by linarith, ite_true, ite_false, false_or, false_and, Nat.add_assoc]

/-- The direct table is exact up to and including the third. -/
theorem order_five_through_third {s : ℝ} (hl : 0 < s) (hu : s ≤ 1 / 3) :
    ∀ᶠ n : ℕ in atTop, ¬ 30 ∣ n →
      (maximumSizeReal s n, maximumSizeReal (1 - s) n) = orderFiveCounts s n := by
  have h : ∀ᶠ n : ℕ in atTop, 6 ∣ n → ¬ 5 ∣ n →
      (maximumSizeReal s n, maximumSizeReal (1 - s) n) = orderFiveCounts s n := by
    rcases hu.eq_or_lt with rfl | h
    · exact order_five_third
    · exact order_five_below hl h
  filter_upwards [h, residue_exact hl (by linarith),
    residue_exact (c := 1 - s) (by linarith) (by linarith)] with n he hlo hhi
  intro h30
  by_cases h6 : 6 ∣ n
  · exact he h6 (by omega)
  · simp only [orderFiveCounts, ite_eq_left h6, hlo h6, hhi h6]

private theorem order_five_ramp {s : ℝ} (hl : 1 / 3 < s) (hu : s < 17 / 36)
    (h : ∀ᶠ n in atTop, ¬ 30 ∣ n →
      maximumSizeReal s n = rampFiveMoreValue s n ∧
      maximumSizeReal (1 - s) n = rampFiveMoreValue (1 - s) n) :
    ∀ᶠ n : ℕ in atTop, ¬ 30 ∣ n →
      (maximumSizeReal s n, maximumSizeReal (1 - s) n) = orderFiveCounts s n := by
  filter_upwards [h] with n he
  intro h30
  rw [(he h30).1, (he h30).2]
  by_cases h6 : 6 ∣ n
  · simp [-one_div, orderFiveCounts, rampFiveMoreValue, h6, show ¬ s < 1 / 4 by linarith,
      show s ≠ 1 / 4 by linarith, hl.ne', hl.not_gt, hu, show s < 1 / 2 by linarith,
      show ¬ 1 - s < 1 / 2 by linarith]
  · simp [orderFiveCounts, rampFiveMoreValue, h6]

/-- The two interval entries simplify even at the midpoint. -/
theorem half_value_pair {s : ℝ} {n : ℕ} (hl : 0 < s) (hu : s ≤ 1 / 2) (h6 : 6 ∣ n) :
    (halfValue s n, halfValue (1 - s) n) =
      (⌊s * n⌋₊ - n / 3 + 1 + triangularInverse (n - 2 * ⌊s * n⌋₊), n / 6 + 1) := by
  have hm : ⌊s * n⌋₊ ≤ n / 2 := by
    have h := Nat.floor_le (show 0 ≤ s * n by positivity)
    have : 2 * ⌊s * n⌋₊ ≤ n := by
      exact_mod_cast (show 2 * (⌊s * n⌋₊ : ℝ) ≤ n by
        linarith [mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    omega
  have hn : n ≤ 2 * ⌊(1 - s) * n⌋₊ := by
    have h := Nat.lt_floor_add_one ((1 - s) * n)
    have : n < 2 * ⌊(1 - s) * n⌋₊ + 2 := by
      exact_mod_cast (show (n : ℝ) < 2 * ⌊(1 - s) * n⌋₊ + 2 by
        linarith [mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    omega
  have ht : triangularInverse 0 = 0 := by decide
  simp only [halfValue, h6, ite_true, min_eq_left hm,
    min_eq_right (show n / 2 ≤ ⌊(1 - s) * n⌋₊ by omega), Nat.sub_eq_zero_of_le hn, ht]
  congr 1
  omega

/-- On the open half interval the triangular correction in the
reflected count vanishes, including at the midpoint. -/
theorem order_five_half {s : ℝ} (hl : 17 / 36 < s) (hu : s ≤ 1 / 2) :
    ∀ᶠ n : ℕ in atTop, ¬ 30 ∣ n →
      (maximumSizeReal s n, maximumSizeReal (1 - s) n) = orderFiveCounts s n := by
  filter_upwards [half_all_exact hl (by linarith),
    half_all_exact (c := 1 - s) (by linarith) (by linarith)] with n hlo hhi
  intro _
  rw [hlo, hhi]
  by_cases h6 : 6 ∣ n
  · rw [half_value_pair (by linarith : 0 < s) hu h6]
    simp [-one_div, orderFiveCounts, h6, show ¬ s < 1 / 4 by linarith,
      show ¬ s < 1 / 3 by linarith, show s ≠ 1 / 4 by linarith,
      show s ≠ 1 / 3 by linarith, hl.not_gt]
  · simp [orderFiveCounts, halfValue, h6]

/-- At the transition both columns are the interval entries. This
also applies to multiples of thirty. -/
theorem order_five_at_join :
    ∀ᶠ n : ℕ in atTop, (maximumSizeReal (17 / 36) n, maximumSizeReal (19 / 36) n) =
      orderFiveCounts (17 / 36) n := by
  filter_upwards [order_five_endpoint,
    residue_exact (c := 17 / 36) (by norm_num) (by norm_num),
    residue_exact (c := 19 / 36) (by norm_num) (by norm_num)] with n he hlo hhi
  have hf : ⌊(17 : ℝ) / 36 * n⌋₊ = 17 * n / 36 := by
    rw [div_mul_eq_mul_div]
    simpa using Nat.floor_div_eq_div (K := ℝ) (17 * n) 36
  by_cases h6 : 6 ∣ n
  · simp [-one_div, orderFiveCounts, h6, (he h6).1, (he h6).2, hf,
      show ¬ (17 : ℝ) / 36 < 1 / 4 by norm_num, show ¬ (17 : ℝ) / 36 < 1 / 3 by norm_num,
      show (17 : ℝ) / 36 ≠ 1 / 4 by norm_num, show (17 : ℝ) / 36 ≠ 1 / 3 by norm_num]
  · simp only [orderFiveCounts, ite_eq_left h6, hlo h6, hhi h6,
      show (1 : ℝ) - 17 / 36 = 19 / 36 by norm_num]

/-- Both exact counts on the entire open interval above seven
sixteenths and through one half. -/
theorem order_five_upper {s : ℝ} (hl : 7 / 16 < s) (hu : s ≤ 1 / 2) :
    ∀ᶠ n : ℕ in atTop, ¬ 30 ∣ n →
      (maximumSizeReal s n, maximumSizeReal (1 - s) n) = orderFiveCounts s n := by
  rcases lt_trichotomy s (17 / 36) with hs | rfl | hs
  · apply order_five_ramp (by linarith) hs
    apply ramp_five_more_real_of_exact (by linarith) (by linarith)
    intro M hM
    apply ramp_five_more_of_positive (by linarith) hs _ hM
    intro _ U S P a hP hS _ he
    exact order_five_high hP hS hl hs he
  · rw [show (1 : ℝ) - 17 / 36 = 19 / 36 by norm_num]
    exact order_five_at_join.mono fun _ he _ => he
  · exact order_five_half hs hu

/-- One table gives the two exact counts up to a point strictly
beyond three eighths and for every cutoff above seven sixteenths. -/
theorem order_five_exact :
    ∃ b : ℝ, 3 / 8 < b ∧ b < 17 / 36 ∧ ∀ s : ℝ, 0 < s → s ≤ 1 / 2 →
      (s ≤ b ∨ 7 / 16 < s) →
      ∀ᶠ n : ℕ in atTop, ¬ 30 ∣ n →
        (maximumSizeReal s n, maximumSizeReal (1 - s) n) = orderFiveCounts s n := by
  obtain ⟨b, hb, hb', hr⟩ := ramp_five_beyond
  refine ⟨b, hb, hb', ?_⟩
  intro s hl hu hs
  rcases hs with h | h
  · rcases le_or_gt s (1 / 3) with h₃ | h₃
    · exact order_five_through_third hl h₃
    · exact order_five_ramp h₃ (h.trans_lt hb') (hr s h₃ h)
  · exact order_five_upper h hu

/-- For the remaining cutoffs only the positive minimum case is needed. -/
theorem order_five_of_positive {s : ℝ} (hl : 3 / 8 < s) (hu : s ≤ 7 / 16)
    (hpos : OrderFivePositive s) :
    ∀ᶠ n : ℕ in atTop, ¬ 30 ∣ n →
      (maximumSizeReal s n, maximumSizeReal (1 - s) n) = orderFiveCounts s n := by
  apply order_five_ramp (by linarith) (by linarith)
  apply ramp_five_more_real_of_exact (by linarith) (by linarith)
  exact fun _ => ramp_five_more_of_positive (by linarith) (by linarith) (fun _ => hpos)

end Erdos361.Reciprocal
