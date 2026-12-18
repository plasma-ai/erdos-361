module

public import Erdos361.RealParameters
public import Erdos361.Reciprocal.Upper
public import Erdos361.UpperBound.PrimeRamp
public import Erdos361.UpperBound.SeedReflectionUpper
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Nonconvergence for every real cutoff strictly between zero and one -/

public section

namespace Erdos361

/-- Multiples of a fixed factorial have normalized maximum uniformly below
half the cutoff, once the target is sufficiently large. -/
theorem exists_factorial_deficit {s : ℝ} (hs : 0 < s) (hu : s ≤ 1 / 2) :
    ∃ k : ℕ, ∃ d : ℝ, d < s / 2 ∧ ∃ N : ℕ, ∀ n ≥ N, k.factorial ∣ n →
      (maximumSizeReal s n : ℝ) / n ≤ d := by
  let k := ⌊1 / s⌋₊
  have hk2 : 2 ≤ k := Nat.le_floor (by
    rw [le_div_iff₀ hs]
    push_cast
    linarith)
  have hkpos : 0 < k := by omega
  have hkr : 0 < (k : ℝ) := by exact_mod_cast hkpos
  have hkr2 : (2 : ℝ) ≤ k := by exact_mod_cast hk2
  have hsmall : s ≤ 1 / (k : ℝ) := by
    have hk : (k : ℝ) ≤ 1 / s := Nat.floor_le (by positivity)
    rw [le_div_iff₀ hs] at hk
    rw [le_div_iff₀ hkr]
    linarith
  have hlarge : 1 / ((k : ℝ) + 1) < s := by
    have hk := Nat.lt_floor_add_one (1 / s)
    change 1 / s < (k : ℝ) + 1 at hk
    rw [div_lt_iff₀ hs] at hk
    rw [div_lt_iff₀ (by positivity : 0 < (k : ℝ) + 1)]
    linarith
  let b : ℝ := 1 / ((k : ℝ) * (k + 1))
  have hb : b < s / 2 := by
    have hh : b ≤ (1 / ((k : ℝ) + 1)) / 2 := by
      rw [div_div]
      apply one_div_le_one_div_of_le (by positivity)
      linarith [mul_le_mul_of_nonneg_right hkr2 (show 0 ≤ (k : ℝ) + 1 by positivity)]
    linarith
  obtain ⟨ε, hε, hεsmall⟩ := exists_rat_btwn (sub_pos.mpr hb)
  have hεq : 0 < ε := by exact_mod_cast hε
  obtain ⟨N, hNpos, hN⟩ := Reciprocal.reciprocal_leading_term_upper k ε hkpos hεq
  refine ⟨k, b + ε, by linarith, N, ?_⟩
  intro n hn hfactorial
  have hmin : min (leastNondivisor n) (k + 1) = k + 1 := by
    apply min_eq_right
    by_contra! hsmallq
    exact Reciprocal.leastNondivisor_not_dvd (hNpos.trans_le hn)
      ((Nat.dvd_factorial (by have := Reciprocal.two_le_leastNondivisor n; omega)
        (by omega)).trans hfactorial)
  have hrec := hN n hn
  rw [reciprocalCoefficient, hmin] at hrec
  have hrec' : ((maximumSize (1 / (k : ℚ)) n : ℕ) : ℝ) / n ≤ b + ε := by
    have h := (Rat.cast_le (K := ℝ)).mpr hrec
    push_cast at h
    exact h
  have hfloor := Nat.floor_mono (mul_le_mul_of_nonneg_right hsmall (Nat.cast_nonneg n))
  have hmono := maximumSizeReal_le_of_endpoint_change (1 / (k : ℝ)) s n
  rw [Nat.sub_eq_zero_of_le hfloor, Nat.add_zero] at hmono
  rw [show 1 / (k : ℝ) = ((1 / (k : ℚ) : ℚ) : ℝ) by push_cast; rfl,
    maximumSizeReal_ratCast] at hmono
  exact (div_le_div_of_nonneg_right (by exact_mod_cast hmono) (Nat.cast_nonneg n)).trans hrec'

/-- The normalized maximum has no limit at any cutoff strictly between zero
and one. Odd targets attain at least half the cutoff asymptotically. A
factorial progression stays strictly below it, using reflection above half. -/
theorem maximumSizeReal_no_limit_proved {c : ℝ} (hc : 0 < c) (hu : c < 1) :
    ¬∃ L : ℝ, Filter.Tendsto (fun n : ℕ => (maximumSizeReal c n : ℝ) / n)
      Filter.atTop (nhds L) := by
  rintro ⟨L, hL⟩
  let s := min c (1 - c)
  have hs : 0 < s := lt_min hc (by linarith)
  have hsH : s ≤ 1 / 2 := by
    rcases le_total c (1 / 2) with h | h
    · exact (min_le_left ..).trans h
    · exact (min_le_right ..).trans (by linarith)
  obtain ⟨k, d, hd, N, hlow⟩ := exists_factorial_deficit hs hsH
  let ε := (s / 2 - d) / 5
  have hε : 0 < ε := div_pos (sub_pos.mpr hd) (by norm_num)
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hL ε hε
  obtain ⟨P, hP⟩ := primeRamp_asymptotic_lower c Nat.prime_two hε
  let m := 2 * max P M + 1
  have hPm : P ≤ m := by have := le_max_left P M; dsimp [m]; omega
  have hMm : M ≤ m := by have := le_max_right P M; dsimp [m]; omega
  have hm := hP m hPm (by dsimp [m]; omega)
  have hhigh : c / 2 - ε ≤ (maximumSizeReal c m : ℝ) / m := by
    simpa [Finset.sum_range_succ, max_eq_right hc.le,
      max_eq_left (show c - 1 ≤ 0 by linarith)] using hm
  obtain ⟨Q, hQ⟩ := exists_nat_gt (2 / ε)
  let K := max Q (max M N) + 1
  let n := K * k.factorial
  have hKn : K ≤ n := Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)
  have hQn : Q ≤ n := by dsimp [K] at hKn; omega
  have hMn : M ≤ n := by dsimp [K] at hKn; omega
  have hNn : N ≤ n := by dsimp [K] at hKn; omega
  have hnr : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by dsimp [K] at hKn; omega)
  have hround : 2 / (n : ℝ) ≤ ε := by
    have hQr : (Q : ℝ) ≤ n := by exact_mod_cast hQn
    have hh := (div_lt_iff₀ hε).mp (hQ.trans_le hQr)
    exact (div_le_iff₀ hnr).mpr (by linarith)
  have hsbound := hlow n hNn (dvd_mul_left _ _)
  have hlowc : (maximumSizeReal c n : ℝ) / n ≤ d + (c - s) / 2 + ε := by
    rcases le_total c (1 / 2) with h | h
    · have heq : s = c := min_eq_left (by linarith)
      rw [← heq]
      linarith
    · have heq : s = 1 - c := min_eq_right (by linarith)
      have hrefl := div_le_div_of_nonneg_right (seedReflection_upper c n h hu.le) hnr.le
      rw [← heq, add_div, add_div, mul_div_cancel_right₀ _ hnr.ne'] at hrefl
      linarith
  have ha := (abs_le.mp (show |(maximumSizeReal c n : ℝ) / n - L| ≤ ε from (hM n hMn).le)).1
  have hb := (abs_le.mp (show |(maximumSizeReal c m : ℝ) / m - L| ≤ ε from (hM m hMm).le)).2
  dsimp [ε] at ha hb hhigh hlowc
  linarith

end Erdos361
