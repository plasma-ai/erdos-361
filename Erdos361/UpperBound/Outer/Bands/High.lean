module

public import Erdos361.UpperBound.SemigroupReduction
import Erdos361.UpperBound.Outer.Bands.Compression
import Erdos361.UpperBound.Outer.Bands.HighArithmetic
import Erdos361.UpperBound.Outer.Bands.Sparse
import Erdos361.UpperBound.Outer.Dense
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The semigroup upper bound from band 225 onward -/

@[expose] public section

namespace Erdos361

/-- The semigroup upper bound on each reciprocal band of index at least 225. -/
theorem semigroupUpperAt_of_225_le {k : ℕ} (hk : 225 ≤ k) {s : ℝ}
    (hks : 1 / ((k : ℝ) + 1) ≤ s) (hks' : s ≤ 1 / k) : SemigroupUpperAt s := by
  classical
  intro ε hε
  let N₀ : ℝ := 4000 * ((k : ℝ) + 1) ^ 2 * ((k : ℝ) + 3)
  refine ⟨⌈max (3 / ε) N₀⌉₊ + 1, fun n hn S hnS => ?_⟩
  have hmax : max (3 / ε) N₀ ≤ n :=
    (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_succ _).trans hn)
  have hεn : 3 ≤ n * ε := by
    have h := (le_max_left _ _).trans hmax
    rwa [div_le_iff₀ hε] at h
  have hN : 4000 * ((k : ℝ) + 1) ^ 2 * ((k : ℝ) + 3) ≤ n := (le_max_right _ _).trans hmax
  have hk' : (225 : ℝ) ≤ k := by exact_mod_cast hk
  have hs : 0 < s := lt_of_lt_of_le (by positivity) hks
  have hn0 : 0 < n := by
    by_contra hn0
    exact hnS ((show n = 0 by omega) ▸ S.zero_mem)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hs225 : s ≤ 1 / 225 := hks'.trans (one_div_le_one_div_of_le (by norm_num) hk')
  have hs2 : s ≤ 1 / 2 := hs225.trans (by norm_num)
  have hBL := bandBase_le_lowCutoffCandidate (by omega) hks hks' hs2 n
  have hB0 : 0 < bandBase k s := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hnBL : (n : ℝ) * bandBase k s ≤ n * lowCutoffCandidate s n :=
    mul_le_mul_of_nonneg_left hBL (Nat.cast_nonneg n)
  have hnL : 0 ≤ (n : ℝ) * lowCutoffCandidate s n :=
    le_trans (mul_nonneg (Nat.cast_nonneg n) hB0.le) hnBL
  suffices h : (semigroupPrefixCard S ⌊s * n⌋₊ : ℝ) ≤ n * lowCutoffCandidate s n + 3 by
    rw [mul_add]
    linarith
  -- A non-divisor through `k + 1` gives the linear bound.
  by_cases hdiv : ∀ i, 0 < i → i ≤ k + 1 → i ∣ n
  swap
  · simp only [not_forall] at hdiv
    obtain ⟨q, hq0, hqk, hqn⟩ := hdiv
    have hqs : ((q : ℝ) - 1) * s ≤ 1 := by
      have hqR : (q : ℝ) - 1 ≤ k := by
        have : (q : ℝ) ≤ k + 1 := by exact_mod_cast hqk
        linarith
      have hq1 : (0 : ℝ) ≤ (q : ℝ) - 1 := by
        have : (1 : ℝ) ≤ q := by exact_mod_cast hq0
        linarith
      have hks1 : (k : ℝ) * s ≤ 1 := by
        rw [le_div_iff₀ (by positivity)] at hks'
        linarith
      nlinarith
    have := semigroupPrefixCard_le_of_not_dvd hs hs2 hq0 hqn hqs hnS
    linarith
  -- Without positive members the count is zero.
  by_cases hpos : ∃ y, y ∈ S ∧ 0 < y
  swap
  · have hzero : semigroupPrefixCard S ⌊s * n⌋₊ = 0 := by
      unfold semigroupPrefixCard
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro m hm hmS
      exact hpos ⟨m, hmS, (Finset.mem_Icc.mp hm).1⟩
    rw [hzero, Nat.cast_zero]
    linarith
  obtain ⟨x, ⟨hxS, hx0⟩, hxmin⟩ : ∃ x, (x ∈ S ∧ 0 < x) ∧ ∀ y ∈ S, 0 < y → x ≤ y :=
    ⟨Nat.find hpos, Nat.find_spec hpos, fun y hyS hy0 => Nat.find_min' hpos ⟨hyS, hy0⟩⟩
  rcases lt_or_ge (20 * (x : ℝ)) (3 * s * n) with hlow | hlarge
  · by_cases hsparse : SparsePhases S n x ⌊s * n⌋₊ (2 * k - 2)
    · have hbound := semigroupPrefixCard_le_of_sparsePhases_sharp (by omega) hks hks' hnS hxS hx0
        hxmin hdiv hsparse
      have hlow' : 20 * ((x : ℝ) / n) ≤ 3 * s := by
        rw [mul_div_assoc', div_le_iff₀ hnR]
        exact hlow.le
      have hclose := sparse_closing_of_225_le hk hks hks' (a := (x : ℝ) / n)
        (by positivity) hlow'
      dsimp only at hbound hclose
      have heq : (n : ℝ) *
          ((1 - s) / (2 * k - 2) ^ 2 * (3 * ((2 * k - 2) * s / (1 - s)) ^ 2 / 4 + 7 / 12) +
            ((2 * k - 2) * s / (1 - s)) * (x / n) / (2 * (2 * k - 2)) +
            7 * (x / n) ^ 2 / (16 * (1 - s))) =
          n * ((1 - s) / (2 * k - 2) ^ 2 * (3 * ((2 * k - 2) * s / (1 - s)) ^ 2 / 4 + 7 / 12)) +
            ((2 * k - 2) * s / (1 - s)) * x / (2 * (2 * k - 2)) +
            7 * (x : ℝ) ^ 2 / (16 * n * (1 - s)) := by
        field_simp
      have h := mul_lt_mul_of_pos_left hclose hnR
      rw [heq] at h
      linarith
    · have hxE : x ≤ ⌊s * n⌋₊ := by
        apply Nat.le_floor
        have : 0 ≤ s * n := by positivity
        linarith
      have := semigroupPrefixCard_le_of_not_sparsePhases (by omega) hks hks' hnS hxS hx0 hxE hdiv
        hsparse
      linarith
  · have hs1 : 1 ≤ ((k : ℝ) + 1) * s := by
      rw [div_le_iff₀ (by positivity)] at hks
      linarith
    have hN' : ((k : ℝ) + 3) ≤ s ^ 2 / 4000 * n := by
      have h := mul_le_mul_of_nonneg_left hN (sq_nonneg s)
      have hsq : 1 ≤ (((k : ℝ) + 1) * s) ^ 2 := one_le_pow₀ hs1
      have ht := mul_le_mul_of_nonneg_left hsq
        (show (0 : ℝ) ≤ 4000 * ((k : ℝ) + 3) by positivity)
      nlinarith
    have hq := compression_margin_of_225_le hk hks hks'
    have hscaled := mul_le_mul_of_nonneg_left hq (sq_nonneg (n : ℝ))
    have hlarge' : (3 * s * n / 20) ^ 2 ≤ (x : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    have hmargin : (s * n + n * bandBase k s) ^ 2 - n * (n * bandBase k s) +
        n * ((k : ℝ) + 3) ≤ (x : ℝ) ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left hN' hnR.le]
    have := semigroupPrefixCard_le_of_compression (by omega) hks hks' hnS hxS hx0 hxmin hmargin
    linarith

end Erdos361
