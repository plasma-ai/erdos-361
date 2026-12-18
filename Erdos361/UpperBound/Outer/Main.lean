module

public import Erdos361.UpperBound.Outer.Dense
public import Erdos361.UpperBound.Outer.Large
public import Erdos361.UpperBound.Outer.Statement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The outer upper bound

Every cutoff `s` in `(0, 1 / 550]` lies on the band of an index `k ≥ 550`. For a submonoid `S`
that omits `n`, the count of positive members through `⌊s n⌋` is at most `n L + 3`, where `L` is
the candidate and `B` is the band base, once `n ≥ 10000 (k + 3)³`:

- a non-divisor of `n` through `k + 1` gives the linear bound `n L + 1`;
- without positive members the count is zero;
- a least positive member `x` with `1000 x < 96 s n` gives `|S ∩ [1, ⌊s n⌋]| < n B ≤ n L`
  without a dense phase and a bound of `n L + 3` with one;
- a least positive member `x` with `1000 x ≥ 96 s n` gives `n L + 2`.

So `n ≥ 3 / ε` gives the bound `n (L + ε)`. -/

@[expose] public section

namespace Erdos361

/-- The upper bound for submonoids omitting the target at every cutoff in `(0, 1 / 550]`. -/
theorem outerSemigroupUpper : OuterSemigroupUpper := by
  classical
  intro s hs hs550 ε hε
  obtain ⟨k, hk, hks, hks'⟩ := exists_band hs hs550
  refine ⟨⌈max (3 / ε) (10000 * ((k : ℝ) + 3) ^ 3)⌉₊ + 1, fun n hn S hnS => ?_⟩
  have hmax : max (3 / ε) (10000 * ((k : ℝ) + 3) ^ 3) ≤ n := by
    have h₁ := Nat.le_ceil (max (3 / ε) (10000 * ((k : ℝ) + 3) ^ 3))
    have h₂ : ((⌈max (3 / ε) (10000 * ((k : ℝ) + 3) ^ 3)⌉₊ : ℕ) : ℝ) ≤ n := by
      exact_mod_cast (Nat.le_succ _).trans hn
    linarith
  have hεn : 3 ≤ n * ε := by
    have h := (le_max_left _ _).trans hmax
    rwa [div_le_iff₀ hε] at h
  have hN : 10000 * ((k : ℝ) + 3) ^ 3 ≤ n := (le_max_right _ _).trans hmax
  have hk' : (550 : ℝ) ≤ k := by exact_mod_cast hk
  have hs2 : s ≤ 1 / 2 := hs550.trans (by norm_num)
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
  rcases lt_or_ge (1000 * (x : ℝ)) (96 * s * n) with hlow | hlarge
  · -- A low minimum: sparse phases give less than `n B`, a dense phase `n L + 3`.
    by_cases hsparse : SparsePhases S n x ⌊s * n⌋₊ (2 * k - 2)
    · have := semigroupPrefixCard_lt_bandBase_of_sparsePhases hk hks hks' hnS hxS hx0 hxmin hdiv
        hsparse hlow
      linarith
    · have hxE : x ≤ ⌊s * n⌋₊ := by
        apply Nat.le_floor
        have : 0 ≤ s * n := by positivity
        linarith
      have := semigroupPrefixCard_le_of_not_sparsePhases (by omega) hks hks' hnS hxS hx0 hxE hdiv
        hsparse
      linarith
  · -- A large minimum gives `n L + 2`.
    have := semigroupPrefixCard_le_of_large hk hks hks' hnS hxS hxmin hlarge hN
    linarith

end Erdos361
