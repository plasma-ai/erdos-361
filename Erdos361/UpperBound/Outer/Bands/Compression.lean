module

public import Erdos361.UpperBound.Outer.Large
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Compression with an explicit quadratic margin

The compressed Lev window works on any band with sufficiently large least element. The
quadratic test is stated in the original integer scale, allowing the numerical margin to
depend on the band. -/

@[expose] public section

namespace Erdos361

/-- A quadratic margin at the band base verifies the lower bound on the arity of the
compressed Lev window. -/
private theorem succ_mul_le_of_compression {k : ℕ} (hk : 10 ≤ k) {s : ℝ}
    (hs : 1 / ((k : ℝ) + 1) ≤ s) (hs' : s ≤ 1 / k) {n x β T d κ : ℝ}
    (hn0 : 0 ≤ n) (hdk : d ≤ k + 3) (hβ : β ≤ s * n)
    (hTlo : n * bandBase k s ≤ T) (hTβ : T ≤ β - x) (hx : 0 ≤ x) (hTd : 2 * d ≤ T)
    (hmargin : (s * n + n * bandBase k s) ^ 2 - n * (n * bandBase k s) +
      n * ((k : ℝ) + 3) ≤ x ^ 2)
    (hκ : (κ + 1) * (T - d) ≤ β - x + T - 2 * d)
    (hd : 0 < d) : (κ + 1) * (x + β + T) ≤ n := by
  set B := bandBase k s
  have hB0 : 0 ≤ B := (by positivity : (0 : ℝ) ≤ 1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))).trans
    (le_max_left _ _)
  have hk' : (10 : ℝ) ≤ k := by exact_mod_cast hk
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs
  have hs10 : s ≤ 1 / 10 := hs'.trans (one_div_le_one_div_of_le (by norm_num) hk')
  have hnB : n * B ≤ n * s := by
    have h := bandBase_le_sq (by omega) hs hs'
    have hs2 : s ^ 2 ≤ s := by nlinarith [mul_nonneg hs0.le (show 0 ≤ 1 - s by linarith)]
    exact mul_le_mul_of_nonneg_left (h.trans hs2) hn0
  have hfac : T + n * B + 2 * (s * n) - n ≤ 0 := by
    have h := mul_le_mul_of_nonneg_right hs10 hn0
    linarith
  have hφ₁ : (s * n + T) ^ 2 - n * T ≤ (s * n + n * B) ^ 2 - n * (n * B) := by
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hTlo) hfac]
  have hT0 : 0 ≤ T := (mul_nonneg hn0 hB0).trans hTlo
  have hβT : (β + T) ^ 2 ≤ (s * n + T) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hφ : (β + T) ^ 2 - x ^ 2 ≤ n * (T - d) := by
    linarith [mul_le_mul_of_nonneg_left hdk hn0]
  have hP0 : 0 ≤ x + β + T := by linarith
  have h₁ : (κ + 1) * (T - d) * (x + β + T) ≤ (β - x + T - 2 * d) * (x + β + T) :=
    mul_le_mul_of_nonneg_right hκ hP0
  have h₂ : (β - x + T - 2 * d) * (x + β + T) ≤ (β + T) ^ 2 - x ^ 2 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * d) hP0]
  have hmain : (κ + 1) * (x + β + T) * (T - d) ≤ n * (T - d) := by linarith
  exact le_of_mul_le_mul_right hmain (by linarith)

/-- On a band of index at least ten, a least element meeting the quadratic compression
test gives the candidate count with an additive error of two. -/
theorem semigroupPrefixCard_le_of_compression {S : AddSubmonoid ℕ} {n x k : ℕ} {s : ℝ}
    (hk : 10 ≤ k) (hs : 1 / ((k : ℝ) + 1) ≤ s) (hs' : s ≤ 1 / k) (hn : n ∉ S) (hxS : x ∈ S)
    (hx0 : 0 < x) (hmin : ∀ y ∈ S, 0 < y → x ≤ y)
    (hmargin : (s * n + n * bandBase k s) ^ 2 - n * (n * bandBase k s) +
      n * ((k : ℝ) + 3) ≤ (x : ℝ) ^ 2) :
    (semigroupPrefixCard S ⌊s * n⌋₊ : ℝ) ≤ n * lowCutoffCandidate s n + 2 := by
  refine semigroupPrefixCard_le_of_levWindow (by omega) hs hs' hn hxS hx0 hmin ?_
  intro β T d κ hd hdk hβ hTlo hTβ hTd hκ
  exact succ_mul_le_of_compression hk hs hs' (Nat.cast_nonneg n) hdk hβ hTlo hTβ
    (Nat.cast_nonneg x) hTd hmargin hκ (by linarith)

end Erdos361
