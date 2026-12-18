module

public import Erdos361.UpperBound.Outer.Rows
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Reverse pairs with a central saving

Keep a whole number of periods below the cutoff, leaving room for one
extra period. Opposite endpoints then sum to at most the cutoff, and a
positive proportion also satisfy the stronger central bounds.
-/

@[expose] public section

namespace Erdos361.Reciprocal

/-- A uniform loss on the central pairs saves a fixed fraction of the
cutoff, up to the cost of the two periods at the upper end. -/
theorem zero_average {S : AddSubmonoid ℕ} {x N : ℕ} {r γ : ℝ}
    (hxS : x ∈ S) (hx : 0 < x) (hmin : ∀ y ∈ S, 0 < y → x ≤ y)
    (hsize : x * 500 ≤ N) (hg : 0 < γ) (hgr : γ ≤ r) (_hr : r ≤ 1)
    (hpair : ∀ Y Z : ℕ, Y + Z ≤ N →
      ((rowResidues S x Y).card : ℝ) + (rowResidues S x Z).card ≤ 2 * r * x)
    (hcenter : ∀ Y Z : ℕ, Y + Z ≤ N → 5 * Y ≤ 2 * N → 3 * Z ≤ 2 * N →
      ((rowResidues S x Y).card : ℝ) + (rowResidues S x Z).card ≤ (2 * r - γ) * x) :
    (semigroupPrefixCard S N : ℝ) ≤ (r - γ / 100) * N + 100 * x := by
  let K := N / x - 1
  let t (i : ℕ) := (K - i) * x
  let f (i : ℕ) : ℝ := (rowResidues S x (t i)).card
  let E := Finset.Ioc (3 * K / 5) (13 * K / 20)
  have hdiv : 500 ≤ N / x := (Nat.le_div_iff_mul_le hx).mpr (by omega)
  have hK : 499 ≤ K := by dsimp [K]; omega
  have hwhole : K * x + x ≤ N ∧ N ≤ K * x + 2 * x := by
    have heq : K * x + x = N / x * x := by
      rw [← Nat.succ_mul, show K.succ = N / x by dsimp [K]; omega]
    have hmod := Nat.mod_lt N hx
    rw [Nat.mod_eq_sub_div_mul] at hmod
    have := Nat.div_mul_le_self N x
    omega
  have hsum : ∑ i ∈ Finset.range K, f i = (semigroupPrefixCard S (K * x) : ℝ) := by
    rw [semigroupPrefixCard_eq_sum_rowResidues hxS hx hmin, Nat.mul_div_cancel _ hx]
    simp only [f, t, Nat.sub_mul, Nat.cast_sum]
  have hpoint (i : ℕ) (hi : i ∈ Finset.range K) :
      f i + f (K - 1 - i) ≤ 2 * r * x - if i ∈ E then γ * x else 0 := by
    have hiK := Finset.mem_range.mp hi
    have hsum : t i + t (K - 1 - i) ≤ N := by
      dsimp [t]
      rw [← Nat.add_mul, show K - i + (K - (K - 1 - i)) = K + 1 by omega, Nat.succ_mul]
      exact hwhole.1
    by_cases hiE : i ∈ E
    · rw [ite_eq_left hiE, ← sub_mul]
      obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hiE
      apply hcenter _ _ hsum
      · have h := Nat.mul_le_mul_right x (show 5 * (K - i) ≤ 2 * K by omega)
        simpa only [t, Nat.mul_assoc] using h.trans
          (by rw [Nat.mul_assoc]; omega : 2 * K * x ≤ 2 * N)
      · have h := Nat.mul_le_mul_right x (show 3 * (K - (K - 1 - i)) ≤ 2 * K by omega)
        simpa only [t, Nat.mul_assoc] using h.trans
          (by rw [Nat.mul_assoc]; omega : 2 * K * x ≤ 2 * N)
    · rw [ite_eq_right hiE, sub_zero]
      exact hpair _ _ hsum
  have htotal := Finset.sum_le_sum hpoint
  rw [Finset.sum_add_distrib, Finset.sum_range_reflect, hsum, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.sum_filter] at htotal
  have hfilter : (Finset.range K).filter (· ∈ E) = E := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, E, Finset.mem_Ioc]
    omega
  rw [hfilter, Finset.sum_const, nsmul_eq_mul] at htotal
  have hlen : (K : ℝ) ≤ 50 * E.card := by
    exact_mod_cast (show K ≤ 50 * E.card by dsimp [E]; rw [Nat.card_Ioc]; omega)
  have hbudget : (K : ℝ) * x ≤ N := by exact_mod_cast (show K * x ≤ N by omega)
  have hstrip : (semigroupPrefixCard S N : ℝ) ≤ semigroupPrefixCard S (K * x) + 2 * (x : ℝ) := by
    exact_mod_cast (Shared.semigroupPrefixCard_le_add S (show K * x ≤ N by omega)).trans
      (Nat.add_le_add_left (show N - K * x ≤ 2 * x by omega) _)
  have hsaving := mul_le_mul_of_nonneg_right hlen (by positivity : 0 ≤ γ * x)
  have hfront := mul_le_mul_of_nonneg_left hbudget (by linarith : 0 ≤ r - γ / 100)
  linarith [Nat.cast_nonneg (α := ℝ) x]

end Erdos361.Reciprocal
