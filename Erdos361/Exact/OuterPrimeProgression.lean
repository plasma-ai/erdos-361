module

public import Erdos361.Exact.OuterPrimeDefs
import Erdos361.Exact.FifthLowProgression
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Endpoint bounds for distinct terms in one progression -/

@[expose] public section

namespace Erdos361.Reciprocal.OuterPrime

/-- Any 2t distinct nonnegative multiples of p sum to at least
p times the sum of the first 2t nonnegative indices. -/
theorem spacing {B : Finset ℕ} {p t : ℕ} {f : ℕ → ℕ}
    (hi : Set.InjOn f B) (hd : ∀ x ∈ B, p ∣ f x) (hc : 2 * t ≤ B.card) :
    p * (2 * t * t) ≤ (∑ x ∈ B, f x) + p * t := by
  have h := fifth_low_progression (B := B.image f) (a := 0) (d := p) (by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    simp only [zero_add]
    exact hd y hy) (2 * t)
  rw [Finset.card_image_of_injOn hi, Finset.sum_image hi, zero_add] at h
  have hdiv : 2 * t * (2 * t + 1) / 2 = t * (2 * t + 1) := by
    rw [mul_assoc, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  rw [hdiv] at h
  nlinarith only [h, Nat.mul_le_mul_right (p * (2 * t)) hc]

variable {p n N t m a : ℕ} (D : Data p n N t m a)
include D

/-- The bottom index of a final segment containing b extra sites. -/
theorem Data.start {b : ℕ} (hb : b ≤ t) :
    n < p * (m + 1 - b) := by
  have ht := D.large
  have hp := D.odd
  have hs := D.size
  have hm : t ≤ m := by nlinarith
  have he : p * (m + 1 - b) + p * b = p * (m + 1) := by
    rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
  have hta := Nat.mul_le_mul_left t D.bit
  nlinarith only [he, D.shift, hs, hta, hp, Nat.mul_le_mul_left p hb]

/-- Shift the final segment of the nonzero class to start at zero. -/
theorem Data.segment {b : ℕ} (hb : b ≤ t) :
    ∃ R : Finset ℕ, R ⊆ Finset.Icc 1 N ∧ R.card = (N + n) / p - m + b ∧
      ∀ x ∈ R, p ∣ x + n ∧ p * (m + 1 - b) ≤ x + n := by
  let f (i : ℕ) := p * i - n
  let I := Finset.Icc (m + 1 - b) ((N + n) / p)
  have hp := D.prime.pos
  have ht := D.large
  have he := D.endpoints
  have hs := D.size
  have hm : t ≤ m := by nlinarith
  have hlo (i : ℕ) (hi : i ∈ I) : n < p * i :=
    (D.start hb).trans_le (Nat.mul_le_mul_left p (Finset.mem_Icc.mp hi).1)
  have hinj : Set.InjOn f I := by
    intro i hi j hj h
    have := hlo i hi
    have := hlo j hj
    apply Nat.eq_of_mul_eq_mul_left hp
    unfold f at h
    omega
  refine ⟨I.image f, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    have := hlo i hi
    have hle := (Nat.mul_le_mul_left p (Finset.mem_Icc.mp hi).2).trans (Nat.mul_div_le _ _)
    unfold f
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · rw [Finset.card_image_of_injOn hinj, Nat.card_Icc]
    omega
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    unfold f
    rw [Nat.sub_add_cancel (hlo i hi).le]
    exact ⟨dvd_mul_right _ _, Nat.mul_le_mul_left p (Finset.mem_Icc.mp hi).1⟩

theorem Data.disjoint {R : Finset ℕ} (hR : ∀ x ∈ R, p ∣ x + n) :
    Disjoint (multiplesInInterval N p) R := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
  exact D.nd ((Nat.dvd_add_iff_right (dvd_mul_right p i)).mpr (hR _ hy))

end Erdos361.Reciprocal.OuterPrime
