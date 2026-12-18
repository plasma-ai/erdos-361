module

public import Erdos361.UpperBound.Outer.Rows
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A uniform deficit for complementary rows outside the equality case -/

@[expose] public section

namespace Erdos361.Reciprocal

/-- Suppose that the top row meets at least three classes in a quotient
of order d. The projected sizes j of the top row and s of the two input
rows together satisfy two Kneser inequalities. They force a strict
saving unless the quotient has order 2(k+1) and the rows meet 3 and
4 classes, respectively. -/
private theorem projected_gap {k j s d : ℕ} (hk : 2 ≤ k) (hj : 3 ≤ j)
    (hindex : (k-1)*(j-1)+s ≤ d) (hsub : s ≤ j+1) :
    (d = 2*k+2 ∧ j = 3 ∧ s = 4) ∨ 4*(k+1)*((k+1)*s) + d ≤ 8*(k+1)*d := by
  obtain ⟨K, rfl⟩ := Nat.exists_eq_add_of_le hk
  obtain ⟨J, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [show 2+K-1=1+K by omega, show 3+J-1=2+J by omega] at hindex
  have hsmall : K*s ≤ K*(J+4) := Nat.mul_le_mul_left _ (by omega)
  have hbig : (2+K+1)*s + J ≤ 2*d := by nlinarith
  by_cases heq : (2+K+1)*s = 2*d
  · left
    have hj0 : J = 0 := by omega
    subst J
    have hs : s = 4 := by nlinarith
    subst s
    exact ⟨by nlinarith, rfl, rfl⟩
  · right
    let g := 2*d-(2+K+1)*s
    have hpos : 1 ≤ g := by unfold g; omega
    have hd : 2*d = (2+K+1)*s + g := by unfold g; omega
    have hs : s ≤ 5*g := by unfold g at *; omega
    have hbound := Nat.mul_le_mul_left (2+K+1) hs
    nlinarith [congrArg (fun i => (2+K+1)*i) hd]

/-- A pair of rows has density at most 2/(k+1). To miss this bound
by less than 1/(4(k+1)²), the projected sizes must take the exceptional
values and the two rows together must miss less than half a coset. -/
theorem zero_gap {k j s d x h y : ℕ} (hk : 2 ≤ k) (hj : 3 ≤ j)
    (hindex : (k-1)*(j-1)+s ≤ d) (hsub : s ≤ j+1)
    (hx : h*d = x) (hy : y ≤ s*h) :
    (y : ℝ) ≤ 2 * (1 / ((k:ℝ)+1)) * x ∧
    ((y : ℝ) ≤ (2 * (1 / ((k:ℝ)+1)) - 1/(4*((k:ℝ)+1)*((k:ℝ)+1))) * x ∨
      (d = 2*k+2 ∧ j = 3 ∧ s = 4 ∧ 2*(s*h) < 2*y+h)) := by
  have hstrong (hbound : 4*(k+1)*(k+1)*y + x ≤ 8*(k+1)*x) :
      (y : ℝ) ≤ (2 * (1 / ((k:ℝ)+1)) - 1/(4*((k:ℝ)+1)*((k:ℝ)+1))) * x := by
    have hR : 4*((k:ℝ)+1)*(k+1)*y + x ≤ 8*(k+1)*x := by exact_mod_cast hbound
    field_simp
    linarith
  by_cases hle : (y : ℝ) ≤ (2 * (1 / ((k:ℝ)+1)) - 1/(4*((k:ℝ)+1)*((k:ℝ)+1))) * x
  · exact ⟨hle.trans (mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity))
      (by positivity)), Or.inl hle⟩
  rcases projected_gap hk hj hindex hsub with ⟨hd,hj3,hs⟩ | hgap
  · refine ⟨?_, Or.inr ⟨hd,hj3,hs,?_⟩⟩
    · have hnat : (k+1)*y ≤ 2*x := by
        rw [← hx, hd]
        rw [hs] at hy
        nlinarith [Nat.mul_le_mul_left (k+1) hy]
      have hR : ((k:ℝ)+1)*y ≤ 2*x := by exact_mod_cast hnat
      field_simp
      linarith
    · by_contra! hcount
      apply hle
      apply hstrong
      rw [← hx, hd]
      rw [hs] at hcount
      nlinarith only [Nat.mul_le_mul_left ((k+1)*(k+1)) hcount, Nat.zero_le (k*(k+1)*h)]
  · apply False.elim
    apply hle
    apply hstrong
    rw [← hx]
    nlinarith only [Nat.mul_le_mul_right h hgap, Nat.mul_le_mul_left (4*(k+1)*(k+1)) hy]

end Erdos361.Reciprocal
