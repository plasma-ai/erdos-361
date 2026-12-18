module

public import Erdos361.UpperBound.Rows.Row16.R40Prefix
import Erdos361.Exact.SevenProfileRetainedLabels
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The retained prefix in the order-seven bound at 3/10 -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- Excess at the retained endpoint forces all large multiples of seven or
eight into the monoid. The affine lower bound leaves room to apply the
strict Lev conductor estimate at a slightly smaller mass. -/
private theorem seven_retained_tail {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a A : ℝ} (hP : StandingProfile U S P a) (hd : ∀ᶠ n in U, 60 ∣ n)
    (hA₁ : 1 / 10 ≤ A) (hA₂ : A ≤ 37 / 200) (h : 13 / 210 ≤ P A + (3 / 10 - A) / 4) :
    ∃ d : ℕ, (d = 7 ∨ d = 8) ∧ LabelTail U S d 0 (1 / 25) := by
  let z := A / 4 - 1 / 75
  have hz : 0 < z := by dsimp [z]; linarith
  have hgate : Row16.prefixConductorEnvelope A z < 1 := by
    have hsq : A ^ 2 / z < 21 / 20 := by
      apply (div_lt_iff₀ hz).mpr
      dsimp [z]
      nlinarith only [hA₁, hA₂, mul_nonneg (sub_nonneg.mpr hA₁) (sub_nonneg.mpr hA₂)]
    unfold Row16.prefixConductorEnvelope
    dsimp [z] at hsq ⊢
    linarith only [hsq, hA₁]
  have hex : z < P A := by dsimp [z]; linarith
  obtain ⟨d, k, hd₇, hk, _, hpack, htail⟩ :=
    Row16.r40_densePrefix_tail hP hd (by linarith : 0 ≤ A) hz hgate hex
  have hdk : d * k < 9 := by
    have h9 : A < 9 * z := by dsimp [z]; linarith
    exact_mod_cast lt_of_mul_lt_mul_right (hpack.trans h9) hz.le
  have hk₁ : k = 1 := by
    have := Nat.mul_le_mul hd₇ (le_refl k)
    omega
  subst k
  have he : d = 7 ∨ d = 8 := by omega
  have hc : (1 : ℝ) * (2 * A - 2 * d * z) ≤ 1 / 25 := by
    dsimp [z]
    rcases he with rfl | rfl <;> norm_num <;> linarith
  refine ⟨d, he, ?_⟩
  norm_num only [Nat.cast_one] at htail
  intro ε hε
  filter_upwards [htail ε hε] with n hn
  intro w hw hbound
  exact hn w hw ((mul_le_mul_of_nonneg_right (add_le_add_left hc ε)
    (Nat.cast_nonneg n)).trans hbound)

/-- Unless the prefix contains almost every multiple of seven, its retained
part and the quarter charge together fall strictly short of the target. -/
theorem seven_retained {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a A : ℝ} (hP : StandingProfile U S P a) (ha : 0 ≤ a)
    (_hx : ∀ᶠ n in U, 0 < leastPositive (S n)) (hd : ∀ᶠ n in U, 60 ∣ n)
    (hm : 13 / 210 ≤ P (3 / 10))
    (h7 : ∀ μ lam : ZMod 7 → ℝ, LabelProfile U S (3 / 10) 7 μ lam → μ 0 < 3 / 10)
    (hA₁ : 1 / 10 ≤ A) (hA₂ : A ≤ 37 / 200) :
    P A + (3 / 10 - A) / 4 < 13 / 210 := by
  by_contra! h
  obtain ⟨d, he, ht⟩ := seven_retained_tail hP hd hA₁ hA₂ h
  exact seven_retained_labels hP ha hd hm h7 he ht

end Erdos361.Reciprocal
