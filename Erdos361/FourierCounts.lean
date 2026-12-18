module

public import Erdos361.FourierIdentity

/-!
# Fourier uniformity bounds the zero-sum statistic

After one factor is replaced, two unchanged factors absorb the sum over
frequencies by Parseval and Cauchy-Schwarz. Every other factor is bounded
pointwise in frequency. Telescoping gives the estimate for a whole family.
-/

public section

open Finset
namespace Erdos361

variable {ι ρ A : Type*} [Fintype ι] [Fintype ρ]

/-- A bound for a one-coordinate replacement adds over a finite family. -/
theorem norm_sub_le_sum_of_piecewise [DecidableEq ι]
    (T : (ι → A) → ℂ) (f g : ι → A) (ε : ι → ℝ)
    (hstep : ∀ (s : Finset ι) (i : ι), i ∉ s →
      ‖T ((insert i s).piecewise f g) - T (s.piecewise f g)‖ ≤ ε i) :
    ‖T f - T g‖ ≤ ∑ i, ε i := by
  have aux (s : Finset ι) : ‖T (s.piecewise f g) - T g‖ ≤ ∑ i ∈ s, ε i := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact (norm_sub_le_norm_sub_add_norm_sub _ (T (s.piecewise f g)) _).trans
        (add_le_add (hstep s i hi) ih)
  simpa using aux Finset.univ

private theorem norm_sum_prod_sub_le (f g : ι → ρ → ℂ) (i : ι) (η : ℝ)
    (hcard : 3 ≤ Fintype.card ι) (hsame : ∀ j, j ≠ i → f j = g j)
    (herr : ∀ r, ‖f i r - g i r‖ ≤ η) (hnonneg : 0 ≤ η)
    (hunit : ∀ j r, ‖f j r‖ ≤ 1)
    (henergy : ∀ j k : ι, ∑ r, ‖f j r‖ * ‖f k r‖ ≤ 1) :
    ‖(∑ r, ∏ j, f j r) - ∑ r, ∏ j, g j r‖ ≤ η := by
  classical
  let other := (univ : Finset ι).erase i
  have hother : 1 < other.card := by
    simp only [other, Finset.card_erase_of_mem (mem_univ i), card_univ]
    omega
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp hother
  have hb' : b ∈ other.erase a := mem_erase.mpr ⟨hab.symm, hb⟩
  have hbound (r : ρ) : (∏ j ∈ other, ‖f j r‖) ≤ ‖f a r‖ * ‖f b r‖ := by
    rw [← mul_prod_erase other _ ha, ← mul_prod_erase (other.erase a) _ hb']
    have tailBound : (∏ j ∈ (other.erase a).erase b, ‖f j r‖) ≤ 1 :=
      Finset.prod_le_one₀ (fun j _ => norm_nonneg _) (fun j _ => hunit j r)
    simpa using mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left tailBound (norm_nonneg _)) (norm_nonneg _)
  have hterm (r : ρ) : ‖(∏ j, f j r) - ∏ j, g j r‖ ≤ η * (‖f a r‖ * ‖f b r‖) := by
    have hprod : (∏ j ∈ other, g j r) = ∏ j ∈ other, f j r := by
      apply Finset.prod_congr rfl
      intro j hj
      rw [hsame j (Finset.mem_erase.mp hj).1]
    rw [← mul_prod_erase (univ : Finset ι) (fun j => f j r) (mem_univ i),
      ← mul_prod_erase (univ : Finset ι) (fun j => g j r) (mem_univ i)]
    change ‖f i r * (∏ j ∈ other, f j r) - g i r * (∏ j ∈ other, g j r)‖ ≤ _
    rw [hprod, ← sub_mul, norm_mul]
    exact mul_le_mul (herr r) ((other.norm_prod_le _).trans (hbound r)) (norm_nonneg _) hnonneg
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ r, ‖(∏ j, f j r) - ∏ j, g j r‖ := norm_sum_le _ _
    _ ≤ ∑ r, η * (‖f a r‖ * ‖f b r‖) := Finset.sum_le_sum fun r _ => hterm r
    _ ≤ η := by
      rw [← Finset.mul_sum]
      simpa using mul_le_mul_of_nonneg_left (henergy a b) hnonneg

variable {n : ℕ} [NeZero n]

/-- When two families differ only in one coordinate, their zero-sum statistics
differ by at most the largest Fourier-coefficient change in that coordinate. -/
theorem norm_zeroSumCount_sub_le_of_one_factor (hcard : 3 ≤ Fintype.card ι)
    (f g : ι → ZMod n → ℂ) (i : ι)
    (hsame : ∀ j, j ≠ i → f j = g j)
    (hf : ∀ j x, ‖f j x‖ ≤ 1) (η : ℝ)
    (herr : ∀ r, ‖fourierCoeff (f i) r - fourierCoeff (g i) r‖ ≤ η) :
    ‖zeroSumCount f - zeroSumCount g‖ ≤ η := by
  rw [zeroSumCount_eq_sum_fourier, zeroSumCount_eq_sum_fourier]
  apply norm_sum_prod_sub_le (fun j => fourierCoeff (f j)) (fun j => fourierCoeff (g j)) i η hcard
  · exact fun j hj => congrArg fourierCoeff (hsame j hj)
  · exact herr
  · exact (norm_nonneg _).trans (herr 0)
  · exact fun j => norm_fourierCoeff_le_one _ (hf j)
  · exact fun j k => sum_norm_fourierCoeff_mul_le_one _ _ (hf j) (hf k)

/-- For at least three factors, uniform Fourier errors add under replacement in
the normalized zero-sum count. Each factor may have its own error bound. -/
theorem norm_zeroSumCount_sub_le_sum_fourier_errors (hcard : 3 ≤ Fintype.card ι)
    (f g : ι → ZMod n → ℂ) (hf : ∀ j x, ‖f j x‖ ≤ 1) (hg : ∀ j x, ‖g j x‖ ≤ 1)
    (η : ι → ℝ) (herr : ∀ j r, ‖fourierCoeff (f j - g j) r‖ ≤ η j) :
    ‖zeroSumCount f - zeroSumCount g‖ ≤ ∑ j, η j := by
  classical
  apply norm_sub_le_sum_of_piecewise
  intro s i hi
  apply norm_zeroSumCount_sub_le_of_one_factor hcard _ _ i
  · intro j hji
    simp [Finset.piecewise, hji]
  · intro j x
    by_cases hj : j ∈ insert i s
    · simpa [Finset.piecewise, hj] using hf j x
    · simpa [Finset.piecewise, hj] using hg j x
  · intro r
    simpa [Finset.piecewise, hi, fourierCoeff, mul_sub] using herr i r

end Erdos361
