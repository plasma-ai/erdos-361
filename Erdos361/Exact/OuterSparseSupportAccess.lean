module

public import Erdos361.Exact.OuterSparseSupportData
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Strict deficit comparisons for accessible outer supports -/

@[expose] public section

namespace Erdos361.Reciprocal

/-- The single-label word saves at least one step, so the reciprocal
rate strictly improves the bound obtained by replacing its length by d. -/
private theorem outer_sparse_rate_lower {j d : ℕ} (hj : 2 ≤ j) (hd : 2 ≤ d) :
    (2 * (j : ℝ) - 3) / d < outerSparseRate j d := by
  have hj' : (2 : ℝ) ≤ j := by exact_mod_cast hj
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hsteps : 0 < outerSparseSteps d ∧ outerSparseSteps d < d := by
    unfold outerSparseSteps
    split_ifs <;> omega
  have hfirst : 1 / (d : ℝ) < 1 / (outerSparseSteps d : ℝ) :=
    one_div_lt_one_div_of_lt (Nat.cast_pos.mpr hsteps.1) (Nat.cast_lt.mpr hsteps.2)
  have hhalf : (0 : ℝ) < (d / 2 : ℕ) := by exact_mod_cast (show 0 < d / 2 by omega)
  have h2half : (2 : ℝ) * (d / 2 : ℕ) ≤ d := by exact_mod_cast (show 2 * (d / 2) ≤ d by omega)
  have hsecond : 2 * ((j : ℝ) - 2) / d ≤ ((j : ℝ) - 2) / (d / 2 : ℕ) := by
    rw [div_le_div_iff₀ (by linarith : (0 : ℝ) < d) hhalf]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hj') (sub_nonneg.mpr h2half)]
  calc
    (2 * (j : ℝ) - 3) / d = 1 / (d : ℝ) + 2 * ((j : ℝ) - 2) / d := by ring
    _ < outerSparseRate j d := add_lt_add_of_lt_of_le hfirst hsecond

private theorem outer_sparse_rate_of_poly {k j d : ℕ} (hj : 2 ≤ j) (hd : 2 ≤ d)
    (hp : ((j : ℝ) * ((k : ℝ) + 3) - d) * ((d : ℝ) + 2 * (2 * (j : ℝ) - 3) / j) ≤
      (2 * (j : ℝ) - 3) * (((k : ℝ) + 1) * ((k : ℝ) + 2))) :
    topHoleBudget k j d < outerSparseRate j d / (1 + 2 * outerSparseRate j d / j) := by
  let c := outerSparseRate j d
  let C := 2 * (j : ℝ) - 3
  have hj' : (2 : ℝ) ≤ j := by exact_mod_cast hj
  have hj₀ : (0 : ℝ) < j := by linarith
  have hd₀ : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hC : 0 < C := by unfold C; linarith
  have hrate : C / d < c := outer_sparse_rate_lower hj hd
  have hc : 0 < c := (div_pos hC hd₀).trans hrate
  have hcd := (div_lt_iff₀ hd₀).mp hrate
  calc
    topHoleBudget k j d ≤ C / ((d : ℝ) + 2 * C / j) := by
      unfold topHoleBudget
      exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr hp
    _ < c / (1 + 2 * c / j) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      rw [show C * (1 + 2 * c / j) = C + c * (2 * C / j) by ring, mul_add]
      linarith only [hcd]

private theorem outer_sparse_poly {C b D d : ℝ} (hDd : D ≤ d) (hC : C ≤ 2 * D + b) :
    (C - d) * (d + b) ≤ (C - D) * (D + b) := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr hDd) (show 0 ≤ d + D + b - C by linarith)]

/-- The strict rate comparison holds for every eligible missing order.
For four labels on band ten the order is 32, with a 24-step word. -/
theorem outer_sparse_rate {k j d n : ℕ} (hk : 10 ≤ k)
    (hdiv : ∀ i, 0 < i → i ≤ k + 1 → i ∣ n)
    (hdn : ¬ d ∣ n) (hrank : k * (j - 1) + 2 ≤ d)
    (hj : j = 3 ∨ j = 4 ∧ 3 * d ≤ 10 * k) :
    topHoleBudget k j d < outerSparseRate j d / (1 + 2 * outerSparseRate j d / j) := by
  have hexc (h : d = 22 ∨ d = 35 ∨ d = 36 ∨ d = 40 ∨ d = 44) : False :=
    hdn (topReserve_exception_dvd (fun i hi hsmall => hdiv i hi (by omega)) h)
  rcases hj with rfl | ⟨rfl, hupper⟩
  · have hd : 2 * k + 2 ≤ d := by omega
    by_cases h11 : 11 ≤ k
    · have hk' : (11 : ℝ) ≤ k := by exact_mod_cast h11
      have hd' : 2 * (k : ℝ) + 2 ≤ d := by exact_mod_cast hd
      apply outer_sparse_rate_of_poly (by decide) (by omega)
      norm_num
      calc
        (3 * ((k : ℝ) + 3) - d) * ((d : ℝ) + 2)
            ≤ (3 * ((k : ℝ) + 3) - (2 * k + 2)) * ((2 * k + 2) + 2) :=
          outer_sparse_poly hd' (by linarith)
        _ ≤ _ := by
          nlinarith only [mul_nonneg (sub_nonneg.mpr hk') (show 0 ≤ (k : ℝ) + 2 by positivity)]
    obtain rfl : k = 10 := by omega
    by_cases h23 : d = 23
    · subst d
      norm_num [topHoleBudget, outerSparseRate, outerSparseSteps]
    have hd24 : 24 ≤ d := by by_contra h; exact hexc (by omega)
    have hd24' : (24 : ℝ) ≤ d := by exact_mod_cast hd24
    apply outer_sparse_rate_of_poly (by decide) (by omega)
    norm_num
    calc
      (39 - (d : ℝ)) * ((d : ℝ) + 2) ≤ (39 - 24) * (24 + 2) :=
        outer_sparse_poly hd24' (by norm_num)
      _ ≤ _ := by norm_num
  · have hd : 3 * k + 2 ≤ d := by omega
    by_cases h10 : k = 10
    · subst k
      have h33 : d ≠ 33 := by
        rintro rfl
        exact hdn ((show Nat.Coprime 3 11 by decide).mul_dvd_of_dvd_of_dvd
          (hdiv 3 (by decide) (by decide)) (hdiv 11 (by decide) (by decide)))
      obtain rfl : d = 32 := by omega
      norm_num [topHoleBudget, outerSparseRate, outerSparseSteps]
    have hk12 : 12 ≤ k := by by_contra h; exact hexc (by omega)
    have hk' : (12 : ℝ) ≤ k := by exact_mod_cast hk12
    have hd' : 3 * (k : ℝ) + 2 ≤ d := by exact_mod_cast hd
    apply outer_sparse_rate_of_poly (by decide) (by omega)
    norm_num
    calc
      (4 * ((k : ℝ) + 3) - d) * ((d : ℝ) + 5 / 2)
          ≤ (4 * ((k : ℝ) + 3) - (3 * k + 2)) * ((3 * k + 2) + 5 / 2) :=
        outer_sparse_poly hd' (by linarith)
      _ ≤ _ := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hk') (show 0 ≤ 4 * (k : ℝ) + 9 by positivity)]

end Erdos361.Reciprocal
