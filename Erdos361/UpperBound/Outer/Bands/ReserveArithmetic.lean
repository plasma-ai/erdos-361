module

public import Erdos361.UpperBound.Outer.Band
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The reserve arithmetic for small top supports

The hole budget at the join is bounded by a decreasing quadratic in the stabilizer
index. The only exceptional indices in the reserve comparisons divide the target or
can be treated by a direct rational inequality. -/

@[expose] public section

namespace Erdos361

/-- The upper bound on the total holes in a top support of `j` classes modulo `d`. -/
noncomputable def topHoleBudget (k j d : ℕ) : ℝ :=
  ((j : ℝ) * ((k : ℝ) + 3) - d) / (((k : ℝ) + 1) * ((k : ℝ) + 2))

/-- The combined reciprocal arities in the accessible-label reserve. -/
noncomputable def topReserveRate (j d : ℕ) : ℝ :=
  1 / ((d : ℝ) - 1) + ((j : ℝ) - 2) / ((d / 2 : ℕ) : ℝ)

/-- The hole estimate `j*s - d*B` is at most its value at the join. -/
theorem sub_mul_bandBase_le_topHoleBudget {k j d : ℕ} (hjd : j ≤ d) (s : ℝ) :
    (j : ℝ) * s - (d : ℝ) * bandBase k s ≤ topHoleBudget k j d := by
  have hjd' : (j : ℝ) ≤ d := by exact_mod_cast hjd
  have hB : 1 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) ≤ bandBase k s := le_max_left _ _
  have hs : s - 1 / ((k : ℝ) + 1) ≤ bandBase k s := le_max_right _ _
  have hs' : (j : ℝ) * (s - 1 / ((k : ℝ) + 1)) ≤ j * bandBase k s :=
    mul_le_mul_of_nonneg_left hs (by positivity)
  have hBd : ((d : ℝ) - j) * (1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) ≤
      ((d : ℝ) - j) * bandBase k s := mul_le_mul_of_nonneg_left hB (sub_nonneg.mpr hjd')
  have hvalue : topHoleBudget k j d = (j : ℝ) / ((k : ℝ) + 1) -
      ((d : ℝ) - j) * (1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) := by
    unfold topHoleBudget
    field_simp
    ring
  calc (j : ℝ) * s - (d : ℝ) * bandBase k s =
      j * (s - 1 / ((k : ℝ) + 1)) - j * bandBase k s +
        (j / ((k : ℝ) + 1) - ((d : ℝ) - j) * bandBase k s) := by ring
    _ ≤ 0 + (j / ((k : ℝ) + 1) -
        ((d : ℝ) - j) * (1 / (((k : ℝ) + 1) * ((k : ℝ) + 2)))) :=
      add_le_add (sub_nonpos.mpr hs') (sub_le_sub_left hBd _)
    _ = _ := by rw [zero_add, ← hvalue]

/-- A reserve polynomial decreases above an endpoint to the right of its vertex. -/
private theorem reservePolynomial_le {C b D d : ℝ} (hDd : D ≤ d) (hC : C ≤ 2 * D + b) :
    (C - d) * (d + b) ≤ (C - D) * (D + b) := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hDd) (show 0 ≤ d + D + b - C by linarith)]

/-- The exact rate dominates `(2*j - 3) / d`. -/
private theorem le_topReserveRate {j d : ℕ} (hj : 2 ≤ j) (hd : 2 ≤ d) :
    (2 * (j : ℝ) - 3) / d ≤ topReserveRate j d := by
  have hj' : (2 : ℝ) ≤ j := by exact_mod_cast hj
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hhalf : (0 : ℝ) < (d / 2 : ℕ) := by exact_mod_cast (show 0 < d / 2 by omega)
  have h2half : (2 : ℝ) * (d / 2 : ℕ) ≤ d := by exact_mod_cast (show 2 * (d / 2) ≤ d by omega)
  have hfirst : 1 / (d : ℝ) ≤ 1 / ((d : ℝ) - 1) :=
    one_div_le_one_div_of_le (by linarith) (by linarith)
  have hsecond : 2 * ((j : ℝ) - 2) / d ≤ ((j : ℝ) - 2) / (d / 2 : ℕ) := by
    rw [div_le_div_iff₀ (by linarith : (0 : ℝ) < d) hhalf]
    nlinarith [mul_nonneg (show 0 ≤ (j : ℝ) - 2 by linarith) (sub_nonneg.mpr h2half)]
  calc (2 * (j : ℝ) - 3) / d = 1 / (d : ℝ) + 2 * ((j : ℝ) - 2) / d := by ring
    _ ≤ topReserveRate j d := add_le_add hfirst hsecond

/-- A sufficient polynomial inequality for the accessible-label reserve comparison. -/
private theorem topReserve_of_poly {k j d : ℕ} (hj : 2 ≤ j) (hd : 2 ≤ d)
    (hp : ((j : ℝ) * ((k : ℝ) + 3) - d) * ((d : ℝ) + 2 * (2 * (j : ℝ) - 3) / j) ≤
      (2 * (j : ℝ) - 3) * (((k : ℝ) + 1) * ((k : ℝ) + 2))) :
    topHoleBudget k j d * (1 + 2 * topReserveRate j d / j) ≤ topReserveRate j d := by
  have hj' : (2 : ℝ) ≤ j := by exact_mod_cast hj
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  set H := topHoleBudget k j d
  set c := topReserveRate j d
  set C := 2 * (j : ℝ) - 3
  have hC : 0 < C := by dsimp [C]; linarith
  have hd0 : (0 : ℝ) < d := by linarith
  have hj0 : (0 : ℝ) < j := by linarith
  have hc : C ≤ c * d := (div_le_iff₀ hd0).mp (le_topReserveRate hj hd)
  have h₁ : H * ((d : ℝ) + 2 * C / j) ≤ C := by
    dsimp only [H, topHoleBudget]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    exact hp
  have h₂ : H * d ≤ C * (1 - 2 * H / j) := by
    calc H * d = H * ((d : ℝ) + 2 * C / j) - C * (2 * H / j) := by ring
      _ ≤ _ := by linarith
  have h₃ : 0 ≤ 1 - 2 * H / j := by
    by_cases hH : 0 ≤ H
    · exact nonneg_of_mul_nonneg_right ((mul_nonneg hH hd0.le).trans h₂) hC
    · have : 2 * H / (j : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hj0.le
      linarith
  have h₄ : H ≤ c * (1 - 2 * H / j) := by
    refine le_of_mul_le_mul_right (h₂.trans ?_) hd0
    calc C * (1 - 2 * H / j) ≤ c * d * (1 - 2 * H / j) := mul_le_mul_of_nonneg_right hc h₃
      _ = c * (1 - 2 * H / j) * d := by ring
  calc H * (1 + 2 * c / j) = H - c * (1 - 2 * H / j) + c := by ring
    _ ≤ c := by linarith

/-- The accessible-label reserve works for three top classes at every eligible index. -/
theorem topReserve_three {k d : ℕ} (hk : 10 ≤ k) (hd : 2 * k + 2 ≤ d) (hexc : d ≠ 22) :
    topHoleBudget k 3 d * (1 + 2 * topReserveRate 3 d / 3) ≤ topReserveRate 3 d := by
  have hk' : (10 : ℝ) ≤ k := by exact_mod_cast hk
  have hd' : 2 * (k : ℝ) + 2 ≤ d := by exact_mod_cast hd
  by_cases h11 : 11 ≤ k
  · have hk11 : (11 : ℝ) ≤ k := by exact_mod_cast h11
    apply topReserve_of_poly (by decide) (by omega)
    norm_num
    calc (3 * ((k : ℝ) + 3) - d) * ((d : ℝ) + 2)
        ≤ (3 * ((k : ℝ) + 3) - (2 * k + 2)) * ((2 * k + 2) + 2) :=
          reservePolynomial_le hd' (by linarith)
      _ ≤ _ := by
        have h₀ : 0 ≤ (k : ℝ) - 11 := by linarith
        have h₁ : 0 ≤ (k : ℝ) + 2 := by positivity
        nlinarith [mul_nonneg h₀ h₁]
  · obtain rfl : k = 10 := by omega
    by_cases h23 : d = 23
    · subst d
      norm_num [topHoleBudget, topReserveRate]
    · have hd24 : (24 : ℝ) ≤ d := by exact_mod_cast (show 24 ≤ d by omega)
      apply topReserve_of_poly (by decide) (by omega)
      norm_num
      calc (39 - (d : ℝ)) * ((d : ℝ) + 2) ≤ (39 - 24) * (24 + 2) :=
            reservePolynomial_le hd24 (by norm_num)
        _ ≤ _ := by norm_num

/-- The accessible-label reserve works for four top classes on bands of index at least `12`. -/
theorem topReserve_four {k d : ℕ} (hk : 12 ≤ k) (hd : 3 * k + 2 ≤ d) :
    topHoleBudget k 4 d * (1 + 2 * topReserveRate 4 d / 4) ≤ topReserveRate 4 d := by
  have hk' : (12 : ℝ) ≤ k := by exact_mod_cast hk
  have hd' : 3 * (k : ℝ) + 2 ≤ d := by exact_mod_cast hd
  apply topReserve_of_poly (by decide) (by omega)
  norm_num
  calc (4 * ((k : ℝ) + 3) - d) * ((d : ℝ) + 5 / 2)
      ≤ (4 * ((k : ℝ) + 3) - (3 * k + 2)) * ((3 * k + 2) + 5 / 2) :=
        reservePolynomial_le hd' (by linarith)
    _ ≤ _ := by
      have h₀ : 0 ≤ (k : ℝ) - 12 := by linarith
      have h₁ : 0 ≤ 4 * (k : ℝ) + 9 := by positivity
      nlinarith [mul_nonneg h₀ h₁]

/-- The exceptional orders in the small-top comparisons divide every target divisible by all
integers through `11`. -/
theorem topReserve_exception_dvd {n d : ℕ} (hdiv : ∀ i, 0 < i → i ≤ 11 → i ∣ n)
    (hd : d = 22 ∨ d = 35 ∨ d = 36 ∨ d = 40 ∨ d = 44) : d ∣ n := by
  rcases hd with rfl | rfl | rfl | rfl | rfl
  · exact (show Nat.Coprime 2 11 by decide).mul_dvd_of_dvd_of_dvd
      (hdiv 2 (by decide) (by decide)) (hdiv 11 (by decide) (by decide))
  · exact (show Nat.Coprime 5 7 by decide).mul_dvd_of_dvd_of_dvd
      (hdiv 5 (by decide) (by decide)) (hdiv 7 (by decide) (by decide))
  · exact (show Nat.Coprime 4 9 by decide).mul_dvd_of_dvd_of_dvd
      (hdiv 4 (by decide) (by decide)) (hdiv 9 (by decide) (by decide))
  · exact (show Nat.Coprime 5 8 by decide).mul_dvd_of_dvd_of_dvd
      (hdiv 5 (by decide) (by decide)) (hdiv 8 (by decide) (by decide))
  · exact (show Nat.Coprime 4 11 by decide).mul_dvd_of_dvd_of_dvd
      (hdiv 4 (by decide) (by decide)) (hdiv 11 (by decide) (by decide))

/-- For a missing index, the accessible-label reserve comparison holds in the three- and tested
four-class cases. -/
theorem topReserve_le {k j d n : ℕ} (hk : 10 ≤ k) (hdiv : ∀ i, 0 < i → i ≤ k + 1 → i ∣ n)
    (hdn : ¬ d ∣ n) (hrank : k * (j - 1) + 2 ≤ d)
    (hj : j = 3 ∨ (j = 4 ∧ 11 ≤ k ∧ 3 * d ≤ 10 * k)) :
    topHoleBudget k j d * (1 + 2 * topReserveRate j d / j) ≤ topReserveRate j d := by
  have hexc (h : d = 22 ∨ d = 35 ∨ d = 36 ∨ d = 40 ∨ d = 44) : False :=
    hdn (topReserve_exception_dvd (fun i hi hsmall => hdiv i hi (by omega)) h)
  rcases hj with rfl | ⟨rfl, hk11, hd⟩
  · exact topReserve_three hk (by simpa only [Nat.reduceSub, Nat.mul_comm] using hrank)
      (fun h => hexc (Or.inl h))
  · have hk12 : 12 ≤ k := by
      by_contra h
      obtain rfl : k = 11 := by omega
      exact hexc (by omega)
    exact topReserve_four hk12 (by simpa only [Nat.reduceSub, Nat.mul_comm] using hrank)

/-- The large inaccessible order-two case for three top classes occurs only at index `38`
of band ten. Its reserve fits below the target. -/
theorem topReserve_three_large {k d n : ℕ} (hk : 10 ≤ k)
    (hdiv : ∀ i, 0 < i → i ≤ k + 1 → i ∣ n) (hdn : ¬ d ∣ n)
    (hlo : 4 * k - 4 ≤ d) (hhi : d < 3 * (k + 3)) (heven : d % 2 = 0) :
    ((d : ℝ) + 1) * topHoleBudget k 3 d < 1 ∧ 3 - (d : ℝ) / ((k : ℝ) + 3) < 1 / 2 := by
  have hexc (h : d = 22 ∨ d = 35 ∨ d = 36 ∨ d = 40 ∨ d = 44) : False :=
    hdn (topReserve_exception_dvd (fun i hi hsmall => hdiv i hi (by omega)) h)
  have hd : d = 38 := by by_contra h; exact hexc (by omega)
  subst d
  obtain rfl : k = 10 := by omega
  norm_num [topHoleBudget]

/-- The inaccessible order-two reserve for four top classes fits whenever its hole budget
is positive. -/
theorem topReserve_four_orderTwo {k d : ℕ} (hk : 11 ≤ k) (hlo : 3 * k + 2 ≤ d)
    (hhi : d < 3 * (k + 3)) :
    ((d : ℝ) + 1) * topHoleBudget k 3 d / 2 < 1 := by
  have hk' : (11 : ℝ) ≤ k := by exact_mod_cast hk
  have hlo' : 3 * (k : ℝ) + 2 ≤ d := by exact_mod_cast hlo
  have hhi' : (d : ℝ) + 1 ≤ 3 * ((k : ℝ) + 3) := by exact_mod_cast (by omega : d + 1 ≤ 3 * (k + 3))
  have hn : (0 : ℝ) ≤ 3 * ((k : ℝ) + 3) - d := by linarith
  unfold topHoleBudget
  rw [div_lt_iff₀ (by norm_num), ← mul_div_assoc, div_lt_iff₀ (by positivity)]
  calc ((d : ℝ) + 1) * (3 * ((k : ℝ) + 3) - d) ≤ (3 * ((k : ℝ) + 3)) * 7 :=
        mul_le_mul hhi' (by linarith) hn (by positivity)
    _ < _ := by
      have h₀ : 0 ≤ (k : ℝ) - 11 := by linarith
      have h₁ : 0 ≤ 2 * (k : ℝ) + 7 := by positivity
      nlinarith [mul_nonneg h₀ h₁]

/-- The inexpensive order-three reserve fits in the tested four-class range, where the
order-two inaccessible divisor is also smaller than `2*k - 2`. -/
theorem topReserve_four_orderThree {k d : ℕ} (hk : 11 ≤ k) (hd : 3 * d ≤ 10 * k) :
    ((d : ℝ) + 1) / (4 * k) < 1 ∧ d / 2 < 2 * k - 2 := by
  have hk' : (11 : ℝ) ≤ k := by exact_mod_cast hk
  have hd' : 3 * (d : ℝ) ≤ 10 * (k : ℝ) := by exact_mod_cast hd
  exact ⟨(div_lt_iff₀ (by positivity)).mpr (by linarith), by omega⟩

end Erdos361
