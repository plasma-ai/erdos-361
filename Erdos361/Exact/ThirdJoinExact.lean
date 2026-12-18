module

public import Erdos361.Exact.ThirdJoinFinite
public import Erdos361.Exact.SquareRootBound
public import Erdos361.Exact.TriangularEstimate
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The two columns at nineteen sixtieths -/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

/-- For moving endpoints choose the larger count separately in
each column, omitting order seven when it divides the target. -/
theorem third_join_exact (hc : ThirdJoinProfile) {M : ℕ → ℕ}
    (hM : Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 (19 / 60))) :
    ∀ᶠ n in atTop, 60 ∣ n →
      let N := M n
      let low := N - n / 4 + 2 + triangularInverse (n - 3 * N + 2)
      let high := n / 4 + 1
      intervalMaximumSize N n = (if 7 ∣ n then low else max (sevenCount N n + 3) low) ∧
      intervalMaximumSize (n - N - 1) n =
        (if 7 ∣ n then high else max (n / 2 - N + sevenCount N n + 1) high) := by
  filter_upwards [third_join_stable hc hM, eventually_ge_atTop 100000000,
    hM.eventually (lt_mem_nhds (by norm_num : (3165 : ℝ) / 10000 < 19 / 60)),
    hM.eventually (gt_mem_nhds (by norm_num : (19 : ℝ) / 60 < 32 / 100))] with n h hn hl hu
  intro hd
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [lt_div_iff₀ hn'] at hl
  rw [div_lt_iff₀ hn'] at hu
  apply third_join_finite hd hn _ _ (h hd)
  · exact_mod_cast (show 3165 * (n : ℝ) ≤ 10000 * M n by linarith)
  · exact_mod_cast (show 100 * (M n : ℝ) ≤ 32 * n by linarith)

/-- The two floor numerators add to a multiple of seven, and
neither floor changes when the endpoint decreases by one. -/
private theorem third_join_round {n : ℕ} (hd : 60 ∣ n) (h7 : ¬ 7 ∣ n) :
    sevenCount (19 * n / 60) n + 1 = n / 15 ∧
      sevenCount (19 * n / 60 - 1) n + 1 = n / 15 := by
  obtain ⟨u, rfl⟩ := hd
  have hm : ¬ 7 ∣ 19 * u := fun h => h7 (dvd_mul_of_dvd_right
    ((by decide : Nat.Coprime 7 19).dvd_of_dvd_mul_left h) 60)
  have hn : ¬ 7 ∣ 79 * u := fun h => h7 (dvd_mul_of_dvd_right
    ((by decide : Nat.Coprime 7 79).dvd_of_dvd_mul_left h) 60)
  have hfloor (x : ℕ) (hx : ¬ 7 ∣ x) : (x - 1) / 7 = x / 7 := by omega
  unfold sevenCount
  rw [show 19 * (60 * u) / 60 = 19 * u by omega, show 19 * u + 60 * u = 79 * u by omega,
    show 19 * u - 1 + 60 * u = 79 * u - 1 by omega, hfloor _ hm, hfloor _ hn]
  omega

/-- The interval wins at the lower cutoff and ties the order-seven
count at the reflected cutoff whenever that row applies. -/
theorem third_join_real (hc : ThirdJoinProfile) :
    ∀ᶠ n : ℕ in atTop, 60 ∣ n →
      maximumSizeReal (19 / 60) n = n / 15 + 2 + triangularInverse (n - 3 * (19 * n / 60) + 2) ∧
      maximumSizeReal (41 / 60) n = n / 4 + 1 := by
  have hfloor (i n : ℕ) : ⌊(i : ℝ) / 60 * n⌋₊ = i * n / 60 := by
    rw [div_mul_eq_mul_div, ← Nat.cast_mul]
    simpa using Nat.floor_div_eq_div (K := ℝ) (i * n) 60
  have hM : Tendsto (fun n : ℕ => ((19 * n / 60 : ℕ) : ℝ) / n) atTop (𝓝 (19 / 60)) := by
    simpa using final_ratio_limit (i := 19) (j := 60) (by decide)
  have hN : Tendsto (fun n : ℕ => ((n - 41 * n / 60 - 1 : ℕ) : ℝ) / n) atTop (𝓝 (19 / 60)) := by
    apply Shared.tendsto_div_of_abs_sub_le (K := 2) le_rfl
    refine Eventually.of_forall fun n => ?_
    have h := Shared.abs_reflectedCutoff_sub_le (by norm_num : (0 : ℝ) ≤ 41 / 60) (by norm_num) n
    rw [show ⌊(41 : ℝ) / 60 * n⌋₊ = 41 * n / 60 by simpa using hfloor 41 n,
      show (1 : ℝ) - 41 / 60 = 19 / 60 by norm_num] at h
    exact h
  filter_upwards [third_join_exact hc hM, third_join_exact hc hN, eventually_ge_atTop 60]
    with n h₁ h₂ hn
  intro hd
  have hlow := (h₁ hd).1
  have hhigh := (h₂ hd).2
  rw [show n - 41 * n / 60 - 1 = 19 * n / 60 - 1 by omega,
    show n - (19 * n / 60 - 1) - 1 = 41 * n / 60 by omega] at hhigh
  change intervalMaximumSize ⌊(19 : ℝ) / 60 * n⌋₊ n = _ ∧
    intervalMaximumSize ⌊(41 : ℝ) / 60 * n⌋₊ n = _
  rw [show ⌊(19 : ℝ) / 60 * n⌋₊ = 19 * n / 60 by simpa using hfloor 19 n,
    show ⌊(41 : ℝ) / 60 * n⌋₊ = 41 * n / 60 by simpa using hfloor 41 n, hlow, hhigh]
  rw [show 19 * n / 60 - n / 4 = n / 15 by omega]
  by_cases h7 : 7 ∣ n
  · simp only [h7, ite_true, and_self]
  · obtain ⟨hl, hh⟩ := third_join_round hd h7
    simp only [ite_eq_right h7]
    omega

theorem square_root_third_join (hc : ThirdJoinProfile) :
    SquareRootBound (19 / 60) (fun n => 60 ∣ n) ∧ SquareRootBound (41 / 60) (fun n => 60 ∣ n) := by
  constructor
  · apply square_root_of_rows (by norm_num) ∅ 6
    filter_upwards [third_join_real hc] with n h
    intro hd
    refine Or.inr ⟨by norm_num, ?_⟩
    have hk : ⌊1 / ((19 : ℝ) / 60)⌋₊ = 3 := by
      rw [Nat.floor_eq_iff (by norm_num)]
      norm_num
    have h₁ : 15 * ((n / 15 : ℕ) : ℝ) = n := by
      exact_mod_cast (show 15 * (n / 15) = n by omega)
    have h₂ : 20 * ((n - 3 * (19 * n / 60) + 2 : ℕ) : ℝ) = n + 40 := by
      exact_mod_cast (show 20 * (n - 3 * (19 * n / 60) + 2) = n + 40 by omega)
    have hx : 0 ≤ (1 - 3 * (19 / 60)) * (n : ℝ) :=
      mul_nonneg (by norm_num) (Nat.cast_nonneg _)
    have hgap : |((n - 3 * (19 * n / 60) + 2 : ℕ) : ℝ) - (1 - 3 * (19 / 60)) * n| ≤ 2 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    have ht := triangularInverse_approx hx hgap
    rw [Real.sqrt_mul_self (by norm_num : (0 : ℝ) ≤ 2)] at ht
    rw [(h hd).1, Nat.cast_add, Nat.cast_add, Nat.cast_ofNat, intervalSlope, intervalRoot, hk,
      Nat.cast_ofNat, show (3 : ℝ) + 1 = 4 by norm_num]
    exact abs_le.mpr ⟨by linarith only [h₁, (abs_le.mp ht).1],
      by linarith only [h₁, (abs_le.mp ht).2]⟩
  · apply square_root_of_linear (by norm_num)
    refine ⟨{1 / 4}, 1, ?_⟩
    filter_upwards [third_join_real hc] with n h
    intro hd
    refine ⟨1 / 4, by simp, ?_⟩
    have h₄ : 4 * ((n / 4 : ℕ) : ℝ) = n := by
      exact_mod_cast (show 4 * (n / 4) = n by omega)
    rw [(h hd).2, Nat.cast_add, Nat.cast_one]
    exact abs_le.mpr ⟨by linarith, by linarith⟩

end Erdos361.Reciprocal
