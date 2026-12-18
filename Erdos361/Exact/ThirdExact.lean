module

public import Erdos361.Exact.BandCountExact
public import Erdos361.Exact.ThirdStability
import Mathlib.Tactic.Linarith

/-! # Exact counts just below one third on multiples of sixty -/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

/-- At moving endpoints the triangular correction uses the actual gap. -/
theorem third_exact {c : ℝ} {M : ℕ → ℕ} (hc : 13 / 40 < c) (hch : c ≤ 1 / 3)
    (hM : Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 c)) :
    ∀ᶠ n in atTop, 60 ∣ n → 3 * M n ≤ n →
      intervalMaximumSize (M n) n = M n - n / 4 + 2 + triangularInverse (n - 3 * M n + 2) := by
  have h := band_exact_of_stability (k := 3) (P := fun n => 60 ∣ n)
    (by decide) (by norm_num; linarith) hM (third_stability hc hch hM)
  filter_upwards [h] with n hn
  intro h60 hm
  have ht := hn h60 ((by decide : 4 ∣ 60).trans h60) hm
  convert ht using 2
  congr 1

/-- The exact count at every fixed cutoff in (13/40, 1/3]. -/
theorem maximumSizeReal_third_exact {c : ℝ} (hc : 13 / 40 < c) (hch : c ≤ 1 / 3) :
    ∀ᶠ n in atTop, 60 ∣ n → maximumSizeReal c n =
      ⌊c * n⌋₊ - n / 4 + 2 + triangularInverse (n - 3 * ⌊c * n⌋₊ + 2) := by
  have hM : Tendsto (fun n : ℕ => (⌊c * n⌋₊ : ℝ) / n) atTop (𝓝 c) :=
    Shared.tendsto_div_of_abs_sub_le le_rfl
      (Eventually.of_forall (Shared.abs_floor_sub_le (show 0 ≤ c by linarith)))
  filter_upwards [third_exact (M := fun n => ⌊c * n⌋₊) hc hch hM] with n hn
  intro h60
  apply hn h60
  have hlo := Nat.floor_le (mul_nonneg (by linarith : 0 ≤ c) (Nat.cast_nonneg n))
  exact_mod_cast (show 3 * (⌊c * n⌋₊ : ℝ) ≤ n by
    linarith [mul_le_mul_of_nonneg_right hch (Nat.cast_nonneg n)])

end Erdos361.Reciprocal
