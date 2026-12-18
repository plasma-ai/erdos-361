module

public import Erdos361.Exact.FourthTransfer
import Erdos361.Exact.FourthTableFinite
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Applying the fourth-band transfer to the two floor conventions -/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

private theorem fourth_range {n N p : ℕ} {s l b : ℝ}
    (hl : 1 / 5 < s) (hu : s < 1 / 4) (hn : 10 ^ 24 ≤ n) (hd : FourthClass p l b n)
    (h₁ : (N : ℝ) ≤ s * n) (h₂ : s * n ≤ N + 1) : FourthRange p s l b N n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlow : n < 5 * (N + 1) := by
    exact_mod_cast (show (n : ℝ) < 5 * (N + 1) by
      linarith only [h₂, mul_lt_mul_of_pos_right hl hn'])
  refine ⟨hd, hn, h₁, h₂, by omega, ?_⟩
  exact_mod_cast (show 4 * (N : ℝ) ≤ n by linarith only [h₁, mul_lt_mul_of_pos_right hu hn'])

theorem fourth_table_real_of_profile {s : ℝ} (hl : 1 / 5 < s) (hu : s < 1 / 4)
    (hc : FourthProfile s) (p : ℕ) (l b : ℝ) :
    ∀ᶠ n in atTop, FourthClass p l b n →
      maximumSizeReal s n = fourthTableLow p s l b ⌊s * n⌋₊ n ∧
      maximumSizeReal (1 - s) n = fourthTableHigh p s l b (n - ⌊(1 - s) * n⌋₊ - 1) n := by
  have h₀ : 0 ≤ s := by linarith
  have h₁ : 0 ≤ 1 - s := by linarith
  have hM : Tendsto (fun n : ℕ => (⌊s * n⌋₊ : ℝ) / n) atTop (𝓝 s) :=
    Shared.tendsto_div_of_abs_sub_le le_rfl (Eventually.of_forall (Shared.abs_floor_sub_le h₀))
  let N (n : ℕ) := n - ⌊(1 - s) * n⌋₊ - 1
  have hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 s) := by
    apply Shared.tendsto_div_of_abs_sub_le (K := 2) le_rfl
    refine Eventually.of_forall fun n => ?_
    simpa only [sub_sub_cancel] using Shared.abs_reflectedCutoff_sub_le h₁ (by linarith) n
  filter_upwards [fourth_stable (p := p) (l := l) (b := b) (M := fun n => ⌊s * n⌋₊) hl hu hc hM,
    fourth_stable (p := p) (l := l) (b := b) hl hu hc hN,
    eventually_ge_atTop (10 ^ 24)] with n hm hn hn₀
  intro hd
  have hn' : 0 < n := by omega
  have hn'' := Nat.cast_pos (α := ℝ) |>.mpr hn'
  constructor
  · apply fourth_table_finite_low (fourth_range hl hu hn₀ hd
      (Nat.floor_le (mul_nonneg h₀ hn''.le)) (Nat.lt_floor_add_one _).le) _ (hm hd)
    intro hs
    rw [hs, div_mul_eq_mul_div]
    simpa using Nat.floor_div_eq_div (K := ℝ) (7 * n) 30
  · have hlt : ⌊(1 - s) * n⌋₊ < n := (Nat.floor_lt' hn'.ne').mpr
      (by simpa using mul_lt_mul_of_pos_right (show 1 - s < 1 by linarith) hn'')
    have he : (N n : ℝ) + ⌊(1 - s) * n⌋₊ + 1 = n := by
      exact_mod_cast (show N n + ⌊(1 - s) * n⌋₊ + 1 = n by unfold N; omega)
    have hr : FourthRange p s l b (N n) n := fourth_range hl hu hn₀ hd
      (by linarith only [he, Nat.lt_floor_add_one ((1 - s) * n)])
      (by linarith only [he, Nat.floor_le (mul_nonneg h₁ hn''.le)])
    have hj : s = 7 / 30 → N n = 7 * n / 30 - 1 := by
      intro hs
      have hf : ⌊(1 - s) * n⌋₊ = 23 * n / 30 := by
        rw [hs, show (1 : ℝ) - 7 / 30 = 23 / 30 by norm_num, div_mul_eq_mul_div]
        simpa using Nat.floor_div_eq_div (K := ℝ) (23 * n) 30
      have := hd.1
      unfold N
      omega
    have h := fourth_table_finite_high hr hj (hn hd)
    rw [show n - N n - 1 = ⌊(1 - s) * n⌋₊ by unfold N; omega] at h
    exact h

end Erdos361.Reciprocal
