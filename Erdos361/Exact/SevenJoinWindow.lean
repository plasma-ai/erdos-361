module

public import Erdos361.Exact.SevenJoinExact
import Erdos361.Exact.BandCountUniform
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# A fixed window around 37/150

Subtract 7n/30 from the endpoint to move the center to 1/75.
The shift is integral on the relevant progression of targets.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

/-- One width and threshold suffice for the two exact counts, even
when the endpoint varies with the target. -/
theorem seven_join_window :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ N : ℕ, (37 / 150 - δ) * n ≤ (N : ℝ) →
      (N : ℝ) ≤ (37 / 150 + δ) * n → 60 ∣ n →
      let low := N - n / 5 + 2 + triangularInverse (n - 4 * N + 5)
      let high := n / 2 - n / 5 + 1
      intervalMaximumSize N n = (if 7 ∣ n then low else max (sevenCount N n + 3) low) ∧
      intervalMaximumSize (n - N - 1) n =
        (if 7 ∣ n then high else max (n / 2 - N + sevenCount N n + 1) high) := by
  let P (n N : ℕ) := 60 ∣ n →
    let low := N - n / 5 + 2 + triangularInverse (n - 4 * N + 5)
    let high := n / 2 - n / 5 + 1
    intervalMaximumSize N n = (if 7 ∣ n then low else max (sevenCount N n + 3) low) ∧
    intervalMaximumSize (n - N - 1) n =
      (if 7 ∣ n then high else max (n / 2 - N + sevenCount N n + 1) high)
  have hshift : Tendsto (fun n : ℕ => ((7 * n / 30 : ℕ) : ℝ) / n) atTop (𝓝 (7 / 30)) := by
    apply Shared.tendsto_div_of_abs_sub_le (K := 2) le_rfl
    refine Eventually.of_forall fun n => ?_
    have h := Shared.abs_floor_sub_le (by norm_num : (0 : ℝ) ≤ 7 / 30) n
    have he : ⌊(7 / 30 : ℝ) * n⌋₊ = 7 * n / 30 := by
      rw [div_mul_eq_mul_div]
      simpa using Nat.floor_div_eq_div (K := ℝ) (7 * n) 30
    rwa [he] at h
  obtain ⟨δ, hδ, hwin⟩ := band_uniform_both (k := 75)
      (P := fun n m => P n (m + 7 * n / 30)) (by decide) (by
    intro M hM
    apply seven_join_exact (M := fun n => M n + 7 * n / 30)
    have h := hM.add hshift
    norm_num at h
    simpa only [Nat.cast_add, add_div] using h)
  refine ⟨min δ (1 / 75), lt_min hδ (by norm_num), ?_⟩
  filter_upwards [hwin] with n h
  intro N hl hu h60
  have he : 30 * ((7 * n / 30 : ℕ) : ℝ) = 7 * n := by
    exact_mod_cast (show 30 * (7 * n / 30) = 7 * n by omega)
  have hsmall := mul_le_mul_of_nonneg_right
    (min_le_right δ (1 / 75)) (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  have hlarge := mul_le_mul_of_nonneg_right
    (min_le_left δ (1 / 75)) (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  have hN : 7 * n / 30 ≤ N := by
    exact_mod_cast (show ((7 * n / 30 : ℕ) : ℝ) ≤ N by linarith)
  have hp := h (N - 7 * n / 30)
    (by rw [Nat.cast_sub hN]; norm_num; linarith)
    (by rw [Nat.cast_sub hN]; norm_num; linarith)
  rw [Nat.sub_add_cancel hN] at hp
  exact hp h60

end Erdos361.Reciprocal
