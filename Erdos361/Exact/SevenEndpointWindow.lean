module

public import Erdos361.Exact.SevenEndpoint
import Erdos361.Exact.BandCountUniform
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# A fixed window around 11/24

Subtract n/3 from the endpoint to move the center to 1/8.
The shift is integral on the relevant progression of targets.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

/-- Keep both counts at moving integer endpoints. -/
theorem seven_endpoint_exact {M : ℕ → ℕ}
    (hlim : Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 (11 / 24))) :
    ∀ᶠ n in atTop, 30 ∣ n →
      let N := M n
      let low := N - n / 3 + 1 + triangularInverse (n - 2 * N)
      let high := n / 6 + 1
      intervalMaximumSize N n = (if 7 ∣ n then low else max (sevenMoreCount N n + 2) low) ∧
      intervalMaximumSize (n - N - 1) n =
        (if 7 ∣ n then high else max (n / 2 - N + sevenMoreCount N n + 1) high) := by
  filter_upwards [seven_endpoint_stable seven_endpoint_profile hlim, eventually_ge_atTop 100,
    hlim.eventually (lt_mem_nhds (by norm_num : (4 : ℝ) / 9 < 11 / 24)),
    hlim.eventually (gt_mem_nhds (by norm_num : (11 : ℝ) / 24 < 12 / 25))] with n hh hn hl hu
  intro h30
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [lt_div_iff₀ hn'] at hl
  rw [div_lt_iff₀ hn'] at hu
  have hlo : 4 * n < 9 * M n := by
    exact_mod_cast (show 4 * (n : ℝ) < 9 * M n by linarith)
  have hhi : 25 * M n < 12 * n := by
    exact_mod_cast (show 25 * (M n : ℝ) < 12 * n by linarith)
  exact seven_more_join (by omega) (by omega) hlo (by omega) (hh h30)

/-- One width and threshold suffice for the two exact counts, even
when the endpoint varies with the target. -/
theorem seven_endpoint_window :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ N : ℕ, (11 / 24 - δ) * n ≤ (N : ℝ) →
      (N : ℝ) ≤ (11 / 24 + δ) * n → 30 ∣ n →
      let low := N - n / 3 + 1 + triangularInverse (n - 2 * N)
      let high := n / 6 + 1
      intervalMaximumSize N n = (if 7 ∣ n then low else max (sevenMoreCount N n + 2) low) ∧
      intervalMaximumSize (n - N - 1) n =
        (if 7 ∣ n then high else max (n / 2 - N + sevenMoreCount N n + 1) high) := by
  let P (n N : ℕ) := 30 ∣ n →
    let low := N - n / 3 + 1 + triangularInverse (n - 2 * N)
    let high := n / 6 + 1
    intervalMaximumSize N n = (if 7 ∣ n then low else max (sevenMoreCount N n + 2) low) ∧
    intervalMaximumSize (n - N - 1) n =
      (if 7 ∣ n then high else max (n / 2 - N + sevenMoreCount N n + 1) high)
  have hshift : Tendsto (fun n : ℕ => ((n / 3 : ℕ) : ℝ) / n) atTop (𝓝 (1 / 3)) := by
    apply Shared.tendsto_div_of_abs_sub_le (K := 2) le_rfl
    refine Eventually.of_forall fun n => ?_
    have h := Shared.abs_floor_sub_le (by norm_num : (0 : ℝ) ≤ 1 / 3) n
    have he : ⌊(1 / 3 : ℝ) * n⌋₊ = n / 3 := by
      rw [div_mul_eq_mul_div, one_mul]
      exact_mod_cast Nat.floor_div_eq_div (K := ℝ) n 3
    rwa [he] at h
  obtain ⟨δ, hδ, hwin⟩ := band_uniform_both (k := 8)
      (P := fun n m => P n (m + n / 3)) (by decide) (by
    intro M hM
    apply seven_endpoint_exact (M := fun n => M n + n / 3)
    have h := hM.add hshift
    norm_num at h
    simpa only [Nat.cast_add, add_div] using h)
  refine ⟨min δ (1 / 8), lt_min hδ (by norm_num), ?_⟩
  filter_upwards [hwin] with n h
  intro N hl hu h30
  have he : 3 * ((n / 3 : ℕ) : ℝ) = n := by
    exact_mod_cast (show 3 * (n / 3) = n by omega)
  have hsmall := mul_le_mul_of_nonneg_right
    (min_le_right δ (1 / 8)) (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  have hlarge := mul_le_mul_of_nonneg_right
    (min_le_left δ (1 / 8)) (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  have hN : n / 3 ≤ N := by
    exact_mod_cast (show ((n / 3 : ℕ) : ℝ) ≤ N by linarith)
  have hp := h (N - n / 3)
    (by rw [Nat.cast_sub hN]; norm_num; linarith)
    (by rw [Nat.cast_sub hN]; norm_num; linarith)
  rw [Nat.sub_add_cancel hN] at hp
  exact hp h30

end Erdos361.Reciprocal
