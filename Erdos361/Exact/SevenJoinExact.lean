module

public import Erdos361.Exact.SevenJoinTransfer
import Erdos361.Exact.SevenNear
import Erdos361.Exact.BandHigh
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Moving endpoints at the transition 37/150

For targets divisible by seven the zero class cannot be dense.
For all other multiples of sixty take the larger construction at
each endpoint, retaining its own rounding correction.
-/

@[expose] public section

open Filter Topology Finset

namespace Erdos361.Reciprocal

private theorem seven_join_dividing {N n : ℕ} (h60 : 60 ∣ n) (h7 : 7 ∣ n)
    (hlo : 245 * n ≤ 1000 * N) (hhi : 4 * N ≤ n) (hn : 1000000 ≤ n)
    (hclose : ∀ C ⊆ Icc 1 N, Avoids C n → N - n / 5 ≤ C.card → SevenJoinDense N n C) :
    intervalMaximumSize N n = N - n / 5 + 2 + triangularInverse (n - 4 * N + 5) ∧
    intervalMaximumSize (n - N - 1) n = n / 2 - n / 5 + 1 := by
  have h5 : n = (4 + 1) * (n / 5) := by omega
  have hroom : ∀ C ⊆ Icc 1 N, Avoids C n → N - n / 5 ≤ C.card →
      (4 + 1) ^ 5 * ((Ioc (n / 5) N \ C).card + 1) + n / 5 + (n - 4 * N) ≤ N := by
    intro C hC ha hsize
    rcases hclose C hC ha hsize with h | h
    · exact h
    have hh := seven_forbid (by omega : 20 * n ≤ 100 * N) ha h (empty_subset _) (by simp)
    exact False.elim (hh (by simp [dvd_mul_of_dvd_right h7]))
  let L := triangularInverse (n - 4 * N + 5)
  obtain ⟨hl, hu⟩ := triangularInverse_spec (n - 4 * N + 5)
  have ht : L * (L + 1) / 2 < n - 4 * N + (4 - 1) * 4 / 2 := by unfold L; omega
  obtain ⟨hk, hv, hL⟩ := band_fits (by decide : 2 ≤ 4) h5 hhi (by omega) ht
  exact ⟨band_eq_of_stability (by decide : 2 ≤ 4) h5 hk hv hhi hL ht (by omega) hroom,
    band_high_eq_of_stability (by decide : 3 ≤ 4) h5 (by omega) (by omega) hhi hroom⟩

theorem seven_join_exact {M : ℕ → ℕ}
    (hlim : Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 (37 / 150))) :
    ∀ᶠ n in atTop, 60 ∣ n →
      let N := M n
      let low := N - n / 5 + 2 + triangularInverse (n - 4 * N + 5)
      let high := n / 2 - n / 5 + 1
      intervalMaximumSize N n = (if 7 ∣ n then low else max (sevenCount N n + 3) low) ∧
      intervalMaximumSize (n - N - 1) n =
        (if 7 ∣ n then high else max (n / 2 - N + sevenCount N n + 1) high) := by
  filter_upwards [seven_join_stability hlim, eventually_ge_atTop 1000000,
    hlim.eventually (lt_mem_nhds (by norm_num : (245 : ℝ) / 1000 < 37 / 150)),
    hlim.eventually (gt_mem_nhds (by norm_num : (37 : ℝ) / 150 < 1 / 4))] with n hh hn hl hu
  intro h60
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [lt_div_iff₀ hn'] at hl
  rw [div_lt_iff₀ hn'] at hu
  have hlo : 245 * n ≤ 1000 * M n := by
    exact_mod_cast (show 245 * (n : ℝ) ≤ 1000 * M n by linarith)
  have hhi : 4 * M n ≤ n := by exact_mod_cast (show 4 * (M n : ℝ) ≤ n by linarith)
  by_cases h7 : 7 ∣ n
  · simpa only [ite_eq_left h7] using seven_join_dividing h60 h7 hlo hhi hn (hh h60)
  · simpa only [ite_eq_right h7] using seven_join_count h60 h7 hlo hhi hn (hh h60)

end Erdos361.Reciprocal
