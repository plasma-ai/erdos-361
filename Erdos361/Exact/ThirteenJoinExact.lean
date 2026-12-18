module

public import Erdos361.Exact.ThirteenJoinFinite
public import Erdos361.Exact.ElevenExtendExact
import Erdos361.Exact.ElevenSideExactMoving
import Erdos361.Exact.ThirteenJoinProfile
import Erdos361.Exact.ThirteenJoinFloors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Both columns at the order-thirteen transition -/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

theorem thirteen_join_moving {M : ℕ → ℕ}
    (hM : Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 (11 / 36))) :
    ∀ᶠ n in atTop, 4620 ∣ n →
      let N := M n
      let low := N - n / 4 + 2 + triangularInverse (n - 3 * N + 2)
      let high := n / 4 + 1
      intervalMaximumSize N n =
        (if 13 ∣ n then low else max (finalRampCount 13 3 N n + 4) low) ∧
      intervalMaximumSize (n - N - 1) n =
        (if 13 ∣ n then high else max (finalRampCount 13 8 (n - N - 1) n + 5) high) := by
  have h := thirteen_join_stable @thirteen_join_profile hM
  filter_upwards [h, eventually_ge_atTop (10 ^ 18),
    hM.eventually (lt_mem_nhds (by norm_num : (305 : ℝ) / 1000 < 11 / 36)),
    hM.eventually (gt_mem_nhds (by norm_num : (11 : ℝ) / 36 < 306 / 1000))] with n h hn hl hu
  intro hd
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [lt_div_iff₀ hn'] at hl
  rw [div_lt_iff₀ hn'] at hu
  apply thirteen_join_finite hd hn _ _ (h hd)
  · exact_mod_cast (show 305 * (n : ℝ) ≤ 1000 * M n by linarith)
  · exact_mod_cast (show 1000 * (M n : ℝ) ≤ 306 * n by linarith)

theorem thirteen_join_real :
    ∀ᶠ n in atTop, 4620 ∣ n →
      maximumSizeReal (11 / 36) n = ⌊(11 / 36 : ℝ) * n⌋₊ - n / 4 + 2 +
        triangularInverse (n - 3 * ⌊(11 / 36 : ℝ) * n⌋₊ + 2) ∧
      maximumSizeReal (1 - 11 / 36) n =
        n / 4 + 1 + if n / 4620 % 39 = 31 ∨ n / 4620 % 39 = 34 then 1 else 0 := by
  let F (M n : ℕ) :=
    let low := M - n / 4 + 2 + triangularInverse (n - 3 * M + 2)
    if 13 ∣ n then low else max (finalRampCount 13 3 M n + 4) low
  let G (M n : ℕ) :=
    if 13 ∣ n then n / 4 + 1 else max (finalRampCount 13 8 M n + 5) (n / 4 + 1)
  have he := eleven_side_fixed (s := 11 / 36) (by norm_num) (by norm_num)
    (fun n => 4620 ∣ n) F G (fun _ => thirteen_join_moving)
  filter_upwards [he, eventually_ge_atTop 100] with n h hn hd
  have h₁ : ⌊(11 / 36 : ℝ) * n⌋₊ = 11 * n / 36 := by
    rw [div_mul_eq_mul_div]
    simpa using Nat.floor_div_eq_div (K := ℝ) (11 * n) 36
  have h₂ : ⌊((1 : ℝ) - 11 / 36) * n⌋₊ = 25 * n / 36 := by
    rw [show (1 : ℝ) - 11 / 36 = 25 / 36 by norm_num, div_mul_eq_mul_div]
    simpa using Nat.floor_div_eq_div (K := ℝ) (25 * n) 36
  rw [(h hd).1, (h hd).2, h₁, h₂]
  refine ⟨?_, thirteen_join_floor_high hd⟩
  simp [F, max_eq_right (thirteen_join_floor_low hd hn)]

theorem square_root_thirteen_join :
    SquareRootBound (11 / 36) (fun n => 4620 ∣ n) ∧
      SquareRootBound (1 - 11 / 36) (fun n => 4620 ∣ n) := by
  constructor
  · exact square_root_quarter_interval (by norm_num) (by norm_num)
      (by intro n hn; omega) (thirteen_join_real.mono fun _ h hn => (h hn).1)
  apply square_root_of_linear (by norm_num)
  refine ⟨{1 / 4}, 2, ?_⟩
  filter_upwards [thirteen_join_real] with n h hd
  refine ⟨1 / 4, by simp, ?_⟩
  have h₄ : 4 * ((n / 4 : ℕ) : ℝ) = n := by
    exact_mod_cast (show 4 * (n / 4) = n by omega)
  rw [(h hd).2]
  split <;> push_cast <;> exact abs_le.mpr ⟨by linarith, by linarith⟩

end Erdos361.Reciprocal
