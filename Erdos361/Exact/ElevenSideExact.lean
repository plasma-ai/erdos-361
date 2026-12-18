module

public import Erdos361.Exact.ElevenSideExactMoving
import Erdos361.Exact.ElevenSideProfile
import Erdos361.Exact.TriangularEstimate
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The order-eleven counts on both sides of three tenths

At the 43/140 transition the interval wins at the lower floor and
ties the order-eleven construction at the upper floor when available.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

theorem eleven_side_left_exact {s : ℝ} (hl : 83 / 280 < s) (hu : s < 3 / 10) {M : ℕ → ℕ}
    (hM : Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 s)) :
    ∀ᶠ n in atTop, 420 ∣ n ∧ ¬ 11 ∣ n →
      intervalMaximumSize (M n) n = finalRampCount 11 2 (M n) n + 4 ∧
      intervalMaximumSize (n - M n - 1) n = finalRampCount 11 7 (n - M n - 1) n + 4 :=
  eleven_side_left_of_profile hl hu (eleven_side_profile_left hl hu) hM

theorem eleven_side_right_exact {s : ℝ} (hl : 3 / 10 < s) (hu : s < 43 / 140) {M : ℕ → ℕ}
    (hM : Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 s)) :
    ∀ᶠ n in atTop, 420 ∣ n ∧ ¬ 11 ∣ n →
      intervalMaximumSize (M n) n = finalRampCount 11 3 (M n) n + 3 ∧
      intervalMaximumSize (n - M n - 1) n = finalRampCount 11 6 (n - M n - 1) n + 4 :=
  eleven_side_right_of_profile hl hu (eleven_side_profile_right hl hu.le) hM

/-- For a moving endpoint at the transition take the larger available
count separately in each column. -/
theorem eleven_side_join_exact {M : ℕ → ℕ}
    (hM : Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 (43 / 140))) :
    ∀ᶠ n in atTop, 420 ∣ n →
      let N := M n
      let low := N - n / 4 + 2 + triangularInverse (n - 3 * N + 2)
      let high := n / 4 + 1
      intervalMaximumSize N n =
        (if 11 ∣ n then low else max (finalRampCount 11 3 N n + 3) low) ∧
      intervalMaximumSize (n - N - 1) n =
        (if 11 ∣ n then high else max (finalRampCount 11 6 (n - N - 1) n + 4) high) :=
  eleven_side_join_of_profile (eleven_side_profile_right (by norm_num) le_rfl) hM

theorem eleven_side_left_real {s : ℝ} (hl : 83 / 280 < s) (hu : s < 3 / 10) :
    ∀ᶠ n in atTop, 420 ∣ n ∧ ¬ 11 ∣ n →
      maximumSizeReal s n = finalRampCount 11 2 ⌊s * n⌋₊ n + 4 ∧
      maximumSizeReal (1 - s) n = finalRampCount 11 7 ⌊(1 - s) * n⌋₊ n + 4 :=
  eleven_side_fixed (by linarith) (by linarith) _ (fun M n => finalRampCount 11 2 M n + 4)
    (fun M n => finalRampCount 11 7 M n + 4) (fun _ => eleven_side_left_exact hl hu)

theorem eleven_side_right_real {s : ℝ} (hl : 3 / 10 < s) (hu : s < 43 / 140) :
    ∀ᶠ n in atTop, 420 ∣ n ∧ ¬ 11 ∣ n →
      maximumSizeReal s n = finalRampCount 11 3 ⌊s * n⌋₊ n + 3 ∧
      maximumSizeReal (1 - s) n = finalRampCount 11 6 ⌊(1 - s) * n⌋₊ n + 4 :=
  eleven_side_fixed (by linarith) (by linarith) _ (fun M n => finalRampCount 11 3 M n + 3)
    (fun M n => finalRampCount 11 6 M n + 4) (fun _ => eleven_side_right_exact hl hu)

private theorem eleven_side_floor (n : ℕ) :
    ⌊(43 : ℝ) / 140 * n⌋₊ = 43 * n / 140 := by
  rw [div_mul_eq_mul_div]
  simpa using Nat.floor_div_eq_div (K := ℝ) (43 * n) 140

theorem eleven_side_join_real :
    ∀ᶠ n in atTop, 420 ∣ n →
      maximumSizeReal (43 / 140) n =
        ⌊(43 : ℝ) / 140 * n⌋₊ - n / 4 + 2 + triangularInverse (n - 3 * ⌊(43 : ℝ) / 140 * n⌋₊ + 2) ∧
      maximumSizeReal (1 - 43 / 140) n = n / 4 + 1 := by
  let F (M n : ℕ) :=
    let low := M - n / 4 + 2 + triangularInverse (n - 3 * M + 2)
    if 11 ∣ n then low else max (finalRampCount 11 3 M n + 3) low
  let G (M n : ℕ) :=
    if 11 ∣ n then n / 4 + 1 else max (finalRampCount 11 6 M n + 4) (n / 4 + 1)
  have he := eleven_side_fixed (s := 43 / 140) (by norm_num) (by norm_num)
    (fun n => 420 ∣ n) F G (fun _ => eleven_side_join_exact)
  filter_upwards [he] with n h
  intro hd
  have hf : ⌊((1 : ℝ) - 43 / 140) * n⌋₊ = 97 * n / 140 := by
    rw [show (1 : ℝ) - 43 / 140 = 97 / 140 by norm_num, div_mul_eq_mul_div]
    simpa using Nat.floor_div_eq_div (K := ℝ) (97 * n) 140
  rw [(h hd).1, (h hd).2, eleven_side_floor, hf]
  dsimp only [F, G]
  by_cases h11 : 11 ∣ n
  · simp only [h11, ite_true, and_self]
  · obtain ⟨h₁, h₂⟩ := eleven_side_floors hd h11
    simp only [ite_eq_right h11, h₁, h₂]
    omega

theorem square_root_eleven_side_left {s : ℝ} (hl : 83 / 280 < s) (hu : s < 3 / 10) :
    SquareRootBound s (fun n => 420 ∣ n ∧ ¬ 11 ∣ n) ∧
      SquareRootBound (1 - s) (fun n => 420 ∣ n ∧ ¬ 11 ∣ n) := by
  have he := eleven_side_left_real hl hu
  constructor
  · exact square_root_eleven_side_ramp (l := 2) (k := 3) (c := 4) (by linarith)
      (by norm_num; linarith) (by decide) (by decide) (by decide) (he.mono fun _ h hd => (h hd).1)
  · exact square_root_eleven_side_ramp (l := 7) (k := 28) (c := 4) (by linarith)
      (by norm_num; linarith) (by decide) (by decide) (by decide) (he.mono fun _ h hd => (h hd).2)

theorem square_root_eleven_side_right {s : ℝ} (hl : 3 / 10 < s) (hu : s < 43 / 140) :
    SquareRootBound s (fun n => 420 ∣ n ∧ ¬ 11 ∣ n) ∧
      SquareRootBound (1 - s) (fun n => 420 ∣ n ∧ ¬ 11 ∣ n) := by
  have he := eleven_side_right_real hl hu
  constructor
  · exact square_root_eleven_side_ramp (l := 3) (k := 6) (c := 3) (by linarith)
      (by norm_num; linarith) (by decide) (by decide) (by decide) (he.mono fun _ h hd => (h hd).1)
  · exact square_root_eleven_side_ramp (l := 6) (k := 21) (c := 4) (by linarith)
      (by norm_num; linarith) (by decide) (by decide) (by decide) (he.mono fun _ h hd => (h hd).2)

theorem square_root_eleven_side_join :
    SquareRootBound (43 / 140) (fun n => 420 ∣ n) ∧
      SquareRootBound (1 - 43 / 140) (fun n => 420 ∣ n) := by
  constructor
  · apply square_root_of_rows (by norm_num) ∅ 6
    filter_upwards [eleven_side_join_real] with n h
    intro hd
    refine Or.inr ⟨by norm_num, ?_⟩
    have hk : ⌊1 / ((43 : ℝ) / 140)⌋₊ = 3 := by
      rw [Nat.floor_eq_iff (by norm_num)]
      norm_num
    have h₁ : 35 * ((43 * n / 140 - n / 4 : ℕ) : ℝ) = 2 * n := by
      exact_mod_cast (show 35 * (43 * n / 140 - n / 4) = 2 * n by omega)
    have h₂ : 140 * ((n - 3 * (43 * n / 140) + 2 : ℕ) : ℝ) = 11 * n + 280 := by
      exact_mod_cast (show 140 * (n - 3 * (43 * n / 140) + 2) = 11 * n + 280 by omega)
    have hx : 0 ≤ (1 - 3 * (43 / 140)) * (n : ℝ) :=
      mul_nonneg (by norm_num) (Nat.cast_nonneg _)
    have hgap : |((n - 3 * (43 * n / 140) + 2 : ℕ) : ℝ) - (1 - 3 * (43 / 140)) * n| ≤ 2 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    have ht := triangularInverse_approx hx hgap
    rw [Real.sqrt_mul_self (by norm_num : (0 : ℝ) ≤ 2)] at ht
    rw [(h hd).1, eleven_side_floor, Nat.cast_add, Nat.cast_add, Nat.cast_ofNat,
      intervalSlope, intervalRoot, hk, Nat.cast_ofNat, show (3 : ℝ) + 1 = 4 by norm_num]
    exact abs_le.mpr ⟨by linarith only [h₁, (abs_le.mp ht).1],
      by linarith only [h₁, (abs_le.mp ht).2]⟩
  · apply square_root_of_linear (by norm_num)
    refine ⟨{1 / 4}, 1, ?_⟩
    filter_upwards [eleven_side_join_real] with n h
    intro hd
    refine ⟨1 / 4, by simp, ?_⟩
    have h₄ : 4 * ((n / 4 : ℕ) : ℝ) = n := by
      exact_mod_cast (show 4 * (n / 4) = n by omega)
    rw [(h hd).2, Nat.cast_add, Nat.cast_one]
    exact abs_le.mpr ⟨by linarith, by linarith⟩

end Erdos361.Reciprocal
