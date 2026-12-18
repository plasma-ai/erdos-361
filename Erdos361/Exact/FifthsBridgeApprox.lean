module

public import Erdos361.Exact.FifthsBridgeCounts
import all Erdos361.Exact.FinalSwitchApprox
import Mathlib.Tactic.Linarith

/-! # A uniform rounding bound for the three counts -/

@[expose] public section

namespace Erdos361.Reciprocal

private theorem fifths_bridge_max {x y a b : ℝ} (hx : |x - a| ≤ 10) (hy : |y - b| ≤ 10) :
    |max x y - max a b| ≤ 10 := by
  obtain ⟨_, _⟩ := abs_le.mp hx
  obtain ⟨_, _⟩ := abs_le.mp hy
  rw [abs_le]
  constructor
  · rcases max_choice a b with h | h <;> rw [h] <;> linarith [le_max_left x y, le_max_right x y]
  · rcases max_choice x y with h | h <;> rw [h] <;> linarith [le_max_left a b, le_max_right a b]

theorem fifths_bridge_approx {n N : ℕ} {s : ℝ} (hd : 420 ∣ n)
    (hl : 2 * n ≤ 5 * N) (hu : N < 3 * n / 7) (h₁ : (N : ℝ) ≤ s * n)
    (h₂ : s * n ≤ (N : ℝ) + 1) :
    |(fifthsBridgeLow N n : ℝ) - fifthsBridgeMass s n * n| ≤ 10 ∧
      |((fifthsBridgeHigh N n : ℝ) - (n / 2 - N : ℕ)) - fifthsBridgeMass s n * n| ≤ 10 := by
  have h₁₀ : 10 * ((n / 10 : ℕ) : ℝ) = n := by exact_mod_cast (show 10 * (n / 10) = n by omega)
  have hh : 2 * ((n / 2 - N : ℕ) : ℝ) + 2 * N = n := by
    exact_mod_cast (show 2 * (n / 2 - N) + 2 * N = n by omega)
  have h₇ : 28 * ((N - 9 * n / 28 : ℕ) : ℝ) + 9 * n = 28 * N := by
    exact_mod_cast (show 28 * (N - 9 * n / 28) + 9 * n = 28 * N by omega)
  have h₇' : 28 * ((5 * n / 28 : ℕ) : ℝ) = 5 * n := by
    exact_mod_cast (show 28 * (5 * n / 28) = 5 * n by omega)
  have hn' : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have low : |((max (n / 10 + 2) (N - 9 * n / 28 + 4) : ℕ) : ℝ) -
      max (1 / 10) (s - 9 / 28) * n| ≤ 10 := by
    rw [Nat.cast_max, max_mul_of_nonneg _ _ hn']
    apply fifths_bridge_max <;> push_cast <;> rw [abs_le] <;> constructor <;> linarith
  have high : |((max (n / 2 - N + n / 10 + 1) (5 * n / 28 + 2) : ℕ) : ℝ) -
      (n / 2 - N : ℕ) - max (1 / 10) (s - 9 / 28) * n| ≤ 10 := by
    rw [Nat.cast_max, ← max_sub_sub_right, max_mul_of_nonneg _ _ hn']
    apply fifths_bridge_max <;> push_cast <;> rw [abs_le] <;> constructor <;> linarith
  unfold fifthsBridgeLow fifthsBridgeHigh fifthsBridgeMass
  split
  · simpa only [max_eq_left (Nat.zero_le _)] using And.intro low high
  rw [Nat.cast_max, max_mul_of_nonneg _ _ hn']
  conv => rhs; rw [Nat.cast_max, ← max_sub_sub_right]
  constructor
  · apply fifths_bridge_max low
    obtain ⟨ha, hb⟩ := final_eleven_four_error (M := N) hd (by omega)
    have ha' : 11 * (finalRampCount 11 4 N n : ℝ) + n ≤ 5 * N := by exact_mod_cast ha
    have hb' : 5 * (N : ℝ) ≤ 11 * finalRampCount 11 4 N n + n + 50 := by exact_mod_cast hb
    push_cast
    rw [abs_le]
    constructor <;> linarith
  · apply fifths_bridge_max high
    let M := n - N - 1
    have hm : (M : ℝ) + N + 1 = n := by exact_mod_cast (show M + N + 1 = n by unfold M; omega)
    obtain ⟨ha, hb⟩ := final_eleven_five_error (M := M) hd (by unfold M; omega)
    have ha' : 22 * (finalRampCount 11 5 M n : ℝ) + 3 * n ≤ 12 * M := by exact_mod_cast ha
    have hb' : 12 * (M : ℝ) ≤ 22 * finalRampCount 11 5 M n + 3 * n + 120 := by exact_mod_cast hb
    push_cast
    rw [abs_le]
    constructor <;> linarith

end Erdos361.Reciprocal
