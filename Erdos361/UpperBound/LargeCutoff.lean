module

public import Erdos361.UpperBound.Candidate
public import Erdos361.RealParameters
import Mathlib.Tactic.Linarith

/-! # The general candidate in the exact large-cutoff range -/

@[expose] public section

namespace Erdos361

/-- The exact large-cutoff formula differs from the candidate times n by at most two. -/
theorem largeCutoffCandidate_bound {c : ℝ} (hc : 1 ≤ c) {n : ℕ} (hn : 0 < n) :
    |(maximumSizeReal c n : ℝ) - n * leadingCandidate c n| ≤ 2 := by
  have hn' : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hcn : (n : ℝ) ≤ c * n := by simpa using mul_le_mul_of_nonneg_right hc hn'
  have hhalf : (n + 1) / 2 ≤ ⌊c * n⌋₊ := by
    have h := Nat.le_floor hcn
    omega
  have hlo : n ≤ 2 * ((n + 1) / 2) := by omega
  have hhi : 2 * ((n + 1) / 2) ≤ n + 1 := by omega
  have hlo' : (n : ℝ) ≤ 2 * (((n + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast hlo
  have hhi' : 2 * (((n + 1) / 2 : ℕ) : ℝ) ≤ n + 1 := by exact_mod_cast hhi
  have hfloor := Nat.floor_le (hn'.trans hcn)
  have hround := Nat.lt_floor_add_one (c * n)
  rw [maximumSizeReal_eq_of_one_le_proved hc hn, Nat.cast_sub hhalf]
  simp only [leadingCandidate, ite_eq_right (not_lt.mpr hc)]
  apply abs_le.mpr
  constructor <;> linarith [mul_comm (n : ℝ) c]

end Erdos361
