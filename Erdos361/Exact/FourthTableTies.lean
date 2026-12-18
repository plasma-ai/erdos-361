module

public import Erdos361.Exact.FourthTransferDefs
import Erdos361.Exact.FourthLocalFloors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The prime counts at the two ends of the fourth-band ramps -/

@[expose] public section

namespace Erdos361.Reciprocal

theorem fourth_table_prime_ties {p N n : ℕ} {s l b : ℝ}
    (h : FourthRange p s l b N n) (hl : l ≤ s) (hu : s ≤ b) (hp : p ≠ 9) :
    finalRampCount p 2 N n + 4 ≤ fourthTableLow p s l b N n ∧
      n / 2 - N + finalRampCount p 2 N n + 1 ≤ fourthTableHigh p s l b N n := by
  have hlb : l < b := by
    rcases h.hd.2 with ⟨_, rfl, rfl, _⟩ | ⟨_, rfl, rfl, _⟩ | ⟨h9, _⟩
    · norm_num
    · norm_num
    · exact (hp h9).elim
  unfold fourthTableLow fourthTableHigh
  rcases hl.eq_or_lt with hs | hs
  · subst s
    simp only [ite_eq_right hlb.not_ge, ite_eq_left le_rfl]
    have hR : finalRampCount p 2 N n ≤ n / 30 := by
      rcases h.hd with ⟨hd, (⟨rfl, rfl, rfl, _⟩ | ⟨rfl, rfl, rfl, hd', _⟩ | ⟨h9, _⟩)⟩
      · exact fourth_ramp_eleven_left hd
          (by exact_mod_cast (show 2 * (n : ℝ) ≤ 9 * (N + 1 : ℝ) by linarith only [h.hu]))
          (by exact_mod_cast (show 9 * (N : ℝ) ≤ 2 * n by linarith only [h.hl]))
      · exact fourth_ramp_thirteen_left hd'
          (by exact_mod_cast (show 41 * (n : ℝ) ≤ 180 * (N + 1 : ℝ) by linarith only [h.hu]))
          (by exact_mod_cast (show 180 * (N : ℝ) ≤ 41 * n by linarith only [h.hl]))
      · exact (hp h9).elim
    omega
  simp only [ite_eq_right hs.not_ge]
  rcases hu.eq_or_lt with ht | ht
  · subst s
    simp only [ite_eq_left le_rfl]
    have hR : finalRampCount p 2 N n ≤ N - n / 5 := by
      rcases h.hd with ⟨hd, (⟨rfl, rfl, rfl, _⟩ | ⟨rfl, rfl, rfl, hd', _⟩ | ⟨h9, _⟩)⟩
      · exact fourth_ramp_eleven_right hd
          (by exact_mod_cast (show 19 * (n : ℝ) ≤ 80 * (N + 1 : ℝ) by linarith only [h.hu]))
          (by exact_mod_cast (show 80 * (N : ℝ) ≤ 19 * n by linarith only [h.hl]))
      · exact fourth_ramp_thirteen_right hd'
          (by exact_mod_cast (show 47 * (n : ℝ) ≤ 200 * (N + 1 : ℝ) by linarith only [h.hu]))
          (by exact_mod_cast (show 200 * (N : ℝ) ≤ 47 * n by linarith only [h.hl]))
      · exact (hp h9).elim
    have hL : 2 ≤ triangularInverse (n - 4 * N + 5) := by
      have ht := (triangularInverse_spec (n - 4 * N + 5)).2
      by_contra! hlt
      rcases show triangularInverse (n - 4 * N + 5) = 0 ∨
          triangularInverse (n - 4 * N + 5) = 1 by omega with h' | h' <;> rw [h'] at ht <;> omega
    have hlo := h.lower
    have hup := h.upper
    omega
  · simp [ht.not_ge]

end Erdos361.Reciprocal
