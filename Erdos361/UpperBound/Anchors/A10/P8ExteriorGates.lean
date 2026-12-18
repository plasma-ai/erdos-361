module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The translated Lev gates for the largest P8 minima -/

@[expose] public section

namespace Erdos361.A10

/-- A prefix of mass above `3/56`, with least scale at least `1/8` and cutoff `2/7`,
has a translated Lev interval strictly straddling one. Its arity is a multiple of the
difference step, and that step is at most two. -/
theorem p8Exterior_straddles {a b m : ℝ} {d k : ℕ}
    (ha : 1 / 8 ≤ a) (hb : b ≤ 2 / 7) (hm : 3 / 56 < m)
    (hd : 0 < d) (hk : 0 < k) (hpack : (d : ℝ) * k * m ≤ b - a) :
    d ≤ 2 ∧ ∃ h : ℕ, 2 * k ≤ h ∧ d ∣ h ∧
      (h : ℝ) * a + 2 * k * (b - a) - k * (k + 1) * d * m < 1 ∧
      1 < (h : ℝ) * a + (h - 2 * k) * (b - a) + k * (k + 1) * d * m := by
  have hdk : d * k ≤ 2 := by
    by_contra! hlarge
    have hlarge' : (3 : ℝ) ≤ (d : ℝ) * k := by
      exact_mod_cast (show 3 ≤ d * k by omega)
    have h := mul_le_mul_of_nonneg_right hlarge' (show 0 ≤ m by linarith)
    linarith only [h, hpack, ha, hb, hm]
  have hd' := (Nat.le_mul_of_pos_right d hk).trans hdk
  have hk' := (Nat.le_mul_of_pos_left k hd).trans hdk
  refine ⟨hd', ?_⟩
  interval_cases d <;> interval_cases k
  · norm_num at hpack
    have hleft : 2 * a + 2 * b - 2 * m < 1 := by linarith
    by_cases hfour : 1 < 2 * a + 2 * b + 2 * m
    · exact ⟨4, by decide, by decide, by norm_num; linarith, by norm_num; linarith⟩
    by_cases hfive : 1 < 2 * a + 3 * b + 2 * m
    · refine ⟨5, by decide, by decide, ?_, by norm_num; linarith⟩
      norm_num
      linarith only [hpack, hfour, hm]
    refine ⟨6, by decide, by decide, ?_, ?_⟩
    · norm_num
      linarith only [hpack, hfour, hfive, hm]
    · norm_num
      linarith only [ha, hm, hpack]
  · norm_num at hpack
    have hleft : 4 * b - 6 * m < 1 := by linarith
    by_cases hfour : 1 < 4 * a + 6 * m
    · exact ⟨4, by decide, by decide, by norm_num; linarith, by norm_num; linarith⟩
    refine ⟨5, by decide, by decide, ?_, ?_⟩
    · norm_num
      linarith only [hfour, hb, hm]
    · norm_num
      linarith only [ha, hm, hpack]
  · norm_num at hpack
    have hleft : 2 * a + 2 * b - 4 * m < 1 := by linarith
    by_cases hfour : 1 < 2 * a + 2 * b + 4 * m
    · exact ⟨4, by decide, by decide, by norm_num; linarith, by norm_num; linarith⟩
    refine ⟨6, by decide, by decide, ?_, ?_⟩
    · norm_num
      linarith only [hpack, hfour, hm]
    · norm_num
      linarith only [ha, hm, hpack]
  · omega

end Erdos361.A10
