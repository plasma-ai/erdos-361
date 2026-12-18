module

public import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.T7.Cap420
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The elementary windows of anchor A2

On multiples of `420` with `P(23/60) > 1/12` and least scale `a ≥ 1/24`, `T7.cap420` gives the
pair cap at the least scale within the budget. When `K` least windows reach below the scale
(`23/60 ≤ (K + 1) a`) and their reversed pairs fit the budget (`4 · 23/60 - 1 ≤ (2K - 1) a`),
they hold at most `K a/4`. At `K = 4, 5, 6` this is at most `1/12` on `[23/300, 1/12]`,
`[23/360, 1/15]` and `[23/420, 1/18]`. -/

@[expose] public section

namespace Erdos361.A2

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- **The pair cap at the least scale.** On multiples of `420` with `P(23/60) > 1/12` and
`a ≥ 1/24`, the least positive member is an actual period, and within the budget the cap of
`T7.cap420` has no overrun. -/
theorem windowPairCap_least (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hH : 1 / 12 < P (23 / 60)) (ha : 1 / 24 ≤ a) : WindowPairCap P a := by
  intro u v hu hv hbudget
  have h := T7.cap420 U S P a _ a hP h420 hH ha (leastPositive_actualPeriod hP (by linarith))
    u v hu hv
  rwa [max_eq_left (by linarith), add_zero] at h

/-- **Four, five or six windows.** On multiples of `420` with least scale in `[23/300, 1/12]`,
`[23/360, 1/15]` or `[23/420, 1/18]`, four, five or six least windows give `P(23/60) ≤ 1/12`. -/
theorem elementary (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (ha : 23 / 300 ≤ a ∧ a ≤ 1 / 12 ∨ 23 / 360 ≤ a ∧ a ≤ 1 / 15 ∨
      23 / 420 ≤ a ∧ a ≤ 1 / 18) :
    P (23 / 60) ≤ 1 / 12 := by
  by_contra! hH
  have hcap := windowPairCap_least hP h420 hH (by rcases ha with h | h | h <;> linarith [h.1])
  rcases ha with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · rw [windowTelescoping hP _ 4 (by push_cast; linarith)] at hH
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero,
      Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, sub_zero] at hH
    have h₀₃ := hcap (23 / 60) (23 / 60 - 3 * a) (by norm_num) (by linarith) (by linarith)
    have h₁₂ := hcap (23 / 60 - a) (23 / 60 - 2 * a) (by linarith) (by linarith) (by linarith)
    linarith
  · rw [windowTelescoping hP _ 5 (by push_cast; linarith)] at hH
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero,
      Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, sub_zero] at hH
    have h₀₄ := hcap (23 / 60) (23 / 60 - 4 * a) (by norm_num) (by linarith) (by linarith)
    have h₁₃ := hcap (23 / 60 - a) (23 / 60 - 3 * a) (by linarith) (by linarith) (by linarith)
    have h₂₂ := hcap (23 / 60 - 2 * a) (23 / 60 - 2 * a) (by linarith) (by linarith)
      (by linarith)
    linarith
  · rw [windowTelescoping hP _ 6 (by push_cast; linarith)] at hH
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero,
      Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul, sub_zero] at hH
    have h₀₅ := hcap (23 / 60) (23 / 60 - 5 * a) (by norm_num) (by linarith) (by linarith)
    have h₁₄ := hcap (23 / 60 - a) (23 / 60 - 4 * a) (by linarith) (by linarith) (by linarith)
    have h₂₃ := hcap (23 / 60 - 2 * a) (23 / 60 - 3 * a) (by linarith) (by linarith)
      (by linarith)
    linarith

end Erdos361.A2
