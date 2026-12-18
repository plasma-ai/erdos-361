module

public import Erdos361.UpperBound.Rows.Row17.Reverse
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Reversed windows on the lower plateau at one third -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Row17 Shared

/-- Choose the top and number of windows. If the remainder extends
past the minimum, its linear charge is strictly below the allowance. -/
private theorem third_plateau_windows {a : ℝ} (ha : 0 < a) (ha' : a < 1 / 9) :
    ∃ (k : ℕ) (t : ℝ),
      let A := t - k * a
      let q := 1 / 12 - (13 / 36 - t) - k * a / 4
      t ≤ 13 / 36 ∧ 0 ≤ A ∧ t + A + a / 2 ≤ 1 / 2 ∧ t + A - a / 2 ≤ 11 / 24 ∧
        0 < q ∧ (a < A → 1 / 20 ≤ A ∧ A ≤ 1 / 8 ∧ A / 8 < q) := by
  rcases le_or_gt a (1 / 24) with h | h
  · -- Rounding to the nearest number of periods centers the remainder at 1/12.
    let k := ⌊(5 / 18 + a / 2) / a⌋₊
    have hl : k * a ≤ 5 / 18 + a / 2 :=
      (le_div_iff₀ ha).mp (Nat.floor_le (by positivity))
    have hu : 5 / 18 + a / 2 < (k + 1) * a :=
      (div_lt_iff₀ ha).mp (Nat.lt_floor_add_one _)
    refine ⟨k, 13 / 36, le_rfl, ?_, ?_, ?_, ?_, fun _ => ⟨?_, ?_, ?_⟩⟩ <;> linarith
  have hk : ∃ k : ℕ,
      (k = 6 ∧ a ≤ 1 / 20) ∨ (k = 5 ∧ 1 / 20 ≤ a ∧ a ≤ 3 / 50) ∨
      (k = 4 ∧ 3 / 50 ≤ a ∧ a ≤ 33 / 400) ∨ (k = 3 ∧ 33 / 400 ≤ a) := by
    rcases le_total a (1 / 20) with h₆ | h₆
    · exact ⟨6, .inl ⟨rfl, h₆⟩⟩
    rcases le_total a (3 / 50) with h₅ | h₅
    · exact ⟨5, .inr (.inl ⟨rfl, h₆, h₅⟩)⟩
    rcases le_total a (33 / 400) with h₄ | h₄
    · exact ⟨4, .inr (.inr (.inl ⟨rfl, h₅, h₄⟩))⟩
    exact ⟨3, .inr (.inr (.inr ⟨rfl, h₄⟩))⟩
  obtain ⟨k, hk⟩ := hk
  refine ⟨k, min (13 / 36) (1 / 4 + (2 * k - 1) * a / 4), min_le_left _ _, ?_⟩
  rcases hk with ⟨rfl, h₁⟩ | ⟨rfl, h₀, h₁⟩ | ⟨rfl, h₀, h₁⟩ | ⟨rfl, h₀⟩
  all_goals
    norm_num only [Nat.cast_ofNat]
    rw [min_def]
    split_ifs <;> refine ⟨?_, ?_, ?_, ?_, fun hA => ⟨?_, ?_, ?_⟩⟩ <;> linarith

/-- A positive least scale below one ninth forces an excessive pair
even when the mass is exactly one twelfth at the upper endpoint. -/
theorem third_plateau_reverse {l : Filter ℕ} [l.NeBot] {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile l S P a)
    (ha : 0 < a) (ha' : a < 1 / 9) (hm : 1 / 12 ≤ P (13 / 36))
    (hcap : SparsePrefix P (13 / 36)) : ShortReversePair P a (13 / 36) := by
  obtain ⟨k, t, ht, hA, hb, hcut, hq, hcharge⟩ := third_plateau_windows ha ha'
  let A := t - k * a
  have hp : P A < 1 / 12 - (13 / 36 - t) - k * a / 4 := by
    rcases le_or_gt A a with h | h
    · rw [profileZeroBelowScale l S P a hP.toIsProfile hP.scale A h]
      exact hq
    obtain ⟨hl, hu, he⟩ := hcharge h
    have hc : prefixCap A ≤ A ^ 2 := by
      unfold prefixCap
      apply div_le_self (sq_nonneg A)
      nlinarith only [mul_nonneg hA (show 0 ≤ 1 - A / 4 by linarith)]
    have hs : A ^ 2 ≤ A / 8 := by nlinarith only [mul_le_mul_of_nonneg_right hu hA]
    exact ((hcap A hl (by linarith)).trans (hc.trans hs)).trans_lt he
  refine exists_shortReversePair ha.le ht k hA ?_ ?_ ?_
  · linarith only [hb]
  · linarith only [hcut]
  · change P A + k * a / 4 < P t
    linarith only [hp, hm, profile_sub_le hP.toIsProfile ht]

end Erdos361.Reciprocal
