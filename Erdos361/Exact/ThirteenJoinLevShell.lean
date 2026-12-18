module

public import Erdos361.Exact.ThirteenJoinData
import Erdos361.UpperBound.Rows.T5b.Lev
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Translated intervals for the four-window prefixes at 11/36

The span of the shorter prefix bounds the product of the step
and the Lev parameter by six in the first range and five in the
second. In every case one or two multiples of the step force a
translated interval to contain the target in its interior.
-/

@[expose] public section

namespace Erdos361.Reciprocal

open Certificates.LevBranches

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

private theorem shell_parameters (D : ThirteenJoinData U S P a)
    {m : ℕ} (hm : m ≤ 6) (hp : 0 < P (11 / 36 - 4 * a))
    (hw : 11 / 36 - 4 * a < a + (m + 1) * P (11 / 36 - 4 * a)) :
    ∃ (b : ℝ) (d k : ℕ), 1 ≤ d ∧ d ≤ m ∧ 1 ≤ k ∧ k * d ≤ m ∧
      b ≤ 11 / 36 - 4 * a ∧ a + k * d * P (11 / 36 - 4 * a) ≤ b ∧
      b ≤ a + (k + 1) * d * P (11 / 36 - 4 * a) ∧
      ∀ h : ℕ, 2 * k ≤ h → d ∣ h →
        1 ≤ levL d k h b a (P (11 / 36 - 4 * a)) ∨ levU d k h b a (P (11 / 36 - 4 * a)) ≤ 1 := by
  obtain ⟨b, d, k, hd, hk, hb, hlo, hhi, hfill⟩ :=
    T5b.donorLev D.hP D.hD (by linarith [D.hb]) hp
  have hkd : k * d ≤ m := by
    by_contra! h
    have h' : (m : ℝ) + 1 ≤ (k : ℝ) * d := by
      exact_mod_cast (show m + 1 ≤ k * d by omega)
    linarith only [hlo, hb, hw, mul_le_mul_of_nonneg_right h' hp.le]
  have hd' : d ≤ m := (Nat.le_mul_of_pos_left d hk).trans hkd
  have hdiv : d ∣ 4620 := by
    have : d ≤ 6 := hd'.trans hm
    interval_cases d <;> decide
  exact ⟨b, d, k, hd, hd', hk, hkd, hb, hlo, hhi, fun h h₁ h₂ => hfill h h₁ hdiv (Or.inr h₂)⟩

set_option maxHeartbeats 800000 in
theorem thirteen_join_short_lev5 (D : ThirteenJoinData U S P a)
    (ha : 2 / 45 ≤ a) (hb : a ≤ 107 / 2000) :
    P (11 / 36 - 4 * a) < 1 / 18 - 41 * a / 44 := by
  by_contra! hscore
  obtain ⟨b, d, k, hd, hd', hk, hkd, htop, hlo, hhi, h⟩ :=
    shell_parameters D (m := 6) le_rfl (by linarith) (by norm_num; linarith)
  interval_cases d
  · have : k ≤ 6 := by omega
    interval_cases k
    · rcases h 17 (by decide) (by decide) with h₁ | h₁
      · norm_num [levL] at h₁ hlo hhi
        linarith
      rcases h 18 (by decide) (by decide) with h₂ | h₂ <;>
        norm_num [levL, levU] at h₁ h₂ hlo hhi <;> linarith
    · rcases h 16 (by decide) (by decide) with H | H <;>
        norm_num [levL, levU] at H hlo hhi <;> linarith
    · rcases h 15 (by decide) (by decide) with H | H <;>
        norm_num [levL, levU] at H hlo hhi <;> linarith
    · rcases h 14 (by decide) (by decide) with h₁ | h₁
      · norm_num [levL] at h₁ hlo hhi
        linarith
      rcases h 15 (by decide) (by decide) with h₂ | h₂ <;>
        norm_num [levL, levU] at h₁ h₂ hlo hhi <;> linarith
    all_goals
      rcases h 13 (by decide) (by decide) with h₁ | h₁
      · norm_num [levL] at h₁ hlo hhi
        linarith
      rcases h 14 (by decide) (by decide) with h₂ | h₂ <;>
        norm_num [levL, levU] at h₁ h₂ hlo hhi <;> linarith
  · have : k ≤ 3 := by omega
    interval_cases k
    · rcases h 16 (by decide) (by decide) with H | H <;>
        norm_num [levL, levU] at H hlo hhi <;> linarith
    all_goals rcases h 14 (by decide) (by decide) with H | H <;>
      norm_num [levL, levU] at H hlo hhi <;> linarith
  · have : k ≤ 2 := by omega
    interval_cases k
    · rcases h 15 (by decide) (by decide) with H | H <;>
        norm_num [levL, levU] at H hlo hhi <;> linarith
    · rcases h 12 (by decide) (by decide) with H | H <;>
        norm_num [levL, levU] at H hlo hhi <;> linarith
  · obtain rfl : k = 1 := by omega
    rcases h 16 (by decide) (by decide) with H | H <;>
      norm_num [levL, levU] at H hlo hhi <;> linarith
  · obtain rfl : k = 1 := by omega
    rcases h 15 (by decide) (by decide) with H | H <;>
      norm_num [levL, levU] at H hlo hhi <;> linarith
  · obtain rfl : k = 1 := by omega
    rcases h 12 (by decide) (by decide) with H | H <;>
      norm_num [levL, levU] at H hlo hhi <;> linarith

set_option maxHeartbeats 600000 in
theorem thirteen_join_short_lev6 (D : ThirteenJoinData U S P a)
    (ha : 107 / 2000 ≤ a) (hb : a ≤ 59 / 1050) :
    P (11 / 36 - 4 * a) < 1 / 18 - 91 * a / 100 := by
  by_contra! hscore
  obtain ⟨b, d, k, hd, hd', hk, hkd, htop, hlo, hhi, h⟩ :=
    shell_parameters D (m := 5) (by decide) (by linarith) (by norm_num; linarith)
  interval_cases d
  · have : k ≤ 5 := by omega
    interval_cases k
    · rcases h 17 (by decide) (by decide) with H | H <;>
        norm_num [levL, levU] at H hlo hhi <;> linarith
    · rcases h 16 (by decide) (by decide) with H | H <;>
        norm_num [levL, levU] at H hlo hhi <;> linarith
    · rcases h 15 (by decide) (by decide) with H | H <;>
        norm_num [levL, levU] at H hlo hhi <;> linarith
    · rcases h 15 (by decide) (by decide) with H | H <;>
        norm_num [levL, levU] at H hlo hhi <;> linarith
    · rcases h 14 (by decide) (by decide) with H | H <;>
        norm_num [levL, levU] at H hlo hhi <;> linarith
  · have : k ≤ 2 := by omega
    interval_cases k
    · rcases h 16 (by decide) (by decide) with H | H <;>
        norm_num [levL, levU] at H hlo hhi <;> linarith
    · rcases h 14 (by decide) (by decide) with H | H <;>
        norm_num [levL, levU] at H hlo hhi <;> linarith
  · obtain rfl : k = 1 := by omega
    rcases h 15 (by decide) (by decide) with H | H <;>
      norm_num [levL, levU] at H hlo hhi <;> linarith
  · obtain rfl : k = 1 := by omega
    rcases h 16 (by decide) (by decide) with H | H <;>
      norm_num [levL, levU] at H hlo hhi <;> linarith
  · obtain rfl : k = 1 := by omega
    rcases h 15 (by decide) (by decide) with H | H <;>
      norm_num [levL, levU] at H hlo hhi <;> linarith

end Erdos361.Reciprocal
