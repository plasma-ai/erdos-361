module

public import Erdos361.Exact.FifthsBridgePair
import all Erdos361.Exact.FifthsBridgeTruncated
import all Erdos361.UpperBound.Rows.Row23.WindowRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Truncated windows at the switch -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

theorem fifths_bridge_fixed_truncated {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U S P a)
    (hd : ∀ᶠ n in U, 4620 ∣ n) (ha₀ : 1 / 100 < a) (ha₁ : a ≤ 1 / 24)
    (heq : P (59 / 140) = 1 / 10) : False := by
  have ha : 0 < a := by linarith
  let K := ⌊(2 * (59 / 140) - 16 / 35) / a + 1 / 8⌋₊
  have h₁ : (K : ℝ) * a ≤ 2 * (59 / 140) - 16 / 35 + a / 8 := by
    have h : (K : ℝ) ≤ (2 * (59 / 140) - 16 / 35) / a + 1 / 8 :=
      Nat.floor_le (add_nonneg (div_nonneg (by linarith) ha.le) (by norm_num))
    rw [← sub_le_iff_le_add, le_div_iff₀ ha] at h
    linarith
  have h₂ : 2 * (59 / 140) - 16 / 35 < ((K : ℝ) + 1 - 1 / 8) * a := by
    rw [← div_lt_iff₀ ha, lt_sub_iff_add_lt]
    exact Nat.lt_floor_add_one _
  let τ := min (59 / 140) ((16 / 35 + K * a + a / 2) / 2)
  have htop : 2 * τ ≤ 16 / 35 + K * a + a / 2 := by
    linarith [show τ ≤ (16 / 35 + K * a + a / 2) / 2 from min_le_right _ _]
  have hp : 0 ≤ τ - K * a := by unfold τ; rw [sub_nonneg]; exact le_min (by linarith) (by linarith)
  have hq : τ - K * a ≤ 1 / 15 := by linarith
  have hcost := (fifths_bridge_fixed_lev hP hd heq).trans (fifths_bridge_short_lev hp hq)
  have hrows := Row23.reversedPrefix_le (P := P) (τ := τ) (ρ := 1 / 2) K ha.le
    (by linarith) (by
      intro u v hu hv _ _ huv
      rw [show (1 : ℝ) / 2 * a = a / 2 by ring]
      exact fifths_bridge_fixed_short hP hd heq ha₀ ha₁ hu hv (by linarith))
  have hshell := Shared.profile_sub_le hP.toIsProfile (show τ ≤ (59 / 140) from min_le_left _ _)
  rcases min_choice (59 / 140) ((16 / 35 + K * a + a / 2) / 2) with h | h <;>
    change τ = _ at h <;> linarith

end Erdos361.Reciprocal
