module

public import Erdos361.Exact.FifthsBridgeCap
import all Erdos361.UpperBound.Rows.Row23.WindowRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Rounding the number of pairs with truncated tail -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- Convexity between zero and one fifteenth bounds the initial prefix. -/
private theorem fifths_bridge_short_lev {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1 / 15) :
    T7.windowLev t ≤ t / 15 := by
  have h := T7.windowLev_mix (t := 1 / 15) (u := 0) (θ := 15 * t) (by linarith) (by linarith)
  rw [show 15 * t * (1 / 15) + (1 - 15 * t) * 0 = t by ring,
    T7.windowLev_of_nonpos le_rfl] at h
  have hc : T7.windowLev (1 / 15) ≤ (1 / 15) / 15 := by
    norm_num [T7.windowLev, T7.levBound]
  linarith [mul_le_mul_of_nonneg_left hc (show 0 ≤ 15 * t by linarith)]

/-- One eighth of a window of rounding allowance keeps the prefix
below one fifteenth for both possible top endpoints. -/
theorem fifths_bridge_truncated {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (hP : StandingProfile U S P a)
    (h420 : ∀ᶠ n in U, 420 ∣ n) (hs₀ : 21 / 50 ≤ s) (hs₁ : s ≤ 71 / 168)
    (ha₀ : 17 / 2000 < a) (ha₁ : a ≤ 3 / 70) (heq : P s = (5 * s - 1) / 11)
    (hex : FifthsBridgeExclusions U S s) : False := by
  have ha : 0 < a := by linarith
  let K := ⌊(2 * s - 16 / 35) / a + 1 / 8⌋₊
  have h₁ : (K : ℝ) * a ≤ 2 * s - 16 / 35 + a / 8 := by
    have h : (K : ℝ) ≤ (2 * s - 16 / 35) / a + 1 / 8 :=
      Nat.floor_le (add_nonneg (div_nonneg (by linarith) ha.le) (by norm_num))
    rw [← sub_le_iff_le_add, le_div_iff₀ ha] at h
    linarith
  have h₂ : 2 * s - 16 / 35 < ((K : ℝ) + 1 - 1 / 8) * a := by
    rw [← div_lt_iff₀ ha, lt_sub_iff_add_lt]
    exact Nat.lt_floor_add_one _
  let τ := min s ((16 / 35 + K * a + a / 2) / 2)
  have htop : 2 * τ ≤ 16 / 35 + K * a + a / 2 := by
    linarith [show τ ≤ (16 / 35 + K * a + a / 2) / 2 from min_le_right _ _]
  have hp : 0 ≤ τ - K * a := by unfold τ; rw [sub_nonneg]; exact le_min (by linarith) (by linarith)
  have hq : τ - K * a ≤ 1 / 15 := by linarith
  have hcost := (fifths_bridge_lev hP h420 hs₀ hs₁ hex).trans (fifths_bridge_short_lev hp hq)
  have hrows := Row23.reversedPrefix_le (P := P) (τ := τ) (ρ := 1 / 2) K ha.le
    (by linarith) (by
      intro u v hu hv _ _ huv
      rw [show (1 : ℝ) / 2 * a = a / 2 by ring]
      exact fifths_bridge_cap hP h420 hs₀ hs₁ heq hex ha₀ ha₁ hu hv (by linarith))
  have hshell := Shared.profile_sub_le hP.toIsProfile (show τ ≤ s from min_le_left _ _)
  rcases min_choice s ((16 / 35 + K * a + a / 2) / 2) with h | h <;>
    change τ = _ at h <;> linarith

end Erdos361.Reciprocal
