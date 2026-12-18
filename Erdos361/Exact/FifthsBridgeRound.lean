module

public import Erdos361.Exact.FifthsBridgeRows
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Rounding the number of windows on the first ramp -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- In the short prefix only three indices of the Lev bound occur. -/
private theorem fifths_bridge_short {t : ℝ} (hl : 1 / 15 < t) (hu : t ≤ 2 / 25) :
    T7.windowLev t = (2 * t - 1 / 13) / 14 ∨
    T7.windowLev t = (2 * t - 1 / 14) / 15 ∨
    T7.windowLev t = (2 * t - 1 / 15) / 16 ∨ T7.windowLev t = t / 16 := by
  have ht : 0 < t := by linarith
  have hk : 12 ≤ ⌊1 / t⌋₊ := Nat.le_floor (by rw [le_div_iff₀ ht]; norm_num; linarith)
  have hk' : ⌊1 / t⌋₊ < 15 := (Nat.floor_lt (by positivity)).mpr (by
    rw [div_lt_iff₀ ht]; norm_num; linarith)
  have hc := max_choice (T7.levBound t 1) (t / 16)
  rw [T7.windowLev, ite_eq_left ht]
  rcases hc with h | h
  · rw [h, T7.levBound]
    interval_cases ⌊1 / t⌋₊ <;> norm_num
  exact Or.inr (Or.inr (Or.inr h))

set_option maxHeartbeats 650000 in
/-- Use the same number of windows on either side of the rounding
threshold. If the top pair exceeds its budget, trim only the excess. -/
theorem fifths_bridge_round_windows {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (hP : StandingProfile U S P a)
    (h420 : ∀ᶠ n in U, 420 ∣ n) (hs₀ : 21 / 50 ≤ s) (hs₁ : s ≤ 71 / 168)
    (ha : 0 < a) (ha₁ : a ≤ 17 / 2000) (heq : P s = (5 * s - 1) / 11)
    (hex : FifthsBridgeExclusions U S s) : False := by
  let j := ⌊(2 * s - 1 / 2) / a + 191 / 1000⌋₊
  have hj : 1 ≤ j := by
    apply Nat.le_floor
    push_cast
    rw [← sub_le_iff_le_add, le_div_iff₀ ha]
    linarith
  have h₁ : (j : ℝ) * a ≤ 2 * s - 1 / 2 + 191 / 1000 * a := by
    have h : (j : ℝ) ≤ (2 * s - 1 / 2) / a + 191 / 1000 :=
      Nat.floor_le (add_nonneg (div_nonneg (by linarith) ha.le) (by norm_num))
    rw [← sub_le_iff_le_add, le_div_iff₀ ha] at h
    linarith
  have h₂ : 2 * s - 1 / 2 < ((j : ℝ) + 1 - 191 / 1000) * a := by
    rw [← div_lt_iff₀ ha, lt_sub_iff_add_lt]
    exact Nat.lt_floor_add_one _
  have hno := hex.2.2.1
  have cost {t : ℝ} (h : 1 / 15 < t) (h' : t ≤ 2 / 25) := And.intro
    (fifths_bridge_lev (t := t) hP h420 hs₀ hs₁ hex) (fifths_bridge_short h h')
  rcases le_or_gt (2 * (2 * s - j * a)) (1 + a) with h | h
  · have hpay := fifths_bridge_unshifted j hj hP h420 hs₀ hs₁ heq hno ha
      (by linarith) (by linarith) h (by linarith)
    obtain ⟨hp, hc⟩ := cost (t := s - ((j : ℝ) + 1) * a) (by linarith) (by linarith)
    rcases hc with h | h | h | h <;> linarith
  · let τ := (1 + a + 2 * j * a) / 4
    have htrim : τ ≤ s := by unfold τ; linarith
    have hshell := (Row22.windowShell_bounds (s := s) (τ := τ) hP).2
    rw [max_eq_right (sub_nonneg.mpr htrim)] at hshell
    have hpay := fifths_bridge_staggered j hP h420 hs₀ hs₁ heq hno ha
      (by linarith) (by unfold τ; linarith) (by unfold τ; linarith) hshell
    obtain ⟨hp, hc⟩ := cost (t := τ - ((j : ℝ) + 1) * a)
      (by unfold τ; linarith) (by unfold τ; linarith)
    unfold τ at *
    rcases hc with h | h | h | h <;> linarith

end Erdos361.Reciprocal
