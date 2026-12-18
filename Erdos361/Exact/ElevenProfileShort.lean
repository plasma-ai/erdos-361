module

public import Erdos361.UpperBound.Rows.Row20.Basic
import Erdos361.UpperBound.Rows.Row20.ShortFixed
import Erdos361.UpperBound.Rows.Row20.ShortTripledDeep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Strict reversal at three tenths for the short minimum scales -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Row20

/-- Use one fewer window when the cutoff is a whole number of
periods. This keeps all three budgets strictly below the ramp. -/
theorem eleven_profile_short {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (hm : 3 / 55 ≤ P (3 / 10)) (hex : benchmark < P anchor)
    (hal : shortStart ≤ a) (har : a ≤ middleStart) : False := by
  have ha : 0 < a := (by norm_num [shortStart] : 0 < shortStart).trans_le hal
  have hpos : 0 < ⌈(3 / 10 : ℝ) / a⌉₊ := Nat.ceil_pos.mpr (by positivity)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  have hlow := Nat.le_ceil ((3 / 10 : ℝ) / a)
  have hhigh := Nat.ceil_lt_add_one (by positivity : 0 ≤ (3 / 10 : ℝ) / a)
  rw [hk, Nat.cast_succ] at hlow hhigh
  have hl := (div_le_iff₀ ha).mp hlow
  have hu := (lt_div_iff₀ ha).mp (lt_of_add_lt_add_right hhigh)
  have hk₀ : 11 ≤ (k : ℝ) := by
    have h : (11 : ℝ) < k + (1 : ℝ) := by
      apply lt_of_mul_lt_mul_right _ ha.le
      norm_num [middleStart] at har
      linarith only [hl, har]
    have hk' : 11 < k + 1 := by exact_mod_cast h
    exact_mod_cast (show 11 ≤ k by omega)
  have hbudget : 26 / 5 < (21 * (k : ℝ) - 22) * a := by
    have h := mul_le_mul_of_nonneg_right
      (show 209 / 12 * (k + (1 : ℝ)) ≤ 21 * k - 22 by linarith) ha.le
    linarith only [h, hl]
  have hpack : 27 / 10 < (9 * (k : ℝ) + 11) * a := by linarith only [ha, hl]
  let q := max (2 * (k : ℝ) / 11 * a)
    (max (3 / 10 - 1 / 6 - (21 * k - 22) * a / 66)
      (3 / 10 - (9 * k + 11) * a / 11))
  have hq : q < 3 / 55 := by
    unfold q
    exact max_lt (by linarith only [hu])
      (max_lt (by linarith only [hbudget]) (by linarith only [hpack]))
  have hkl : 0 < k := by exact_mod_cast (show (0 : ℝ) < k by linarith)
  have hq₁ : 3 / 10 - 1 / 6 - (21 * k - 22) * a / 66 ≤ q :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hq₂ : 3 / 10 - (9 * k + 11) * a / 11 ≤ q :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hb : P (3 / 10) ≤ q := shortSiteRule hP ha (by norm_num) le_rfl hkl
    (by linarith only [hq₁]) (by linarith only [hq₂]) (le_max_left _ _)
    (Joint.rampTripledGate.short U S P a hP hS hal har hex)
  exact hq.not_ge (hm.trans hb)

end Erdos361.Reciprocal
