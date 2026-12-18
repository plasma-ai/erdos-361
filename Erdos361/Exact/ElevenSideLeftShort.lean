module

public import Erdos361.UpperBound.Rows.Row20.Basic
import Erdos361.UpperBound.Rows.Row20.ShortSixfold
import Erdos361.UpperBound.Rows.Row20.ShortTripledDeep
import all Erdos361.UpperBound.Rows.Row20.ShortUniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Strict reversal on the order-eleven ramp below three tenths -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Row20

/-- Take the largest number of windows with total length strictly below
half the scaled ramp. For ten windows use the stronger central charge. -/
theorem eleven_side_left_short {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (hl : 83 / 280 < s) (hu : s < 3 / 10)
    (hm : P s = (3 * s - 3 / 10) / 11) (hex : benchmark < P anchor)
    (hal : shortStart ≤ a) (har : a ≤ middleStart) : False := by
  have htrip := Joint.rampTripledGate.short U S P a hP hS hal har hex
  have ha : 0 < a := (by norm_num [shortStart] : 0 < shortStart).trans_le hal
  let Y := (3 * s - 3 / 10) / 2
  have hY : 0 < Y := by unfold Y; linarith
  have hpos : 0 < ⌈Y / a⌉₊ := Nat.ceil_pos.mpr (by positivity)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  have hlow := Nat.le_ceil (Y / a)
  have hhigh := Nat.ceil_lt_add_one (by positivity : 0 ≤ Y / a)
  rw [hk, Nat.cast_succ] at hlow hhigh
  have hnext := (div_le_iff₀ ha).mp hlow
  have hka := (lt_div_iff₀ ha).mp (lt_of_add_lt_add_right hhigh)
  unfold Y at hnext hka
  have hk₀ : 10 ≤ k := by
    have h : (10 : ℝ) < k + (1 : ℝ) := by
      apply lt_of_mul_lt_mul_right _ ha.le
      norm_num [middleStart] at har
      linarith only [hnext, hl, har]
    have hk' : 10 < k + 1 := by exact_mod_cast h
    omega
  have hbudget : 48 * s - 46 / 5 < (21 * (k : ℝ) - 22) * a := by
    rcases eq_or_lt_of_le hk₀ with rfl | hk₁
    · norm_num at hnext ⊢
      have ha' : 3 / 112 ≤ a := by linarith
      have hb := boostedEleven hP hl.le hu.le ha' har htrip
        (shortStrongSixfold U S P a hP hS (by linarith) har hex)
      norm_num [middleStart] at har
      linarith only [hb, hm, har]
    · have hk' : (11 : ℝ) ≤ k := by exact_mod_cast (show 11 ≤ k by omega)
      have h := mul_le_mul_of_nonneg_right
        (show 209 / 12 * (k + (1 : ℝ)) ≤ 21 * k - 22 by linarith) ha.le
      linarith only [h, hnext, hu]
  have hpack : 8 * s + 3 / 10 < (9 * (k : ℝ) + 11) * a := by
    norm_num [shortStart] at hal
    linarith only [hnext, hl, hal]
  let q := max (2 * (k : ℝ) / 11 * a)
    (max (s - 1 / 6 - (21 * k - 22) * a / 66)
      (s - (9 * k + 11) * a / 11))
  have hq : q < P s := by
    unfold q
    rw [hm]
    exact max_lt (by linarith only [hka])
      (max_lt (by linarith only [hbudget]) (by linarith only [hpack]))
  have hq₁ : s - 1 / 6 - (21 * k - 22) * a / 66 ≤ q :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hq₂ : s - (9 * k + 11) * a / 11 ≤ q :=
    (le_max_right _ _).trans (le_max_right _ _)
  exact hq.not_ge (shortSiteRule hP ha (by linarith) hu.le (by omega : 0 < k)
    (by linarith only [hq₁]) (by linarith only [hq₂]) (le_max_left _ _) htrip)

end Erdos361.Reciprocal
