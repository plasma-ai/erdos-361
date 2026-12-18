module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.Exact.FourSmall
import Erdos361.Exact.FourSmallTail
import Erdos361.UpperBound.Rows.Row13.ProfileTail
import Erdos361.UpperBound.Rows.Row18.Main
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Reverse pairs above two fifths on multiples of 210 -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- At equality in the quarter bound, any pair satisfying the two
budgets carries at most half a period. A larger mass would force too
many sites between the cutoff and four ninths. -/
theorem four_small_right_pair {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s u v : ℝ} (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 210 ∣ n ∧ 0 < leastPositive (S n))
    (ha : 0 < a) (hs0 : 2 / 5 ≤ s) (hs1 : s < 4 / 9) (hmass : s / 4 ≤ P s)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hbudget : 2 * (u + v) ≤ 1 + a)
    (hcut : u + v - 3 * a / 2 ≤ s) : windowMass P a u + windowMass P a v ≤ a / 2 := by
  by_contra! hpair
  have h30 := hS.mono fun _ hn => And.intro ((by decide : 30 ∣ 210).trans hn.1) hn.2
  obtain ⟨e, b, C, F, hodd, hmiss, _, hcard, _, _, hF, htail⟩ :=
    row13_profile_pair_tail hP h30 ha hu hv hbudget hpair
  have he : 7 ≤ e := by
    obtain ⟨k, hk⟩ := hodd
    by_contra! hlt
    rcases show e = 1 ∨ e = 3 ∨ e = 5 by omega with rfl | rfl | rfl <;> exact hmiss (by decide)
  let : NeZero e := ⟨by omega⟩
  let z := (3 * s + 4 / 9) / 4
  have hz : s < z := by dsimp [z]; linarith
  have hzt : z ≤ 4 / 9 := by dsimp [z]; linarith
  have hbound := four_small_tail hP (by omega : 3 * e ≤ 7 * C.card)
    (by linarith : 0 ≤ z) (hcut.trans_lt hz) hzt hF htail
  have hcap := Row18.profile_le_right hP (hS.mono fun _ hn => hn.1)
    (by norm_num : (5 : ℝ) / 12 ≤ 4 / 9) le_rfl ha
  have hzmono := Shared.profile_monotone hP.toIsProfile hz.le
  dsimp [z] at hbound
  linarith

/-- The growth argument leaves at most three full windows and a
nonzero remainder. -/
theorem four_small_right_range {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 210 ∣ n ∧ 0 < leastPositive (S n))
    (ha : 0 < a) (hs0 : 2 / 5 < s) (hs1 : s < 5 / 12) (has : a < s / 3)
    (hmass : s / 4 ≤ P s) : s / 4 ≤ a ∧ a ≤ (3 * s - 1) / 2 := by
  have hs : 0 < s := by linarith
  have hpos : 0 < ⌈s / a⌉₊ := Nat.ceil_pos.mpr (by positivity)
  obtain ⟨K, hK⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  have hlow := Nat.le_ceil (s / a)
  have hhigh := Nat.ceil_lt_add_one (by positivity : 0 ≤ s / a)
  rw [hK, Nat.cast_succ] at hlow hhigh
  have haK := (div_le_iff₀ ha).mp hlow
  have hKa := (lt_div_iff₀ ha).mp (lt_of_add_lt_add_right hhigh)
  have hroom : ((K : ℝ) - 1) * a ≤ 3 * s - 1 := by
    by_contra! h
    have h30 := hS.mono fun _ hn => And.intro ((by decide : 30 ∣ 210).trans hn.1) hn.2
    have hcap := Row18.profile_le_right hP (hS.mono fun _ hn => hn.1)
      (by norm_num : (5 : ℝ) / 12 ≤ 4 / 9) le_rfl ha
    linarith [four_small_growth hP h30 ha hKa haK h hmass (by linarith : s < 4 / 9)]
  have h3 : (3 : ℝ) < K + (1 : ℝ) := lt_of_mul_lt_mul_right (by linarith) ha.le
  have h4 : (K : ℝ) < 4 := by
    by_contra! h
    linarith [mul_le_mul_of_nonneg_right h ha.le]
  have hk₀ : 3 < K + 1 := by exact_mod_cast h3
  have hk₁ : K < 4 := by exact_mod_cast h4
  have hk : K = 3 := by omega
  rw [hk] at hroom haK
  push_cast at hroom haK
  constructor <;> linarith

end Erdos361.Reciprocal
