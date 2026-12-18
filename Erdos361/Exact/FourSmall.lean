module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.Exact.FourSmallPair
import Erdos361.Exact.FourSmallTail
import Erdos361.UpperBound.Rows.Row13.ProfileTail
import Erdos361.UpperBound.Rows.Row13.Row
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Positive scales in the quarter bound

The reversed pair forces at least three sevenths of the sites in any
interval immediately to the right of the cutoff. The quarter bound
at a second cutoff rules out this growth.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- The growth bound uses the divisibility by thirty and the room
for a reverse pair, with no restriction on the second cutoff. -/
theorem four_small_growth {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s t : ℝ} {K : ℕ} (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 30 ∣ n ∧ 0 < leastPositive (S n))
    (ha : 0 < a) (hKa : (K : ℝ) * a < s) (haK : s ≤ ((K : ℝ) + 1) * a)
    (hroom : 3 * s - 1 < ((K : ℝ) - 1) * a) (hmass : s / 4 ≤ P s) (ht : s < t) :
    3 * (t - s) / 7 ≤ P t - P s := by
  by_contra! h
  have hs : 0 < s := lt_of_le_of_lt (by positivity) hKa
  have hmono := Shared.profile_monotone hP.toIsProfile ht.le
  let z := (s + t - 7 * (P t - P s) / 3) / 2
  have hz : s < z := by dsimp [z]; linarith
  have hzt : z ≤ t := by dsimp [z]; linarith
  obtain ⟨u, v, hu, hv, hbudget, hcut, hpair⟩ :=
    four_small_pair hP ha hKa haK hroom hmass hz
  obtain ⟨e, b, C, F, hodd, hmiss, _, hcard, _, _, hF, htail⟩ :=
    row13_profile_pair_tail hP hS ha hu hv hbudget hpair
  have he : 7 ≤ e := by
    obtain ⟨k, hk⟩ := hodd
    by_contra! hlt
    rcases show e = 1 ∨ e = 3 ∨ e = 5 by omega with rfl | rfl | rfl <;> exact hmiss (by decide)
  let : NeZero e := ⟨by omega⟩
  have hbound := four_small_tail hP (by omega : 3 * e ≤ 7 * C.card)
    (hs.trans hz).le hcut hzt hF htail
  have hzmono := Shared.profile_monotone hP.toIsProfile hz.le
  dsimp [z] at hbound
  linarith

/-- In the open quarter range the upper bound at two fifths excludes
every positive minimum scale strictly below a third of the cutoff. -/
theorem four_small {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 30 ∣ n ∧ 0 < leastPositive (S n))
    (ha : 0 < a) (hs0 : 1 / 3 < s) (hs1 : s < 2 / 5) (has : a < s / 3)
    (hmass : s / 4 ≤ P s) : False := by
  have hs : 0 < s := by linarith
  have hpos : 0 < ⌈s / a⌉₊ := Nat.ceil_pos.mpr (by positivity)
  obtain ⟨K, hK⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  have hlow := Nat.le_ceil (s / a)
  have hhigh := Nat.ceil_lt_add_one (by positivity : 0 ≤ s / a)
  rw [hK, Nat.cast_succ] at hlow hhigh
  have haK := (div_le_iff₀ ha).mp hlow
  have hKa := (lt_div_iff₀ ha).mp (lt_of_add_lt_add_right hhigh)
  have hk : (3 : ℝ) ≤ K := by
    have hlt : (3 : ℝ) < K + (1 : ℝ) :=
      lt_of_mul_lt_mul_right (by linarith) ha.le
    have : 3 < K + 1 := by exact_mod_cast hlt
    exact_mod_cast (show 3 ≤ K by omega)
  have hroom : 3 * s - 1 < ((K : ℝ) - 1) * a := by
    linarith [mul_le_mul_of_nonneg_right hk ha.le]
  have hcap := row13_profile_le hP hS (hs0.le.trans hs1.le) le_rfl
  linarith [four_small_growth hP hS ha hKa haK hroom hmass hs1]

end Erdos361.Reciprocal
