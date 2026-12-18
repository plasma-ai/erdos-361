module

public import Erdos361.UpperBound.Shared.Basic
import all Erdos361.Exact.FourLargeDense
import Erdos361.Exact.FourLargeDouble
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.Row13.Row
import Erdos361.UpperBound.Rows.T3.PrefixLev
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Large minimum scales at two fifths

The triple interval forces the span to be at least twice the mass,
including when the minimum is one fifth. Doubling and reflection
then force the full interval from one sixth to one fifth.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- The double uses the entire available mass above one fifth.
The dense interval below one fifth cannot straddle one sixth. -/
private theorem fifths_large_dense {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U S P a) (h3 : ∀ᶠ n in U, 3 ∣ n)
    (ha : 3 / 20 ≤ a) (ha' : a ≤ 1 / 5) (hm : P (2 / 5) = 1 / 10)
    (hd : 3 * P (2 / 5) ≤ P (2 * (2 / 5)) - P (2 * a)) :
    P (1 / 5) - P (1 / 6) = 1 / 30 := by
  have hr := reflectedShell_minimum hP (by linarith) 2 (show 0 ≤ 2 * a by linarith)
    (show 2 * a ≤ 2 / 5 by linarith)
  have hp : 1 / 5 - a ≤ P (2 * a) := by
    simp only [Nat.cast_ofNat] at hr
    rcases le_max_iff.mp hr with h | h <;> linarith
  have hw := Shared.profile_sub_le hP.toIsProfile (show 2 * a ≤ 2 / 5 by linarith)
  have ht := reflectedShell_minimum hP (by linarith) 0 (by norm_num : (0 : ℝ) ≤ 1 / 5)
    (by norm_num : (1 : ℝ) / 5 ≤ 2 * (2 / 5))
  have hzero := Shared.profileZeroBelowScale U S P a hP.toIsProfile hP.scale a le_rfl
  have hfirst := Shared.profile_sub_le hP.toIsProfile ha'
  have hle : P (2 * a) ≤ P (1 / 5) := by
    norm_num at ht hd
    linarith
  have hfull := hp.trans hle
  have he : a = 1 / 6 := by
    rcases lt_or_eq_of_le (show a ≤ 1 / 6 by linarith) with h | h
    · exact (four_sixth hP h3 h (by norm_num : (1 : ℝ) / 6 < 1 / 5) hfull).elim
    · exact h
  rw [← he]
  linarith

/-- A competitive profile with minimum at least three twentieths
fills the first band. -/
theorem fifths_large {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 30 ∣ n ∧ 0 < leastPositive (S n))
    (ha : 3 / 20 ≤ a) (hm : P (2 / 5) = 1 / 10) :
    P (1 / 5) - P (1 / 6) = 1 / 30 := by
  have hp : 0 < P (2 / 5) := by linarith
  obtain ⟨d, j, ρ, y, b, hd, hj, -, hbs, hPb, hspan, -, -, hwidth, hblock, hfill⟩ :=
    T3.prefixLevBlock_mem hP (by norm_num) hp
  have hb : b = 2 / 5 := by
    let t := max b (1 / 3)
    have hbt : b ≤ t := le_max_left _ _
    have ht : 1 / 3 ≤ t := le_max_right _ _
    have ht' : t ≤ 2 / 5 := max_le hbs (by norm_num)
    have hcap := row13_profile_le hP hS ht ht'
    have hmono := Shared.profile_monotone hP.toIsProfile hbt
    have hle : 2 / 5 ≤ t := by linarith
    exact le_antisymm hbs ((le_max_iff.mp hle).resolve_right (by norm_num))
  subst b
  have hdj : d * j ≤ 2 := by
    by_contra! h
    have hprod : (3 : ℝ) ≤ d * (j : ℝ) := by exact_mod_cast h
    linarith [mul_le_mul_of_nonneg_right hprod hp.le]
  have hd2 := (Nat.le_mul_of_pos_right d hj).trans hdj
  have hj2 := (Nat.le_mul_of_pos_left j hd).trans hdj
  have hd1 : d = 1 := by
    by_contra h
    obtain rfl : d = 2 := by omega
    obtain rfl : j = 1 := by omega
    norm_num at hspan
    have hhit := hfill 4 (by decide) 1 1 (by norm_num; linarith) (by norm_num; linarith)
    obtain ⟨n, hn, hmiss, hnS⟩ := (hhit.and (hP.omits.and hS)).exists
    apply hmiss
    refine hn n ?_ (by simp) (by simp)
    rw [(ZMod.natCast_eq_zero_iff n 2).mpr ((by decide : 2 ∣ 30).trans hnS.1)]
    rw [(ZMod.natCast_eq_zero_iff 4 2).mpr (by decide), zero_mul]
  subst d
  have hmin : a ≤ 1 / 5 := by
    interval_cases j
    · norm_num at hspan
      by_contra! h
      have hhit := hfill 3 (by decide) 1 1 (by norm_num; linarith) (by norm_num; linarith)
      obtain ⟨n, hn, hmiss⟩ := (hhit.and hP.omits).exists
      exact hmiss (hn n (Subsingleton.elim _ _) (by simp) (by simp))
    · norm_num at hspan
      linarith
  have h3 := hS.mono fun _ hn => (by decide : 3 ∣ 30).trans hn.1
  apply fifths_large_dense hP h3 ha hmin hm
  apply four_large_double (y := y) hP (by norm_num) hp (by linarith) hwidth
  filter_upwards [hblock] with n hn
  exact ⟨hn.2.2.2.1, hn.1, hn.2.2.2.2, hn.2.2.1⟩

end Erdos361.Reciprocal
