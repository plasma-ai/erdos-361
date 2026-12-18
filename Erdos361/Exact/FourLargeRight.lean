module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.Exact.FourLargeDense
import Erdos361.Exact.FourLargeDouble
import Erdos361.Exact.FourLargePeriod
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.Row18.Main
import Erdos361.UpperBound.Rows.T3.PrefixLev
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Large minima above two fifths

Up to three eighths of the cutoff the period twice the minimum
carries all the mass. At larger scales two translated Lev types
hit the target and the remaining type forces a large double.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- The quarter bound cannot be attained above two fifths and below
five twelfths at a minimum of at least one third of the cutoff. -/
theorem four_large_right {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 210 ∣ n ∧ 0 < leastPositive (S n)) (h4 : ∀ᶠ n in U, ¬ 4 ∣ n)
    (hs0 : 2 / 5 < s) (hs1 : s < 5 / 12) (has : s / 3 ≤ a) (hmass : s / 4 ≤ P s) :
    False := by
  rcases lt_or_ge a (3 * s / 8) with ha | ha
  · have hx := leastPositive_actualPeriod hP (by linarith)
    have hy : IsActualPeriod U S (fun n => 2 * leastPositive (S n)) (2 * a) := by
      refine ⟨hx.mem.mono fun n hn => ?_, ?_, by linarith⟩
      · rw [two_mul]
        exact (S n).add_mem hn hn
      · simpa only [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc] using hx.tendsto.const_mul 2
    have h30 := hS.mono fun _ hn => (by decide : 30 ∣ 210).trans hn.1
    exact four_large_period hP (h30.and h4) has hmass hy (by linarith) (by linarith) (by linarith)
  have hm : 0 < P s := by linarith
  obtain ⟨d, j, ρ, y, b, hd, hj, hab, hbs, hPb, hspan, hw, -, hwidth, hblock, hfill⟩ :=
    T3.prefixLevBlock_mem hP (by linarith) hm
  have hb : b = s := by
    let t := max b (2 / 5)
    have hbt : b ≤ t := le_max_left _ _
    have ht : 2 / 5 ≤ t := le_max_right _ _
    have ht' : t ≤ s := max_le hbs hs0.le
    have hcap := (Row18.scaled_all ht (by linarith)).profile_le hP hS (by linarith) (hab.trans hbt)
    have hmono := Shared.profile_monotone hP.toIsProfile hbt
    have hle : s ≤ t := by linarith
    exact le_antisymm hbs ((le_max_iff.mp hle).resolve_right hs0.not_ge)
  subst b
  have hcap := (Row18.scaled_all hs0.le (by linarith)).profile_le hP hS (by linarith) hab
  have hdj : d * j ≤ 2 := by
    by_contra! h
    have hprod : (3 : ℝ) ≤ d * (j : ℝ) := by exact_mod_cast h
    linarith [mul_le_mul_of_nonneg_right hprod hm.le]
  have hd2 := (Nat.le_mul_of_pos_right d hj).trans hdj
  have hj2 := (Nat.le_mul_of_pos_left j hd).trans hdj
  interval_cases d <;> interval_cases j
  · norm_num at hspan hw
    have hhit := hfill 3 (by decide) 1 1 (by norm_num; linarith) (by norm_num; linarith)
    obtain ⟨n, hn, hmiss⟩ := (hhit.and hP.omits).exists
    exact hmiss (hn n (Subsingleton.elim _ _) (by simp) (by simp))
  · norm_num at hspan
    have hdouble := four_large_double (y := y) hP (by linarith : 0 < s) hm hspan hwidth (by
      filter_upwards [hblock] with n hn
      exact ⟨hn.2.2.2.1, hn.1, hn.2.2.2.2, hn.2.2.1⟩)
    have h3 := hS.mono fun _ hn => (by decide : 3 ∣ 210).trans hn.1
    exact four_large_dense hP h3 hs0 hs1 ha (by linarith) hmass (by linarith)
  · norm_num at hspan
    have hhit := hfill 4 (by decide) 1 1 (by norm_num; linarith) (by norm_num; linarith)
    obtain ⟨n, hn, hmiss, hnS⟩ := (hhit.and (hP.omits.and hS)).exists
    apply hmiss
    refine hn n ?_ (by simp) (by simp)
    rw [(ZMod.natCast_eq_zero_iff n 2).mpr ((by decide : 2 ∣ 210).trans hnS.1)]
    rw [(ZMod.natCast_eq_zero_iff 4 2).mpr (by decide), zero_mul]
  · omega

end Erdos361.Reciprocal
