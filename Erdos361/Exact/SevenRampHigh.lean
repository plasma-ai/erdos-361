module

public import Erdos361.Exact.SevenRampData
public import Erdos361.Exact.SevenRampRegions
import Erdos361.Exact.FourLargeDouble
import Erdos361.UpperBound.Rows.Row14.Main
import Erdos361.UpperBound.Rows.T3.PrefixLev
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Large minimum scales on the order-seven ramp

The translated triple and fourfold intervals exclude two Lev types.
In the remaining type, reflect the union and the overlap of the
prefix and its double separately.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

/-- The overlap lies between twice the minimum and the cutoff.
Use both the width and reflection about half the remaining target. -/
private theorem seven_ramp_overlap (hP : StandingProfile U S P a) (ha : 0 < a)
    (has : 2 * a ≤ s) (hd : 3 * P s ≤ P (2 * s) - P (2 * a)) :
    4 * P s ≤ max (2 * s - 1 / 2) (1 / 2 - a) +
      min (s - 2 * a) (max (1 - 5 * a) (2 * s + a - 1) / 2) := by
  have hz := Shared.profileZeroBelowScale U S P a hP.toIsProfile hP.scale a le_rfl
  have hr := reflectedShell_minimum hP ha 0 ha.le (show a ≤ 2 * s by linarith)
  simp only [Nat.cast_zero, zero_mul, sub_zero] at hr
  rw [max_comm] at hr
  have hov := reflectedShell_minimum hP ha 1 (by linarith) has
  simp only [Nat.cast_one, one_mul] at hov
  have hle : P s - P (2 * a) ≤ min (s - 2 * a) (max (1 - 5 * a) (2 * s + a - 1) / 2) := by
    refine le_min (Shared.profile_sub_le hP.toIsProfile has) ?_
    rcases le_max_iff.mp hov with h | h
    · linarith [le_max_left (1 - 5 * a) (2 * s + a - 1)]
    · linarith [le_max_right (1 - 5 * a) (2 * s + a - 1)]
  linarith

/-- Large minima contradict the two reflection bounds on the ramp. -/
theorem seven_ramp_high (D : SevenRampData U S P a s) (h : RampHigh s a) : False := by
  obtain ⟨hP, hS, ha, -, hs0, hs1, hm, -⟩ := D
  obtain ⟨hmin, hstrict⟩ := h
  unfold rampMass at hmin hstrict
  have hp : 0 < P s := by linarith
  obtain ⟨d, j, ρ, y, b, hd, hj, hab, hbs, hPb, hspan, hw, -, hwidth, hblock, hfill⟩ :=
    T3.prefixLevBlock_mem hP (by linarith) hp
  have hb : b = s := by
    let t := max b (2 / 5)
    have hbt : b ≤ t := le_max_left _ _
    have ht : 2 / 5 ≤ t := le_max_right _ _
    have ht' : t ≤ s := max_le hbs hs0.le
    have hcap := (Row14.scaled_all ht (ht'.trans hs1.le)).profile_le hP hS ha.le (hab.trans hbt)
    have hmono := Shared.profile_monotone hP.toIsProfile hbt
    have hle : s ≤ t := by linarith
    exact le_antisymm hbs ((le_max_iff.mp hle).resolve_right hs0.not_ge)
  subst b
  have hdj : d * j ≤ 2 := by
    by_contra! h
    have hprod : (3 : ℝ) ≤ d * (j : ℝ) := by exact_mod_cast h
    linarith [mul_le_mul_of_nonneg_right hprod hp.le]
  have hd2 := (Nat.le_mul_of_pos_right d hj).trans hdj
  have hj2 := (Nat.le_mul_of_pos_left j hd).trans hdj
  interval_cases d <;> interval_cases j
  · norm_num at hspan hw
    have hhit := hfill 3 (by decide) 1 1 (by norm_num; linarith) (by norm_num; linarith)
    obtain ⟨n, hn, hmiss⟩ := (hhit.and hP.omits).exists
    exact hmiss (hn n (Subsingleton.elim _ _) (by simp) (by simp))
  · norm_num at hspan
    have hdouble := four_large_double (y := y) hP (by linarith : 0 < s) hp hspan hwidth (by
      filter_upwards [hblock] with n hn
      exact ⟨hn.2.2.2.1, hn.1, hn.2.2.2.2, hn.2.2.1⟩)
    linarith [seven_ramp_overlap hP ha (by linarith) hdouble]
  · norm_num at hspan
    have hhit := hfill 4 (by decide) 1 1 (by norm_num; linarith) (by norm_num; linarith)
    obtain ⟨n, hn, hmiss, hnS⟩ := (hhit.and (hP.omits.and hS)).exists
    apply hmiss
    refine hn n ?_ (by simp) (by simp)
    rw [(ZMod.natCast_eq_zero_iff n 2).mpr ((by decide : 2 ∣ 30).trans hnS.1)]
    rw [(ZMod.natCast_eq_zero_iff 4 2).mpr (by decide), zero_mul]
  · omega

end Erdos361.Reciprocal
