module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.Exact.FourLargeDouble
import Erdos361.UpperBound.General.TypedRows
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.T3.PrefixLev
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The two exceptional minimum scales at eleven twenty-fourths

Reflected sums of a full interval leave gaps. At seven forty-eighths
these force a second full interval. At one sixth Freiman's bound
on the double supplies the first full interval.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}

/-- Four and five copies of the first interval force a full interval
from thirteen to sixteen in units of one forty-eighth. -/
theorem seven_end_seven (hP : StandingProfile U S P (7 / 48))
    (hm : 1 / 8 ≤ P (11 / 24)) (hd : 1 / 48 ≤ P (1 / 6)) : False := by
  have hx := leastPositive_actualPeriod hP (by norm_num)
  have hz := Shared.profileZeroBelowScale U S P _ hP.toIsProfile hP.scale _ le_rfl
  have h5 := reflectRow hP.toIsProfile hP.omits hx (by decide : 1 ≤ 5) 0
    (bot := 7 / 48) (top := 1 / 6) (b := 1 / 6) (t := 13 / 48)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 := reflectRow hP.toIsProfile hP.omits hx (by decide : 1 ≤ 4) 0
    (bot := 7 / 48) (top := 1 / 6) (b := 1 / 3) (t := 5 / 12)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 := reflectRow hP.toIsProfile hP.omits hx (by decide : 1 ≤ 2) 2
    (bot := 13 / 48) (top := 1 / 3) (b := 7 / 48) (t := 1 / 6)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num [max_def] at h5 h4 h2
  linarith [Shared.profile_sub_le hP.toIsProfile (by norm_num : (5 : ℝ) / 12 ≤ 11 / 24)]

/-- At one sixth the double of the prefix has mass at least three eighths.
The terminal interval pins the top at the cutoff and the even target
rules out difference step two. -/
private theorem seven_end_double (hP : StandingProfile U S P (1 / 6))
    (h30 : ∀ᶠ n in U, 30 ∣ n) (hm : P (11 / 24) = 1 / 8)
    (ht : P (4 / 9) ≤ 4 / 9 - 1 / 3) :
    3 / 8 ≤ P (11 / 12) - P (1 / 3) ∧
    ∃ y, IsActualPeriod U S y (11 / 24) := by
  obtain ⟨d, j, ρ, y, b, hd, hj, -, hbs, hPb, hspan, -, hy, hwidth, hblock, hfill⟩ :=
    T3.prefixLevBlock_mem hP (by norm_num : (0 : ℝ) ≤ 11 / 24) (by linarith)
  have hb : b = 11 / 24 := by
    rcases le_total b (4 / 9) with h | h
    · linarith [Shared.profile_monotone hP.toIsProfile h]
    · linarith [Shared.profile_sub_le hP.toIsProfile h]
  subst b
  refine ⟨?_, y, hblock.mono fun _ hn => (mem_prefixMembers.mp hn.1).2, hy, by norm_num⟩
  have hdj : d * j ≤ 2 := by
    by_contra! h
    have hprod : (3 : ℝ) ≤ d * (j : ℝ) := by exact_mod_cast h
    rw [hm] at hspan
    linarith
  have hd2 := (Nat.le_mul_of_pos_right d hj).trans hdj
  rcases show d = 1 ∨ d = 2 by omega with rfl | rfl
  · have hdouble := four_large_double (y := y) hP (by norm_num : (0 : ℝ) < 11 / 24)
      (by linarith) (by linarith) hwidth (by
        filter_upwards [hblock] with n hn
        exact ⟨hn.2.2.2.1, hn.1, hn.2.2.2.2, hn.2.2.1⟩)
    norm_num at hdouble
    linarith
  · have hj1 : j = 1 := by omega
    subst j
    have hhit := hfill 4 (by decide) 1 1 (by norm_num [hm]) (by norm_num [hm])
    obtain ⟨n, hn, hmiss, hnS⟩ := (hhit.and (hP.omits.and h30)).exists
    exfalso
    apply hmiss
    refine hn n ?_ (by simp) (by simp)
    rw [(ZMod.natCast_eq_zero_iff n 2).mpr ((by decide : 2 ∣ 30).trans hnS)]
    rw [(ZMod.natCast_eq_zero_iff 4 2).mpr (by decide), zero_mul]

/-- Reflection forces full intervals at one third and five twenty-fourths.
The sum of two copies of the latter with the minimum excludes the former. -/
theorem seven_end_sixth (hP : StandingProfile U S P (1 / 6))
    (h30 : ∀ᶠ n in U, 30 ∣ n) (hm : P (11 / 24) = 1 / 8)
    (ht : P (4 / 9) ≤ 4 / 9 - 1 / 3) : False := by
  obtain ⟨hd, y, hy⟩ := seven_end_double hP h30 hm ht
  have hx := leastPositive_actualPeriod hP (by norm_num)
  have hz := Shared.profileZeroBelowScale U S P _ hP.toIsProfile hP.scale _ le_rfl
  have hu := reflectedShell_minimum hP (by norm_num) 0 (t := 1 / 6) (s := 11 / 12)
    (by norm_num) (by norm_num)
  have hr := reflectedShell_minimum hP (by norm_num) 1 (t := 3 / 8) (s := 11 / 24)
    (by norm_num) (by norm_num)
  have h2 := reflectRow hP.toIsProfile hP.omits hx (by decide : 1 ≤ 2) 0
    (bot := 1 / 3) (top := 3 / 8) (b := 1 / 4) (t := 1 / 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := reflectRow hP.toIsProfile hP.omits hy (by decide : 1 ≤ 1) 1
    (bot := 1 / 3) (top := 3 / 8) (b := 1 / 6) (t := 5 / 24)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 := reflectRow hP.toIsProfile hP.omits hx (by decide : 1 ≤ 2) 1
    (bot := 5 / 24) (top := 1 / 4) (b := 1 / 3) (t := 3 / 8)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num [max_def] at hu hr h2 h1 h3
  linarith

end Erdos361.Reciprocal
