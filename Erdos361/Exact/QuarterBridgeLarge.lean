module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.Exact.FourLargeDouble
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.Row18.Main
import Erdos361.UpperBound.Rows.Row18.TerminalGap
import Erdos361.UpperBound.Rows.T3.PrefixLev
import Erdos361.UpperBound.Rows.T3.ReverseWindows
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Excluding minima at least three eighths of the cutoff

The mixed triple forces a minimum of at least two fifths of the
cutoff. Reflection of the double forces equality there. Reflecting
once more in the largest term of the shorter prefix forces its span
below twice its mass, so five terms reach the target.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

private theorem quarter_bridge_donor (hP : StandingProfile U S P a)
    (hs0 : 5 / 12 ≤ s) (hs1 : s < 4 / 9) (he : a = 2 * s / 5)
    (hq : P (s - a) = s / 10) (hfull : 1 / 2 - s ≤ P s - P (2 * a)) : False := by
  have hm : 0 < P (s - a) := by linarith
  obtain ⟨d, j, ρ, y, b, hd, hj, hab, hbs, _, hspan, _, hy, _, hblock, hfill⟩ :=
    T3.prefixLevBlock_mem hP (by linarith) hm
  have hyS : ∀ᶠ n in U, y n ∈ S n := hblock.mono fun _ h => (mem_prefixMembers.mp h.1).2
  let T := 1 - a - s
  have ht : T ≤ s := by unfold T; linarith
  have ht' : 2 * a ≤ T := by unfold T; linarith
  have hupper := T3.profile_sub_le_of_reflect (j := 1) hP (by linarith) ht
    (by unfold T; norm_num)
  have hlower := T3.shell_le_of_reflect_mem (s := T) (δ := T - 2 * a)
    hP hyS hy (by linarith) (by linarith)
  rw [sub_sub_cancel] at hlower
  have hb : b ≤ 2 * a + 2 * s - 1 := by
    unfold T at *
    rcases le_max_iff.mp hlower with h | h <;> linarith
  have hdj : d * j < 2 := by
    by_contra! h
    have h' : (2 : ℝ) ≤ (d : ℝ) * j := by exact_mod_cast h
    linarith [mul_le_mul_of_nonneg_right h' hm.le]
  have hd1 : d ≤ 1 := (Nat.le_mul_of_pos_right d hj).trans (by omega)
  have hj1 : j ≤ 1 := (Nat.le_mul_of_pos_left j hd).trans (by omega)
  interval_cases d
  interval_cases j
  norm_num at hspan
  have hhit := hfill 5 (by decide) 1 1 (by norm_num; linarith) (by norm_num; linarith)
  obtain ⟨n, hn, hmiss⟩ := (hhit.and hP.omits).exists
  exact hmiss (hn n (Subsingleton.elim _ _) (by simp) (by simp))

private theorem quarter_bridge_double (hP : StandingProfile U S P a)
    (hs0 : 5 / 12 ≤ s) (hs1 : s < 4 / 9) (ha : 2 * s / 5 ≤ a)
    (hq : a = 2 * s / 5 → P (s - a) = s / 10) (ha' : 2 * a ≤ s)
    (hm : s / 4 ≤ P s) (hd : 3 * P s ≤ P (2 * s) - P (2 * a)) : False := by
  have hzero := profileZeroBelowScale U S P a hP.toIsProfile hP.scale a le_rfl
  have hu := reflectedShell_minimum hP (by linarith) 0 (show 0 ≤ a by linarith)
    (show a ≤ 2 * s by linarith)
  have ho := reflectedShell_minimum hP (by linarith) 1 (show 0 ≤ 2 * a by linarith) ha'
  simp only [Nat.cast_zero, zero_mul, sub_zero, Nat.cast_one, one_mul] at hu ho
  have hupper : P (2 * s) ≤ 2 * s - 1 / 2 := by
    rcases le_max_iff.mp hu with h | h <;> linarith
  have he : a = 2 * s / 5 := by
    rcases le_max_iff.mp ho with h | h <;> linarith
  exact quarter_bridge_donor hP hs0 hs1 he (hq he) (by linarith)

theorem quarter_bridge_large (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 210 ∣ n ∧ 0 < leastPositive (S n))
    (hs0 : 5 / 12 ≤ s) (hs1 : s < 4 / 9) (hmass : s / 4 ≤ P s) : a < 3 * s / 8 := by
  by_contra! has
  have hgap (h : a ≤ 2 * s / 5) : 2 * s / 5 ≤ a ∧ P (s - a) = s / 10 := by
    have ha : 0 < a := by linarith
    have hp := Row18.four_mul_profile_le (c := s - a) hP
      (hS.mono fun _ hn => (by decide : 6 ∣ 210).trans hn.1) ha (by linarith)
      (by linarith) (by linarith)
    have hmix := Row18.mixedTriple_le (t := s) hP (hS.mono fun _ hn => hn.1) ha
      (by linarith) (by linarith) (by linarith)
    have h0 : P (s - a - a) = 0 :=
      profileZeroBelowScale U S P a hP.toIsProfile hP.scale _ (by linarith)
    unfold windowMass at hmix
    rw [h0] at hmix
    rcases max_cases 0 (5 * s - 1 - 7 * a) with ⟨h', -⟩ | ⟨h', -⟩ <;>
      rw [h'] at hmix <;> constructor <;> linarith
  have ha := (le_total a (2 * s / 5)).elim (fun h => (hgap h).1) id
  have hq (h : a = 2 * s / 5) := (hgap h.le).2
  have hlow : 2 / 5 < s := by linarith
  have hm : 0 < P s := by linarith
  obtain ⟨d, j, ρ, y, b, hd, hj, hab, hbs, hPb, hspan, hw, -, hwidth, hblock, hfill⟩ :=
    T3.prefixLevBlock_mem hP (by linarith) hm
  have hb : b = s := by
    let t := max b (2 / 5)
    have hbt : b ≤ t := le_max_left _ _
    have ht : 2 / 5 ≤ t := le_max_right _ _
    have ht' : t ≤ s := max_le hbs hlow.le
    have hcap := (Row18.scaled_all ht (by linarith)).profile_le hP hS (by linarith) (hab.trans hbt)
    have hmono := Shared.profile_monotone hP.toIsProfile hbt
    have hle : s ≤ t := by linarith
    exact le_antisymm hbs ((le_max_iff.mp hle).resolve_right hlow.not_ge)
  subst b
  have hcap := (Row18.scaled_all hlow.le (by linarith)).profile_le hP hS (by linarith) hab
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
    exact quarter_bridge_double hP hs0 hs1 ha hq (by linarith) hmass hdouble
  · norm_num at hspan
    have hhit := hfill 4 (by decide) 1 1 (by norm_num; linarith) (by norm_num; linarith)
    obtain ⟨n, hn, hmiss, hnS⟩ := (hhit.and (hP.omits.and hS)).exists
    apply hmiss
    refine hn n ?_ (by simp) (by simp)
    rw [(ZMod.natCast_eq_zero_iff n 2).mpr ((by decide : 2 ∣ 210).trans hnS.1)]
    rw [(ZMod.natCast_eq_zero_iff 4 2).mpr (by decide), zero_mul]
  · omega

end Erdos361.Reciprocal
