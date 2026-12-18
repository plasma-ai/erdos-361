module

public import Erdos361.Exact.FinalLargePrefix
public import Erdos361.Exact.FinalLargeWindows
import Erdos361.UpperBound.Anchors.A5.Prefix
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.T3.PrefixLev
import Erdos361.UpperBound.Rows.T3.ReverseWindows
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The interval alternative at the second switch

For a minimum at least one seventh, equality forces the minimum to be
one third. In the only remaining Lev case the double of the prefix has
mass at least three times the prefix mass. Reflect the resulting excess
in the shell between twice the minimum and the top of the prefix.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

private theorem final_large_reflections (hP : StandingProfile U S P a)
    (h420 : ∀ᶠ n : ℕ in U, 420 ∣ n) (ha : 11 / 63 ≤ a) (hm : P (37 / 84) = 3 / 28)
    {b : ℝ} (hab : a ≤ b) (hb : b ≤ 37 / 84) (hpb : P b = 3 / 28)
    (hdouble : 3 * (3 / 28) ≤ P (2 * b) - P (2 * a)) : False := by
  have ha₀ : 0 < a := by linarith
  have hzero := profileZeroBelowScale U S P a hP.toIsProfile hP.scale a le_rfl
  have hsum := reflectedShell_minimum hP ha₀ 0 ha₀.le (show a ≤ 2 * b by linarith)
  simp only [Nat.cast_zero, zero_mul, sub_zero, hzero] at hsum
  have hpos : 2 * a ≤ b := by
    by_contra! h
    have hin := profile_monotone hP.toIsProfile h.le
    rcases le_max_iff.mp hsum with h | h <;> linarith
  have hwidth := profile_sub_le hP.toIsProfile hpos
  have htop : P (2 * b) ≤ 2 * b - 1 / 2 := by
    rcases le_max_iff.mp hsum with h | h <;> linarith
  have hover := reflectedShell_minimum hP ha₀ 1 (by linarith) hpos
  simp only [Nat.cast_one, one_mul] at hover
  have ha' : a ≤ 19 / 105 := by
    rcases le_max_iff.mp hover with h | h <;> linarith
  obtain ⟨_, y, β, hβ₁, hβ₂, hy, hyS⟩ :=
    final_large_donor hP h420 (by linarith) ha' hm.ge
  -- Above T, the reflection in n minus the least positive member is symmetric.
  set T := 1 - a - b with hT
  have hlow : 2 * a ≤ T := by linarith
  have hhigh : T ≤ b := by linarith
  have hupper := T3.profile_sub_le_of_reflect (j := 1) hP
    (by linarith) hhigh (by norm_num; linarith)
  -- Below T, reflect in n minus the actual maximum of the shorter prefix.
  have hlower := T3.shell_le_of_reflect_mem (s := T) (δ := T - 2 * a)
    hP hyS hy (by linarith) (by linarith)
  rw [sub_sub_cancel] at hlower
  rcases le_max_iff.mp hlower with h | h <;> linarith

/-- At a minimum strictly below one third, the whole prefix has too
little mass to attain the switch bound. -/
theorem final_large_strict (hP : StandingProfile U S P a)
    (h420 : ∀ᶠ n : ℕ in U, 420 ∣ n) (ha₁ : 1 / 7 ≤ a) (ha₂ : a < 1 / 3) :
    P (37 / 84) < 3 / 28 := by
  rcases le_or_gt a (17 / 100) with ha | ha
  · exact final_large_windows hP h420 ha₁ ha
  by_contra! hm
  have heq := le_antisymm (A5.profile_le_upper hP h420 ha₁) hm
  have ha' : 11 / 63 ≤ a := by
    rcases le_or_gt a (19 / 105) with h | h
    · exact (final_large_donor hP h420 ha.le h hm).1
    · linarith
  have hp : 0 < P (37 / 84) := by linarith
  obtain ⟨d, j, ρ, y, b, hd, hj, hab, hb, hpb, hlo, hhi, hy, hw, hblock, hfill⟩ :=
    T3.prefixLevBlock_mem hP (by norm_num) hp
  have hdj : d * j ≤ 2 := by
    by_contra! h
    have h' : (3 : ℝ) ≤ (d : ℝ) * j := by exact_mod_cast h
    linarith [mul_le_mul_of_nonneg_right h' hp.le]
  have hd₂ := (Nat.le_mul_of_pos_right d hj).trans hdj
  have hj₂ := (Nat.le_mul_of_pos_left j hd).trans hdj
  have hmiss (k : ℕ) (hk : 2 * j ≤ k) (hr : ∀ᶠ n : ℕ in U, (n : ZMod d) = k * ρ) :=
    T3.word_le (m := fun _ => 0) (M := 0) hP (hfill k hk)
      (hr.mono fun n hn => ⟨(S n).zero_mem, by simpa using hn⟩)
      (by simp) (by norm_num)
  interval_cases d <;> interval_cases j
  · -- For parameter one the third and fourth intervals require too much span.
    have hres (k : ℕ) : ∀ᶠ n : ℕ in U, (n : ZMod 1) = k * ρ :=
      Eventually.of_forall fun _ => Subsingleton.elim _ _
    have h₃ := hmiss 3 (by decide) (hres 3)
    have h₄ := hmiss 4 (by decide) (hres 4)
    norm_num at hlo hhi h₃ h₄
    rcases h₃ with h | h <;> rcases h₄ with h' | h' <;> linarith
  · -- For parameter two the double fills at least three times the original mass.
    have hfr := final_large_double hP hp hy hw (by
      filter_upwards [hblock] with n hn
      exact ⟨hn.2.2.2.1, hn.1, hn.2.2.2.2, hn.2.2.1⟩)
    norm_num at hlo
    rw [min_eq_right (by linarith)] at hfr
    exact final_large_reflections hP h420 ha' heq hab hb (hpb.trans heq) (by linarith)
  · -- At step two the fourth interval contains the even target.
    have h₄ := hmiss 4 (by decide) (h420.mono fun n hn => by
      rw [(ZMod.natCast_eq_zero_iff n 2).mpr ((by decide : 2 ∣ 420).trans hn)]
      rw [(ZMod.natCast_eq_zero_iff 4 2).mpr (by decide), zero_mul])
    norm_num at hlo h₄
    rcases h₄ with h | h <;> linarith
  · omega

/-- For multiples of 420, competitive mass at the second switch and
minimum at least one seventh force the full interval above one third. -/
theorem final_large (hP : StandingProfile U S P a)
    (h420 : ∀ᶠ n : ℕ in U, 420 ∣ n) (ha : 1 / 7 ≤ a) (hm : 3 / 28 ≤ P (37 / 84)) :
    a = 1 / 3 ∧ P (1 / 3) = 0 ∧ P (37 / 84) = 3 / 28 := by
  have hlo := le_of_not_gt fun h => (final_large_strict hP h420 ha h).not_ge hm
  have hz := profileZeroBelowScale U S P a hP.toIsProfile hP.scale
  have htop : a ≤ 37 / 84 := by
    by_contra! h
    linarith [hz _ h.le]
  have hsite := profile_sub_le hP.toIsProfile htop
  rw [hz a le_rfl] at hsite
  exact ⟨by linarith, hz _ hlo, by linarith⟩

end Erdos361.Reciprocal
