module

public import Erdos361.Exact.QuarterBridgeParity
import Erdos361.UpperBound.Rows.T3.PrefixLev
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The short prefix above one eighth

When the prefix occupies at least half of its available width,
seven sums force it to fill precisely one parity.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

theorem quarter_bridge_short {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a c : ℝ} (hP : StandingProfile U S P a)
    (hm : 0 < P c) (hc : 0 ≤ c) (hw : c - a ≤ 2 * P c)
    (ht : 3 * c + 4 * a ≤ 1) (hp : 1 - 7 * a ≤ 6 * P c) :
    c - a = 2 * P c ∧ ∃ ρ : ZMod 2, ∀ k : ℕ, 2 ≤ k →
      QuarterBridgeFill U S (k * a) (k * c) (k * ρ) := by
  obtain ⟨d, j, ρ, y, b, hd, hj, hab, hbc, _, hspan, _, _, _, hfill⟩ :=
    T3.prefixLevBlock hP hc hm
  have hdj : d * j ≤ 2 := by
    by_contra! h
    have h' : (3 : ℝ) ≤ (d : ℝ) * j := by exact_mod_cast h
    linarith [mul_le_mul_of_nonneg_right h' hm.le]
  have hd2 := (Nat.le_mul_of_pos_right d hj).trans hdj
  have hj2 := (Nat.le_mul_of_pos_left j hd).trans hdj
  interval_cases d <;> interval_cases j
  · norm_num at hspan
    have hhit := hfill 7 (by decide) 1 1 (by norm_num; linarith) (by norm_num; linarith)
    obtain ⟨n, hn, hmiss⟩ := (hhit.and hP.omits).exists
    exact (hmiss (hn n (Subsingleton.elim _ _) (by simp) (by simp))).elim
  · norm_num at hspan
    have hhit := hfill 7 (by decide) 1 1 (by norm_num; linarith) (by norm_num; linarith)
    obtain ⟨n, hn, hmiss⟩ := (hhit.and hP.omits).exists
    exact (hmiss (hn n (Subsingleton.elim _ _) (by simp) (by simp))).elim
  · norm_num at hspan
    have hb : b = c := by linarith
    subst b
    refine ⟨by linarith, ρ, ?_⟩
    intro k hk lo hi hlo hhi
    apply hfill k hk lo hi
    · push_cast
      linarith
    · push_cast
      linarith
  · omega

end Erdos361.Reciprocal
