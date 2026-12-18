module

public import Erdos361.Exact.EighthJoinData
import Erdos361.UpperBound.Rows.Row4.LargeTripleStepOneRows
import Erdos361.UpperBound.Rows.T3.PrefixLev
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Dense prefixes through one tenth at the switch -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- Density above one half gives step and parameter one.
The eleventh interval misses the target and the tenth forces
a gap in the reflected profile. -/
theorem eighth_join_four_dense {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a t : ℝ} (D : EighthJoinData U S P a)
    (hp : 0 < P t) (hw : t - a < 2 * P t) :
    (P t ≤ 1 / 11 - a ∨ 1 ≤ 11 * a + 2 * (t - a - P t)) ∧
      ∀ l u : ℝ, 1 - 10 * a - 10 * P t ≤ l → u ≤ 1 - 10 * a - 2 * (t - a - P t) →
        P u ≤ P l := by
  have hat : a ≤ t := by
    by_contra! h
    rw [Shared.profileZeroBelowScale U S P a D.hP.toIsProfile D.hP.scale _ h.le] at hp
    exact lt_irrefl _ hp
  obtain ⟨d, j, ρ, _, b, hd, hj, _, hb, _, hs, _, _, _, hfill⟩ :=
    T3.prefixLevBlock D.hP (D.ha.trans hat) hp
  have hdj : d * j ≤ 1 := by
    by_contra! h
    have hprod : (2 : ℝ) ≤ d * (j : ℝ) := by exact_mod_cast h
    linarith only [mul_le_mul_of_nonneg_right hprod hp.le, hs, hb, hw]
  have hd' := (Nat.le_mul_of_pos_right d hj).trans hdj
  have hj' := (Nat.le_mul_of_pos_left j hd).trans hdj
  obtain ⟨rfl, rfl⟩ : d = 1 ∧ j = 1 := ⟨by omega, by omega⟩
  norm_num at hs
  constructor
  · by_contra! h
    obtain ⟨n, hn, hmiss⟩ := ((hfill 11 (by decide) 1 1
      (by norm_num; linarith only [hb, h.2]) (by norm_num; linarith only [hs, h.1])).and
      D.hP.omits).exists
    exact hmiss (hn n (Subsingleton.elim _ _) (by simp) (by simp))
  intro l u hl' hu'
  have hf := hfill 10 (by decide)
  have hunit := fun L R hL hR => (hf L R hL hR).mono fun _ hn z => hn z (Subsingleton.elim _ _)
  exact Row4.profile_le_of_unitBlock D.hP hunit (by decide : 0 < 1)
    (by norm_num; linarith only [hl', hs]) (by norm_num; linarith only [hu', hb])
    (by norm_num; linarith only [D.ha, hu', hb, hs])

end Erdos361.Reciprocal
