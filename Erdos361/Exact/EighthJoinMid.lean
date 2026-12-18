module

public import Erdos361.Exact.EighthJoinData
import Erdos361.Exact.EighthJoinMidArithmetic
import Erdos361.Exact.EighthJoinMidDonor
import Erdos361.Exact.EighthJoinMidOne
import Erdos361.Exact.EighthJoinMidThree
import Erdos361.Exact.EighthJoinMidTriple
import Erdos361.UpperBound.Rows.T3.PrefixLev
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Medium minimum scales at 23/60

The rank bound for the mixed triple forces a positive short prefix.
The translated Lev intervals allow five possible types. The only
surviving type has step and parameter one, with the eighth interval
ending at the target.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

open Shared

/-- Between one ninth and 18/145, the first band of order eight
must be full. -/
theorem eighth_join_mid {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (D : EighthJoinData U S P a)
    (hl : 1 / 9 ≤ a) (hu : a ≤ 18 / 145) (hc : LongThirdCap U S P) :
    P (1 / 8) - P (1 / 9) = 1 / 72 := by
  have ht := eighth_join_mid_triple D hl hu hc
  have hcap := hc (leastPositive_actualPeriod D.hP (by linarith))
  have hmass := D.hm
  generalize hs : (23 / 60 : ℝ) = s at ht hmass
  have hm : windowMass P a s + windowMass P a (s - a) + P (s - 2 * a) = 1 / 12 := by
    unfold windowMass
    rw [show s - a - a = s - 2 * a by linarith]
    linarith only [hmass]
  have hpair : windowMass P a (s - a) ≤ a / 4 := by
    have h := hcap (s - a) (s - a) (by linarith) (by linarith) (by linarith)
    linarith only [h]
  have hlow : 1 / 12 - 5 / 8 * a ≤ P (s - 2 * a) := by linarith
  have hp : 0 < P (s - 2 * a) := by linarith
  obtain ⟨d, j, ρ, y, b, hd, hj, _, hb, he, hw, hw', hy, hspan, hev, hfill⟩ :=
    T3.prefixLevBlock_mem D.hP (by linarith) hp
  have hdj : d * j ≤ 3 := by
    by_contra! h
    have hprod : (4 : ℝ) ≤ d * (j : ℝ) := by exact_mod_cast h
    linarith [mul_le_mul_of_nonneg_right hprod hp.le]
  have hd' := (Nat.le_mul_of_pos_right d hj).trans hdj
  have hj' := (Nat.le_mul_of_pos_left j hd).trans hdj
  have h₈ (hρ : (8 : ℕ) * ρ = 0) :
      1 ≤ 8 * a + 2 * j * (b - a) - j * (j + 1) * d * P (s - 2 * a) ∨
      8 * a + (8 - 2 * j) * (b - a) + j * (j + 1) * d * P (s - 2 * a) ≤ 1 := by
    by_contra! h
    have hh := hfill 8 (by omega) 1 1 (by simpa using h.1) (by simpa using h.2)
    obtain ⟨n, hmem, hn, hmiss⟩ := (hh.and (D.hS.and D.hP.omits)).exists
    have hdiv : d ∣ 4620 := by
      rcases show d = 1 ∨ d = 2 ∨ d = 3 by omega with rfl | rfl | rfl <;> decide
    have hr : (n : ZMod d) = (8 : ℕ) * ρ :=
      ((ZMod.natCast_eq_zero_iff n d).mpr (hdiv.trans hn.1)).trans hρ.symm
    exact hmiss (hmem n hr (by simp) (by simp))
  by_cases hd₃ : d = 3
  · subst d
    have hj₁ : j = 1 := by omega
    subst j
    norm_num at h₈ hw hw'
    have hρ : ρ ≠ 0 := by
      intro hr
      rcases h₈ (by simp [hr]) with h | h <;> linarith
    apply (eighth_join_mid_three (w := b - a) D hl hu hcap hlow
      (by linarith only [hw]) (by linarith only [hw'])
      (by linarith) hρ ?_).elim
    intro k hk l r h₁ h₂
    exact hfill k hk l r (by norm_num; linarith only [h₁]) (by norm_num; linarith only [h₂])
  specialize h₈ (by
    rw [(ZMod.natCast_eq_zero_iff 8 d).mpr (by
      rcases show d = 1 ∨ d = 2 by omega with rfl | rfl <;> decide), zero_mul])
  by_cases hd₂ : d = 2
  · subst d
    have hj₁ : j = 1 := by omega
    subst j
    norm_num at h₈ hw hw'
    rcases h₈ with h | h <;> exfalso <;> linarith
  have hd₁ : d = 1 := by omega
  subst d
  simp only [Nat.cast_one, one_mul, mul_one] at hw hw' h₈
  by_cases hj₁ : j = 1
  · subst j
    norm_num at h₈ hw hw'
    rcases h₈ with h | h
    · apply (eighth_join_mid_one D hs.symm hl hu hb hlow hpair (by linarith only [hw])
        (by linarith only [hw']) (by linarith only [h])
        hy hspan (hev.mono fun _ h => ⟨h.1, h.2.2⟩) ?_).elim
      intro u v h₁ h₂
      exact (hfill 3 (by decide) u v (by norm_num; linarith only [h₁])
        (by norm_num; linarith only [h₂])).mono fun _ h z => h z (Subsingleton.elim _ _)
    have ha : a = 1 / 9 := by linarith
    have hb' : b = 1 / 8 := by linarith
    have hz := profileZeroBelowScale U S P _ D.hP.toIsProfile D.hP.scale _ le_rfl
    rw [← ha, ← hb']
    linarith
  have hj₂ : j = 2 ∨ j = 3 := by omega
  have hbds := eighth_join_mid_donor D hs.symm hl (by linarith) hcap hj₂ hb hp hw hw'
    hy hspan (hev.mono fun _ h => ⟨h.1, h.2.2⟩)
  exact (eighth_join_mid_arithmetic hl hu hs.ge hj₂ hb hw hw' hm hpair ht
    h₈ hbds).elim

end Erdos361.Reciprocal
