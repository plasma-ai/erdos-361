module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.Rows.Row16.Main
import Erdos361.UpperBound.Rows.T3.PrefixLev
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Terminal density and the first Lev bound near one third

The upper bound at 19/60 forces a full terminal interval in the limit.
Consequently the top scale of the Lev block is exactly c. A minimum
strictly between 1/10 and 1/4 would give a fourfold or fivefold sum.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- The row 16 endpoint bound forces full growth through the cutoff. -/
theorem third_tail {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a c : ℝ} (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 60 ∣ n ∧ 0 < leastPositive (S n))
    (hc : 13 / 40 < c) (hm : c - 1 / 4 ≤ P c) :
    P c - P (19 / 60) = c - 19 / 60 := by
  have hrow := row16_holds (19 / 60) (by norm_num) (by norm_num)
  have hbound := Shared.profileLeOfThreshold (U : Filter ℕ) S P 60 (19 / 60) _
    hP.toIsProfile (by norm_num) ((hS.mono fun _ hn => hn.1).and hP.omits) hrow
  norm_num at hbound
  linarith [Shared.profile_sub_le hP.toIsProfile (by linarith : 19 / 60 ≤ c)]

/-- Only the low minimum case needs a second prefix. Even targets
allow a possible step two in the fourfold argument. -/
theorem third_first {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a c : ℝ} (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 60 ∣ n ∧ 0 < leastPositive (S n))
    (hc : 13 / 40 < c) (htail : P c - P (19 / 60) = c - 19 / 60)
    (hm : c - 1 / 4 ≤ P c) (ha : a < 1 / 4) : a ≤ 1 / 10 := by
  by_contra! hsmall
  have hp : 0 < P c := by linarith
  obtain ⟨d, j, ρ, _, b, hd, hj, _, hbc, hPb, hpack, hspan, _, _, hfill⟩ :=
    T3.prefixLevBlock hP (by linarith : 0 ≤ c) hp
  have hbc' : b = c := by
    rcases le_total b (19 / 60) with h | h
    · linarith [Shared.profile_monotone hP.toIsProfile h]
    · linarith [Shared.profile_sub_le hP.toIsProfile h]
  subst b
  have hdj : d * j ≤ 2 := by
    by_contra! h
    have h₃ : (3 : ℝ) ≤ (d : ℝ) * j := by exact_mod_cast (show 3 ≤ d * j by omega)
    linarith [mul_le_mul_of_nonneg_right h₃ hp.le]
  have hlev (k : ℕ) (hk : 2 * j ≤ k) (hρ : ∀ᶠ n : ℕ in U, (n : ZMod d) = k * ρ) :
      1 ≤ (k : ℝ) * a + 2 * j * (c - a) - j * (j + 1) * d * P c ∨
      (k : ℝ) * a + (k - 2 * j) * (c - a) + j * (j + 1) * d * P c ≤ 1 := by
    by_contra! h
    obtain ⟨n, hn, hr, hmem⟩ := (hP.omits.and (hρ.and (hfill k hk 1 1 h.1 h.2))).exists
    exact hn (hmem n hr (by simp) (by simp))
  have hd₂ := (Nat.le_mul_of_pos_right d hj).trans hdj
  have hj₂ := (Nat.le_mul_of_pos_left j hd).trans hdj
  have htypes : d = 1 ∧ j = 1 ∨ d = 1 ∧ j = 2 ∨ d = 2 ∧ j = 1 := by
    interval_cases d <;> interval_cases j <;> omega
  rcases htypes with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have h₄ := hlev 4 (by decide) (Eventually.of_forall fun _ => Subsingleton.elim _ _)
    norm_num at hspan h₄
    rcases h₄ with h₄ | h₄ <;> linarith
  · have h₄ := hlev 4 (by decide) (Eventually.of_forall fun _ => Subsingleton.elim _ _)
    have h₅ := hlev 5 (by decide) (Eventually.of_forall fun _ => Subsingleton.elim _ _)
    norm_num at hspan h₄ h₅
    rcases h₄ with h₄ | h₄
    · linarith
    rcases h₅ with h₅ | h₅ <;> linarith
  · have h₄ := hlev 4 (by decide) (hS.mono fun n hn => by
      rw [(ZMod.natCast_eq_zero_iff n 2).mpr ((by decide : 2 ∣ 60).trans hn.1),
        (ZMod.natCast_eq_zero_iff 4 2).mpr (by decide), zero_mul])
    norm_num at h₄
    rcases h₄ with h₄ | h₄ <;> linarith

end Erdos361.Reciprocal
