module

public import Erdos361.Exact.SevenEndDonorProjection
import Erdos361.UpperBound.Rows.T3.PrefixLev
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Large minimum scales below one third

The full terminal interval places the top of the Lev block at the cutoff.
Only the second block of step one can avoid a fourfold sum. In that case
the fivefold bound leaves room for three projection inequalities.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

private theorem third_extend_words {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s t : ℝ} (hP : StandingProfile U S P a)
    (hl : 19 / 60 ≤ s) (hu : s ≤ 1 / 3) (ht : 0 ≤ t) (hts : t < s)
    (htail : P s - P t = s - t)
    (hm : s - 1 / 4 ≤ P s) (ha : 2 / 15 ≤ a)
    (h₄ : 4 * a + 6 * P s ≤ 1) (h₅ : 1 ≤ a + 4 * s - 6 * P s) : False := by
  let y := s - a
  have hs : 0 ≤ s := by linarith
  have hy : 0 ≤ y := by unfold y; linarith
  have hz : P (y - a) = 0 :=
    Shared.profileZeroBelowScale U S P a hP.toIsProfile hP.scale _
      (by unfold y; linarith only [hu, ha])
  have hword := @seven_end_projection U S P a hP (by linarith) s t ht hts htail
  have h₁ : 3 * P s - 2 * P y ≤ a := by
    have h := @hword 4 (by decide) ![s, s, s, y] 0 rfl
      (by intro i; fin_cases i <;> simp [hs, hy])
      (by simp [Fin.sum_univ_four, y]; linarith)
    simp [Fin.sum_univ_four, windowMass, hz] at h
    unfold y at *
    linarith
  have h₂ : P s + 3 * P y ≤ a := by
    have h := @hword 5 (by decide) ![s, y, y, y, y] 0 rfl
      (by intro i; fin_cases i <;> simp [hs, hy])
      (by simp [Fin.sum_univ_five, y]; linarith)
    simp [Fin.sum_univ_five, windowMass, hz] at h
    unfold y at *
    linarith
  have h₃ : 2 * P s + P y ≤ a := by
    have h := @hword 5 (by decide) ![s, s, y, y, y] 0 rfl
      (by intro i; fin_cases i <;> simp [hs, hy])
      (by simp [Fin.sum_univ_five, y]; unfold y at *; linarith)
    simp [Fin.sum_univ_five, windowMass, hz] at h
    unfold y at *
    linarith
  linarith

/-- A full terminal interval rules out every intermediate scale from two
fifteenths to one quarter, including at the transition. -/
theorem third_extend_large_tail {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s t : ℝ} (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 60 ∣ n ∧ 0 < leastPositive (S n))
    (hl : 19 / 60 ≤ s) (hu : s ≤ 1 / 3) (ht : 0 ≤ t) (hts : t < s)
    (htail : P s - P t = s - t)
    (hm : s - 1 / 4 ≤ P s) (ha : 2 / 15 ≤ a) (hb : a < 1 / 4) : False := by
  have hp : 0 < P s := by linarith
  obtain ⟨d, j, ρ, _, b, hd, hj, _, hbs, hPb, hpack, hspan, _, _, hfill⟩ :=
    T3.prefixLevBlock hP (by linarith : 0 ≤ s) hp
  have hbs' : b = s := by
    rcases le_total b t with h | h
    · linarith [Shared.profile_monotone hP.toIsProfile h]
    · linarith [Shared.profile_sub_le hP.toIsProfile h]
  subst b
  have hdj : d * j ≤ 2 := by
    by_contra! h
    have h₃ : (3 : ℝ) ≤ (d : ℝ) * j := by exact_mod_cast (show 3 ≤ d * j by omega)
    linarith [mul_le_mul_of_nonneg_right h₃ hp.le]
  have hlev (k : ℕ) (hk : 2 * j ≤ k) (hρ : ∀ᶠ n : ℕ in U, (n : ZMod d) = k * ρ) :
      1 ≤ (k : ℝ) * a + 2 * j * (s - a) - j * (j + 1) * d * P s ∨
      (k : ℝ) * a + (k - 2 * j) * (s - a) + j * (j + 1) * d * P s ≤ 1 := by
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
    norm_num at h₄ h₅
    rcases h₄ with h₄ | h₄
    · linarith
    rcases h₅ with h₅ | h₅
    · exact third_extend_words hP hl hu ht hts htail hm ha (by linarith) (by linarith)
    · linarith
  · have h₄ := hlev 4 (by decide) (hS.mono fun n hn => by
      rw [(ZMod.natCast_eq_zero_iff n 2).mpr ((by decide : 2 ∣ 60).trans hn.1),
        (ZMod.natCast_eq_zero_iff 4 2).mpr (by decide), zero_mul])
    norm_num at h₄
    rcases h₄ with h₄ | h₄ <;> linarith

theorem third_extend_large {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 60 ∣ n ∧ 0 < leastPositive (S n))
    (hl : 19 / 60 < s) (hu : s ≤ 1 / 3) (htail : P s - P (19 / 60) = s - 19 / 60)
    (hm : s - 1 / 4 ≤ P s) (ha : 2 / 15 ≤ a) (hb : a < 1 / 4) : False :=
  third_extend_large_tail hP hS hl.le hu (by norm_num) hl htail hm ha hb

end Erdos361.Reciprocal
