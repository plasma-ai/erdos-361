module

public import Erdos361.Exact.LongThirdData
import Erdos361.Exact.ThirdPlateauLarge
import Erdos361.UpperBound.Anchors.A10.P8Power
import all Erdos361.UpperBound.Rows.Row17.Large
import Erdos361.UpperBound.Rows.T3.PrefixLev
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Large minimum scales up to three eighths

The fourfold interval forces the prefix top back to the shorter
plateau, unless the difference step and Lev parameter both equal
one. In that case the triple projection gives the same conclusion.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Shared

/-- At a large minimum, the full mass already occurs at the join
with the order-seven bound. -/
theorem long_third_large {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a s : ℝ} (D : LongThirdData U S P a s) (ha : 1 / 8 < a) :
    P (1 / 3) - P (1 / 4) = 1 / 12 := by
  have hS : ∀ᶠ n in U, 60 ∣ n ∧ 0 < leastPositive (S n) :=
    D.hS.mono fun _ hn => ⟨(by decide : 60 ∣ 420).trans hn.1, hn.2⟩
  rcases le_or_gt s (13 / 36) with hs | hs
  · exact third_plateau_large D.hP hS D.hl hs ha D.hm
  apply third_plateau_large D.hP hS (by norm_num : (1 : ℝ) / 3 < 13 / 36) le_rfl ha
  have hu := D.hu
  have hm := D.hm
  have hp : 0 < P s := by linarith
  obtain ⟨d, j, ρ, _, b, hd, hj, hab, hbs, heq, hspan, _, _, _, hfill⟩ :=
    T3.prefixLevBlock D.hP (by linarith) hp
  rcases le_or_gt b (13 / 36) with hb | hb
  · linarith [profile_monotone D.hP.toIsProfile hb, profile_monotone D.hP.toIsProfile hs.le]
  exfalso
  have hdj : d * j ≤ 2 := by
    by_contra! h
    have hprod : (3 : ℝ) ≤ d * (j : ℝ) := by exact_mod_cast h
    linarith [mul_le_mul_of_nonneg_right hprod hp.le]
  have hd₂ := (Nat.le_mul_of_pos_right d hj).trans hdj
  have hj₂ := (Nat.le_mul_of_pos_left j hd).trans hdj
  have h₄ : 1 ≤ 4 * a + 2 * j * (b - a) - j * (j + 1) * d * P s := by
    by_contra! h
    have hright : 1 < 4 * a + (4 - 2 * j) * (b - a) + j * (j + 1) * d * P s := by
      interval_cases d <;> interval_cases j <;> norm_num <;> linarith
    have hh := hfill 4 (by omega) 1 1 (by simpa using h) (by simpa using hright)
    obtain ⟨n, hmem, h60, hmiss⟩ := (hh.and (hS.and D.hP.omits)).exists
    have hd4 : d ∣ 4 := by interval_cases d <;> decide
    have hr : (n : ZMod d) = (4 : ℕ) * ρ := by
      rw [(ZMod.natCast_eq_zero_iff n d).mpr (hd4.trans ((by decide : 4 ∣ 60).trans h60.1)),
        (ZMod.natCast_eq_zero_iff 4 d).mpr hd4, zero_mul]
    exact hmiss (hmem n hr (by simp) (by simp))
  obtain ⟨rfl, rfl⟩ : d = 1 ∧ j = 1 := by
    interval_cases d <;> interval_cases j <;> norm_num at hspan h₄ ⊢ <;> first | omega | linarith
  norm_num at h₄ hspan
  have h₃ : 2 * a + b + 2 * P s ≤ 1 := by
    by_contra! h
    have hh := hfill 3 (by decide) 1 1 (by norm_num; linarith) (by norm_num; linarith)
    obtain ⟨n, hmem, hmiss⟩ := (hh.and D.hP.omits).exists
    exact hmiss (hmem n (Subsingleton.elim _ _) (by simp) (by simp))
  have hclip := A10.projectedPower_window (h := 3) (t := b) D.hP hS D.ha
    (by linarith) (by decide) (by norm_num; linarith) Row17.triple_rank_cap
  have hz := profileZeroBelowScale U S P a D.hP.toIsProfile D.hP.scale (b - a) (by linarith)
  rw [windowMass, hz, sub_zero, heq, max_eq_right (sub_nonneg.mpr hab)] at hclip
  rcases le_max_iff.mp hclip with h | h
  · have h' := h.trans (min_le_left _ _)
    norm_num at h'
    linarith
  · linarith [h.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num))]

end Erdos361.Reciprocal
