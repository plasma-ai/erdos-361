module

public import Erdos361.Exact.NinthsLowData
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Eightfold and ninefold prefix comparisons at four ninths -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a b : ℝ}
  {d j : ℕ} {ρ : ZMod d} {y : ℕ → ℕ}

/-- If the step divides both the target and the number of summands,
the filled interval cannot straddle the target. -/
private theorem NinthsLev.avoid (L : NinthsLev U S P a b d j ρ y) (D : NinthsData U S P a)
    (k : ℕ) (hk : 2 * j ≤ k) (hdk : d ∣ k) (hd : d ∣ 210) :
    1 ≤ (k : ℝ) * a + 2 * j * (b - a) - j * (j + 1) * d * P (4 / 9 - 3 * a) ∨
    (k : ℝ) * a + (k - 2 * j) * (b - a) + j * (j + 1) * d * P (4 / 9 - 3 * a) ≤ 1 := by
  by_contra! h
  have hhit := L.hfill k hk 1 1 h.1 h.2
  obtain ⟨n, hn, hmiss, hnS⟩ := (hhit.and (D.hP.omits.and D.hS)).exists
  apply hmiss
  refine hn n ?_ (by simp) (by simp)
  rw [(ZMod.natCast_eq_zero_iff n d).mpr (hd.trans hnS.1),
    (ZMod.natCast_eq_zero_iff k d).mpr hdk, zero_mul]

/-- The prefix is full up to one ninth, wide enough for clipping, or
has even step and Lev parameter one. -/
theorem ninths_low_lev (D : NinthsData U S P a) (ha : 2 / 21 ≤ a) (hu : a < 1 / 9)
    (hp : 1 / 9 - a ≤ P (4 / 9 - 3 * a)) (L : NinthsLev U S P a b d j ρ y) :
    P (1 / 9) = 1 / 9 - a ∨
    (7 * (1 / 9 - a) / 2 ≤ b - a ∧ 10 * (1 / 9 - a) ≤ a) ∨
    (j = 1 ∧ (d = 2 ∨ d = 4)) := by
  have hd := L.hd
  have hj := L.hj
  have hw := L.hwLo
  have hw' := L.hwHi
  have hb := L.hbc
  have hdj : d * j ≤ 4 := by
    by_contra! h
    have hprod : (5 : ℝ) ≤ d * (j : ℝ) := by exact_mod_cast h
    linarith [mul_le_mul_of_nonneg_right hprod (show 0 ≤ P (4 / 9 - 3 * a) by linarith)]
  have hd4 := (Nat.le_mul_of_pos_right d hj).trans hdj
  interval_cases d
  · have hj4 : j ≤ 4 := by omega
    interval_cases j
    · have h := L.avoid D 9 (by decide) (by decide) (by decide)
      norm_num at h hw
      left
      have hb' : b = 1 / 9 := by rcases h with h | h <;> linarith
      rw [← hb', L.hPb]
      rcases h with h | h <;> linarith
    · have h := L.avoid D 9 (by decide) (by decide) (by decide)
      norm_num at h hw hw'
      rcases h with h | h <;> linarith
    · have h := L.avoid D 9 (by decide) (by decide) (by decide)
      have h' := L.avoid D 8 (by decide) (by decide) (by decide)
      norm_num at h h' hw
      refine Or.inr (Or.inl ?_)
      rcases h with h | h <;> rcases h' with h' | h' <;> constructor <;> linarith
    · have h := L.avoid D 8 (by decide) (by decide) (by decide)
      norm_num at h hw
      refine Or.inr (Or.inl ?_)
      rcases h with h | h <;> constructor <;> linarith
  · have hj2 : j ≤ 2 := by omega
    interval_cases j
    · exact Or.inr (Or.inr ⟨rfl, Or.inl rfl⟩)
    · have h := L.avoid D 8 (by decide) (by decide) (by decide)
      norm_num at h hw
      refine Or.inr (Or.inl ?_)
      rcases h with h | h <;> constructor <;> linarith
  · have hj1 : j = 1 := by omega
    subst j
    have h := L.avoid D 9 (by decide) (by decide) (by decide)
    norm_num at h hw
    rcases h with h | h <;> linarith
  · exact Or.inr (Or.inr ⟨by omega, Or.inr rfl⟩)

end Erdos361.Reciprocal
