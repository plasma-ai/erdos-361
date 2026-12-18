module

public import Erdos361.Exact.NinthsData
import Erdos361.UpperBound.Rows.T3.PrefixLev
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The short prefix at four ninths -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- The sixth and seventh Lev intervals force the minimum above `8/63`
and the prefix span to be at least twice its mass. The top of this
prefix gives a second period without changing the mass. -/
theorem ninths_lev (D : NinthsData U S P a) (ha : 11 / 90 < a) (hu : a < 2 / 15)
    (hp : 4 / 27 - a ≤ P (4 / 9 - 2 * a)) :
    8 / 63 < a ∧ ∃ (y : ℕ → ℕ) (b : ℝ), IsActualPeriod U S y b ∧
      8 / 27 - a ≤ b ∧ b ≤ 4 / 9 - 2 * a ∧ P b = P (4 / 9 - 2 * a) := by
  set c := 4 / 9 - 2 * a with hc
  have hm : 0 < P c := by linarith
  obtain ⟨d, j, ρ, y, b, hd, hj, hab, hbc, hPb, hw, -, hy, hmem, hfill⟩ :=
    T3.prefixLevBlock D.hP (by linarith) hm
  have hdj : d * j ≤ 3 := by
    by_contra! h
    have h' : (4 : ℝ) ≤ (d : ℝ) * j := by exact_mod_cast h
    linarith [mul_le_mul_of_nonneg_right h' hm.le]
  have hd3 := (Nat.le_mul_of_pos_right d hj).trans hdj
  have hj3 := (Nat.le_mul_of_pos_left j hd).trans hdj
  have hit (k : ℕ) (hk : 2 * j ≤ k) (hlat : ∀ᶠ n : ℕ in U, (n : ZMod d) = k * ρ)
      (hL : (k : ℝ) * a + 2 * j * (b - a) - j * (j + 1) * d * P c < 1)
      (hU : 1 < (k : ℝ) * a + (k - 2 * j) * (b - a) + j * (j + 1) * d * P c) :
      False := by
    obtain ⟨n, hn, hnS, hnl⟩ := ((hfill k hk 1 1 hL hU).and (D.hP.omits.and hlat)).exists
    exact hnS (hn n hnl (by simp) (by simp))
  have hlat : ∀ᶠ n : ℕ in U, (n : ZMod d) = (6 : ℕ) * ρ := by
    have hd6 : d ∣ 6 := by interval_cases d <;> decide
    filter_upwards [D.hS] with n hn
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr (hd6.trans ((by decide : 6 ∣ 210).trans hn.1)),
      (ZMod.natCast_eq_zero_iff _ _).mpr hd6, zero_mul]
  have hseven (r : ZMod 1) : ∀ᶠ n : ℕ in U, (n : ZMod 1) = (7 : ℕ) * r :=
    Eventually.of_forall fun _ => Subsingleton.elim _ _
  have h : 8 / 63 < a ∧ 2 * P c ≤ b - a := by
    interval_cases d <;> interval_cases j <;> (try omega) <;> norm_num at hw
    · -- Type (1,1) hits the target with seven copies.
      exact (hit 7 (by decide) (hseven ρ) (by push_cast; linarith)
        (by push_cast; linarith)).elim
    · -- Type (1,2) leaves the target between the sixth and seventh intervals.
      have h₆ : 6 * a + 2 * (b - a) + 6 * P c ≤ 1 := by
        by_contra! h
        exact hit 6 (by decide) hlat (by push_cast; linarith) (by push_cast; linarith)
      have h₇ : 1 ≤ 7 * a + 4 * (b - a) - 6 * P c := by
        by_contra! h
        exact hit 7 (by decide) (hseven ρ) (by push_cast; linarith) (by push_cast; linarith)
      exact ⟨by linarith, hw⟩
    · -- Type (1,3) has span exactly three times its mass.
      refine ⟨?_, by linarith⟩
      by_contra! h
      exact hit 6 (by decide) hlat (by push_cast; linarith) (by push_cast; linarith)
    · -- The sixth interval at step two is even.
      refine ⟨?_, hw⟩
      by_contra! h
      exact hit 6 (by decide) hlat (by push_cast; linarith) (by push_cast; linarith)
    · -- Step three always hits with six copies.
      exact (hit 6 (by decide) hlat (by push_cast; linarith) (by push_cast; linarith)).elim
  exact ⟨h.1, y, b, ⟨hmem.mono fun _ hn => hn.1, hy, by linarith⟩, by linarith [h.2], hbc, hPb⟩

end Erdos361.Reciprocal
