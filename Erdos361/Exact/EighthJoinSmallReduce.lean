module

public import Erdos361.Exact.EighthJoinSmallTypes
import Erdos361.Exact.EighthJoinSmallPrefix
import Erdos361.UpperBound.Rows.T3.PrefixLev
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The Lev types two periods below the switch at 23/60 -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- The eighth, ninth and tenth blocks exclude all but the two
largest parameters at step one. -/
private theorem eighth_join_small_types {a b p : ℝ} {d j : ℕ}
    (hl : 1 / 12 ≤ a) (hu : a < 1 / 10) (hd : 1 ≤ d) (hj : 1 ≤ j)
    (hb : b ≤ 23 / 60 - 2 * a) (hp : 1 / 12 - 2 * a / 3 ≤ p)
    (hw : d * j * p ≤ b - a) (hw' : b - a ≤ d * (j + 1) * p)
    (homit : d ≤ 4 → ∀ k : ℕ, d ∣ k → 2 * j ≤ k →
      1 ≤ k * a + 2 * j * (b - a) - j * (j + 1) * d * p ∨
      k * a + (k - 2 * j) * (b - a) + j * (j + 1) * d * p ≤ 1) :
    d = 1 ∧ (j = 3 ∨ j = 4) := by
  have hdj : d * j ≤ 4 := by
    by_contra! h
    have hprod : (5 : ℝ) ≤ d * (j : ℝ) := by exact_mod_cast h
    linarith [mul_le_mul_of_nonneg_right hprod (show 0 ≤ p by linarith)]
  have hd' := (Nat.le_mul_of_pos_right d hj).trans hdj
  have hj' := (Nat.le_mul_of_pos_left j hd).trans hdj
  specialize homit hd'
  interval_cases d
  · interval_cases j
    · have h₉ := homit 9 (by decide) (by decide)
      have h₁₀ := homit 10 (by decide) (by decide)
      norm_num at h₉ h₁₀ hw hw'
      rcases h₉ with h | h <;> rcases h₁₀ with h' | h' <;> exfalso <;> linarith
    · have h₈ := homit 8 (by decide) (by decide)
      norm_num at h₈ hw hw'
      rcases h₈ with h | h <;> exfalso <;> linarith
    · exact ⟨rfl, Or.inl rfl⟩
    · exact ⟨rfl, Or.inr rfl⟩
  · have h₈ := homit 8 (by decide) (by omega)
    have : j ≤ 2 := by omega
    interval_cases j <;> norm_num at h₈ hw hw' <;>
      rcases h₈ with h | h <;> exfalso <;> linarith
  · have h₉ := homit 9 (by decide) (by omega)
    obtain rfl : j = 1 := by omega
    norm_num at h₉ hw hw'
    rcases h₉ with h | h <;> exfalso <;> linarith
  · have h₈ := homit 8 (by decide) (by omega)
    obtain rfl : j = 1 := by omega
    norm_num at h₈ hw hw'
    rcases h₈ with h | h <;> exfalso <;> linarith

theorem eighth_join_small_reduce {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (D : EighthJoinData U S P a)
    (hl : 1 / 12 ≤ a) (hu : a < 1 / 10) :
    ∃ j : ℕ, (j = 3 ∨ j = 4) ∧ Nonempty (EighthJoinSmallDonor U S P a j) := by
  have hp := eighth_join_small_prefix D hl hu
  obtain ⟨d, j, ρ, y, b, hd, hj, -, hb, he, hw, hw', hlim, hspan, hev, hfill⟩ :=
    T3.prefixLevBlock_mem D.hP (by linarith) (show 0 < P (23 / 60 - 2 * a) by linarith)
  have h : d = 1 ∧ (j = 3 ∨ j = 4) := by
    apply eighth_join_small_types hl hu hd hj hb hp hw hw'
    intro hd' k hdk hk
    by_contra! h
    obtain ⟨n, hn, hS, hmiss⟩ := ((hfill k hk 1 1 h.1 h.2).and (D.hS.and D.hP.omits)).exists
    have hdN : d ∣ n := (show d ∣ 4620 by interval_cases d <;> decide).trans hS.1
    apply hmiss
    refine hn n ?_ (by simp) (by simp)
    rw [(ZMod.natCast_eq_zero_iff n d).mpr hdN, (ZMod.natCast_eq_zero_iff k d).mpr hdk,
      zero_mul]
  obtain ⟨rfl, hj'⟩ := h
  simp only [Nat.cast_one, one_mul, mul_one] at hw hw' hfill
  refine ⟨j, hj', ⟨⟨b, y, hb, hp, he, hw, hw', hlim, hspan,
    hev.mono fun _ h => ⟨h.1, h.2.2⟩, ?_⟩⟩⟩
  intro k hk l r h₁ h₂
  exact (hfill k hk l r h₁ h₂).mono fun n hn z => hn z (Subsingleton.elim _ _)

end Erdos361.Reciprocal
