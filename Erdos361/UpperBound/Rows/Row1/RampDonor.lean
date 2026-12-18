module

public import Erdos361.UpperBound.Shared.Scaled
import Erdos361.UpperBound.Rows.Row1.RampPair
import Erdos361.UpperBound.Rows.T3.PrefixLev
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Row 1: donor words from `9/140` to `33/400` -/

@[expose] public section

open Filter

namespace Erdos361.Row1

open Shared

/-- The top two windows leave a donor whose repeated sums hit the omitted target. -/
theorem ramp_le_of_pairBound {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}
    (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (haLo : 9 / 140 ≤ a) (haHi : a ≤ 33 / 400)
    (hpair : windowMass P a (79 / 280) + windowMass P a (79 / 280 - a) ≤ a / 2) :
    P (79 / 280) ≤ 1 / 20 := by
  by_contra! hex
  let c : ℝ := 79 / 280 - 2 * a
  unfold windowMass at hpair
  rw [show (79 : ℝ) / 280 - a - a = c by dsimp [c]; ring] at hpair
  have hmass : 1 / 20 - a / 2 < P c := by linarith only [hpair, hex]
  have hm : 0 < P c := by linarith only [hmass, haHi]
  obtain ⟨d, j, ρ, _, b, hd, hj, _, hb, _, hspan, _, _, _, _, hfill⟩ :=
    T3.prefixLevBlock_mem hP (c := c) (by dsimp [c]; linarith only [haHi]) hm
  have hbc : b ≤ 79 / 280 - 2 * a := hb
  have hdj : d * j ≤ 4 := by
    by_contra! h
    have hcast : (5 : ℝ) ≤ (d : ℝ) * j := by exact_mod_cast h
    have hmul := mul_le_mul_of_nonneg_right hcast hm.le
    linarith only [hspan, hmul, hmass, hbc, haLo]
  have hd₄ : d ≤ 4 := (Nat.le_mul_of_pos_right d hj).trans hdj
  have hj₄ : j ≤ 4 := (Nat.le_mul_of_pos_left j hd).trans hdj
  have hd420 : d ∣ 420 := by interval_cases d <;> decide
  have hmiss (k : ℕ) (hk : 2 * j ≤ k) (hdiv : d ∣ k) :
      1 ≤ (k : ℝ) * a + 2 * j * (b - a) - j * (j + 1) * d * P c ∨
      (k : ℝ) * a + (k - 2 * j) * (b - a) + j * (j + 1) * d * P c ≤ 1 := by
    by_contra! h
    have hres : ∀ᶠ n : ℕ in U, (n : ZMod d) = k * ρ := h420.mono fun n hn => by
      rw [(ZMod.natCast_eq_zero_iff k d).mpr hdiv, zero_mul]
      exact (ZMod.natCast_eq_zero_iff n d).mpr (hd420.trans hn)
    obtain ⟨n, hn, hnres, hnS⟩ := ((hfill k hk 1 1 h.1 h.2).and (hres.and hP.omits)).exists
    exact hnS (hn n hnres (by simp) (by simp))
  interval_cases d <;> interval_cases j <;> norm_num at hspan hdj
  · rcases le_or_gt a (101 / 1400) with ha | ha
    · have h₁ := hmiss 13 (by decide) (by decide)
      have h₂ := hmiss 12 (by decide) (by decide)
      norm_num at h₁ h₂
      rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;>
        linarith only [h₁, h₂, hspan, hbc, hmass, haLo, ha]
    · have h₁ := hmiss 12 (by decide) (by decide)
      have h₂ := hmiss 11 (by decide) (by decide)
      norm_num at h₁ h₂
      rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;>
        linarith only [h₁, h₂, hspan, hbc, hmass, haHi, ha]
  · have h := hmiss 11 (by decide) (by decide)
    norm_num at h
    rcases h with h | h <;> linarith only [h, hspan, hbc, hmass, haLo, haHi]
  · have h := hmiss 10 (by decide) (by decide)
    norm_num at h
    rcases h with h | h <;> linarith only [h, hspan, hbc, hmass, haLo, haHi]
  · rcases le_or_gt a (191 / 2800) with ha | ha
    · have h₁ := hmiss 11 (by decide) (by decide)
      have h₂ := hmiss 9 (by decide) (by decide)
      norm_num at h₁ h₂
      rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;>
        linarith only [h₁, h₂, hspan, hbc, hmass, haLo, ha]
    · have h := hmiss 10 (by decide) (by decide)
      norm_num at h
      rcases h with h | h <;> linarith only [h, hspan, hbc, hmass, haHi, ha]
  · have h₁ := hmiss 12 (by decide) (by decide)
    have h₂ := hmiss 10 (by decide) (by decide)
    norm_num at h₁ h₂
    rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;>
      linarith only [h₁, h₂, hspan, hbc, hmass, haLo, haHi]
  · have h := hmiss 10 (by decide) (by decide)
    norm_num at h
    rcases h with h | h <;> linarith only [h, hspan, hbc, hmass, haLo, haHi]
  · have h₁ := hmiss 12 (by decide) (by decide)
    have h₂ := hmiss 9 (by decide) (by decide)
    norm_num at h₁ h₂
    rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;>
      linarith only [h₁, h₂, hspan, hbc, hmass, haLo, haHi]
  · have h := hmiss 12 (by decide) (by decide)
    norm_num at h
    rcases h with h | h <;> linarith only [h, hspan, hbc, hmass, haLo, haHi]

/-- The two-window cap and the direct donor hits cover the whole ramp donor interval. -/
theorem scaled_ramp_donor : ScaledPrefixBound 420 (79 / 280) (1 / 20) (9 / 140) (33 / 400) := by
  refine scaledPrefixBound_of_profiles fun U S P a hP hS _ haLo haHi hex => ?_
  have h420 : ∀ᶠ n in U, 420 ∣ n := hS.mono fun _ h => h.1
  have hpair := ramp_pair_le_half hP h420 (by linarith only [haLo]) haHi hex
  exact hex.not_ge (ramp_le_of_pairBound hP h420 haLo haHi hpair)

end Erdos361.Row1
