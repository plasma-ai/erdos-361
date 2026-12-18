module

public import Erdos361.Exact.TwoBandTerminal
import Erdos361.UpperBound.Rows.T5b.Reverse
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Reversing windows just below the two terminal cutoffs -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Shared

/-- Choose the largest number of windows with total charge strictly below
the terminal mass. The remaining margin pays for the sites above the windows. -/
private theorem site_windows {a B r : ℝ} (hl : 414127999 / 32541250000 ≤ a)
    (hu : a ≤ 27 / 1000) (hr : (B = 83 / 280 ∧ r = 4 / 11) ∨
      (B = 921 / 3080 ∧ r = 179 / 500)) :
    ∃ (k : ℕ) (t : ℝ), t ≤ B ∧ ((k : ℝ) - 1) * a ≤ t ∧ t ≤ ((k : ℝ) + 1) * a ∧
      3 * (2 * t - ((k : ℝ) - 1) * a) ≤ 1 + a ∧
      B + (k : ℝ) * r * a / 2 - 3 / 56 < t := by
  have ha : 0 < a := by linarith
  let Y := 2 * (3 / 56) / r
  have hY : 0 < Y := by rcases hr with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> norm_num [Y]
  have hpos : 0 < ⌈Y / a⌉₊ := Nat.ceil_pos.mpr (by positivity)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  have hlow := Nat.le_ceil (Y / a)
  have hhigh := Nat.ceil_lt_add_one (by positivity : 0 ≤ Y / a)
  rw [hk, Nat.cast_succ] at hlow hhigh
  have hnext := (div_le_iff₀ ha).mp hlow
  have hka := (lt_div_iff₀ ha).mp (lt_of_add_lt_add_right hhigh)
  unfold Y at hnext hka
  let b := 1 / 6 + (3 * (k : ℝ) - 2) * a / 6
  let t := min B (min b (((k : ℝ) + 1) * a))
  have ht : t ≤ b := (min_le_right _ _).trans (min_le_left _ _)
  refine ⟨k, t, min_le_left _ _, ?_, (min_le_right _ _).trans (min_le_right _ _), ?_, ?_⟩
  · unfold t b
    rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      norm_num at hka <;>
      exact le_min (by linarith only [hka, hl])
        (le_min (by linarith only [hka, ha]) (by linarith only [ha]))
  · unfold b at ht
    linarith only [ht]
  · unfold t b
    rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · norm_num at hnext hka
      have hk' : 10 ≤ k := by
        by_contra! h
        have h₉ : (k : ℝ) ≤ 9 := by exact_mod_cast (show k ≤ 9 by omega)
        linarith only [hnext, hu, mul_le_mul_of_nonneg_right h₉ ha.le]
      have h₁₀ := mul_le_mul_of_nonneg_right (show (10 : ℝ) ≤ k by exact_mod_cast hk') ha.le
      exact lt_min (by linarith only [hka])
        (lt_min (by linarith only [hnext, h₁₀]) (by linarith only [hnext, hl]))
    · norm_num at hnext hka
      have hk' : 11 ≤ k := by
        by_contra! h
        have h₁₀ : (k : ℝ) ≤ 10 := by exact_mod_cast (show k ≤ 10 by omega)
        linarith only [hnext, hu, mul_le_mul_of_nonneg_right h₁₀ ha.le]
      have h₁₁ := mul_le_mul_of_nonneg_right (show (11 : ℝ) ≤ k by exact_mod_cast hk') ha.le
      exact lt_min (by linarith only [hka])
        (lt_min (by linarith only [hnext, h₁₁]) (by linarith only [hnext, hl]))

/-- At either endpoint the tripled-pair bound excludes the last small scales. -/
theorem two_band_small_site {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a B : ℝ} (D : TwoBandTerminal U S P a B)
    (hl : 414127999 / 32541250000 ≤ a) (hu : a ≤ 27 / 1000)
    (hc : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → u ≤ B → v ≤ B → 3 * (u + v) ≤ 1 + a →
      windowMass P a u + windowMass P a v ≤
        (if B = 83 / 280 then 4 / 11 else 179 / 500) * a) : False := by
  let r : ℝ := if B = 83 / 280 then 4 / 11 else 179 / 500
  have hr : (B = 83 / 280 ∧ r = 4 / 11) ∨ (B = 921 / 3080 ∧ r = 179 / 500) := by
    rcases D.hB with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num [r]
  obtain ⟨k, t, ht, hlow, hhigh, hsum, hcost⟩ := site_windows hl hu hr
  have hpair := T5b.reversePairs_of_gate (P := P) (ρ := r) (Q := fun x => 3 * x ≤ 1 + a)
    D.ha hlow hsum (fun u v hu hv hut hvt => hc u v hu hv (hut.trans ht) (hvt.trans ht))
  have hwin := T5b.profile_le_of_reversePairs D.hP hhigh hpair
  linarith only [D.hm, hcost, hwin, profile_sub_le D.hP.toIsProfile ht]

end Erdos361.Reciprocal
