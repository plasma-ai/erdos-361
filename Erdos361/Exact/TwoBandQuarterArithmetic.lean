module

public import Erdos361.UpperBound.Rows.Row20.QuarterExterior
public import Erdos361.UpperBound.Rows.Row20.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The Lev comparisons for the quarter window

The arities six, seven and eight suffice for the step tests.
For step two, retain the inequalities needed for the odd and
even classes separately.
-/

@[expose] public section

namespace Erdos361.Reciprocal

open Row20

def TwoBandQuarterTest (a w p : ℝ) (d k : ℕ) : Prop :=
  ∀ h : ℕ, 2 * k ≤ h → d ∣ h → d ∣ 420 →
    h * a + 2 * k * w - k * (k + 1 : ℝ) * d * p < 1 →
    h * a + (h - 2 * k : ℝ) * w + k * (k + 1 : ℝ) * d * p ≤ 1

def TwoBandQuarterOdd (a w p : ℝ) : Prop :=
  2 * p ≤ w ∧ 7 * a + 2 * w - 4 * p < 1 ∧ 1 < 7 * a + 5 * w + 4 * p ∧
    5 * a + 2 * w - 4 * p ≤ 1 - anchor ∧ 1 - a ≤ 6 * a + 4 * w + 4 * p ∧
    (1 - (5 * a + 3 * w + 4 * p) ≤ 1 / 3 - a ∨
      (2 * (1 - (5 * a + 3 * w + 4 * p)) ≤ 1 - (4 * a + 2 * w - 4 * p) ∧
        1 - 2 * (1 / 3 - a) ≤ 4 * a + 2 * w + 4 * p)) ∧
    (6 * a + 2 * w - 4 * p ≤ 1 - anchor ∨
      ∃ ρ : ℝ, anchor ≤ 1 / 4 + ρ ∧ 1 / 4 - ρ ≤ 1 - (6 * a + 2 * w - 4 * p) ∧
        1 / 6 - a + ρ < 2 * benchmark)

theorem two_band_quarter_low_types {a w p : ℝ} {d k : ℕ}
    (hal : 3 / 28 ≤ a) (har : a ≤ 71 / 560) (hp : (3 * benchmark - a) / 2 ≤ p)
    (hd : 1 ≤ d) (hk : 1 ≤ k) (ht : w ≤ anchor - 2 * a)
    (hw : (d : ℝ) * k * p ≤ w) (hc : TwoBandQuarterTest a w p d k) :
    (d = 1 ∧ k = 1 ∧ a = 1 / 8 ∧ w = 1 / 56 ∧ p = 1 / 56) ∨
      (d = 2 ∧ k = 1 ∧ TwoBandQuarterOdd a w p) := by
  norm_num [anchor, benchmark] at hp ht
  have hdk : d * k ≤ 3 := by
    by_contra! h
    have h₀ : (4 : ℝ) ≤ (d : ℝ) * k := by exact_mod_cast h
    linarith [mul_le_mul_of_nonneg_right h₀ (show 0 ≤ p by linarith)]
  have hd' := (Nat.le_mul_of_pos_right d hk).trans hdk
  have hk' := (Nat.le_mul_of_pos_left k hd).trans hdk
  interval_cases d <;> interval_cases k <;> try omega
  · have h₇ := hc 7 (by decide) (by decide) (by decide)
    have h₈ := hc 8 (by decide) (by decide) (by decide)
    norm_num at h₇ h₈ hw
    specialize h₇ (by linarith)
    have ha : 1 / 8 ≤ a := by
      by_contra! h
      linarith [h₈ (by linarith)]
    exact Or.inl ⟨rfl, rfl, by linarith, by linarith, by linarith⟩
  · have h := hc 7 (by decide) (by decide) (by decide)
    norm_num at h hw
    exfalso
    linarith [h (by linarith)]
  · have h := hc 7 (by decide) (by decide) (by decide)
    norm_num at h hw
    exfalso
    linarith [h (by linarith)]
  · have h := hc 6 (by decide) (by decide) (by decide)
    norm_num at h hw
    specialize h (by linarith)
    refine Or.inr ⟨rfl, rfl, hw, by linarith, by linarith, ?_, by linarith,
      Or.inl (by linarith), ?_⟩
    · norm_num [anchor]; linarith
    · norm_num [anchor, benchmark]
      by_cases hsmall : a ≤ 113 / 1000
      · exact Or.inl (by linarith)
      · refine Or.inr ⟨max (921 / 3080 - 1 / 4) (6 * a - 1 / 4 - 27 / 56), ?_, ?_, ?_⟩
        · linarith [le_max_left ((921 : ℝ) / 3080 - 1 / 4) (6 * a - 1 / 4 - 27 / 56)]
        · linarith [le_max_right ((921 : ℝ) / 3080 - 1 / 4) (6 * a - 1 / 4 - 27 / 56)]
        · rw [← lt_sub_iff_add_lt', max_lt_iff]
          constructor <;> linarith
  · have h := hc 6 (by decide) (by decide) (by decide)
    norm_num at h hw
    exfalso
    linarith [h (by linarith)]

theorem two_band_quarter_high_types {a w p : ℝ} {d k : ℕ}
    (hal : 71 / 560 < a) (har : a ≤ 9 / 65) (hp : quarterDonorFloor a ≤ p)
    (hp' : p ≤ 1 / 7 - a) (hd : 1 ≤ d) (hk : 1 ≤ k) (ht : w ≤ quarterCutoff a - 2 * a)
    (hw : (d : ℝ) * k * p ≤ w) (hc : TwoBandQuarterTest a w p d k) :
    (d = 1 ∧ k = 1 ∧ 3 * a + 2 * w - 2 * p ≤ 1 - 2 * anchor ∧
      1 / 4 - 3 * a / 2 - p / 2 < benchmark) ∨
      (d = 2 ∧ k = 1 ∧ TwoBandQuarterOdd a w p) := by
  have hp₀ := (quarterDonorFloor_pos hal.le har).trans_le hp
  have hf : 3 / 56 - a / 4 - (1 - 7 * a) / 12 ≤ p ∨
      3 / 56 - a / 4 - (921 / 3080 - (1 - a) / 3) ≤ p := by
    dsimp [quarterDonorFloor, quarterShell, benchmark, anchor] at hp
    rcases max_choice ((1 - 7 * a) / 12) (921 / 3080 - (1 - a) / 3) with h | h
    · exact Or.inl (by rwa [h] at hp)
    · exact Or.inr (by rwa [h] at hp)
  dsimp [quarterCutoff] at ht
  have hdk : d * k ≤ 2 := by
    by_contra! h
    have h₀ : (3 : ℝ) ≤ (d : ℝ) * k := by exact_mod_cast h
    have := mul_le_mul_of_nonneg_right h₀ hp₀.le
    rcases hf with h | h <;> linarith
  have hd' := (Nat.le_mul_of_pos_right d hk).trans hdk
  have hk' := (Nat.le_mul_of_pos_left k hd).trans hdk
  interval_cases d <;> interval_cases k <;> try omega
  · have h := hc 7 (by decide) (by decide) (by decide)
    norm_num at h hw
    specialize h (by linarith)
    refine Or.inl ⟨rfl, rfl, ?_, ?_⟩ <;> norm_num [anchor, benchmark] <;>
      rcases hf with h | h <;> linarith
  · have h := hc 7 (by decide) (by decide) (by decide)
    norm_num at h hw
    specialize h (by linarith)
    exfalso
    rcases hf with h | h <;> linarith
  · norm_num at hw
    refine Or.inr ⟨rfl, rfl, hw, ?_, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩, Or.inr ⟨1 / 20, by norm_num [anchor], ?_, ?_⟩⟩
    all_goals
      norm_num [anchor, benchmark]
      rcases hf with h | h <;> linarith

end Erdos361.Reciprocal
