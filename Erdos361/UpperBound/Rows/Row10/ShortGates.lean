module

public import Erdos361.UpperBound.Rows.Row10.ShortHigh
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # The short-prefix conductor gates for the order-five comparison -/

@[expose] public section

namespace Erdos361.Row10

/-- The minimum required mass below the short cutoff after subtracting the high-part cap. -/
noncomputable def shortMass (c : ℝ) : ℝ := 2 / 5 * c - 1 / 20 - shortHighCap c

/-- The conductor ceilings for the nondividing orders that survive the short-prefix tests. -/
noncomputable def shortCeiling (c : ℝ) (d : ℕ) : ℝ :=
  if d = 4 then 2 * shortCutoff c else if d = 5 then 3 / 22 else (12 - (d : ℝ)) / 66

/-- The affine formulas at cutoff at most `3/8`. -/
private theorem short_first {c : ℝ} (hc : c ≤ 3 / 8) :
    shortCutoff c = 1 / 8 ∧ shortMass c = 2 / 5 * c - 2 / 15 := by
  unfold shortCutoff shortMass shortHighCap
  rw [min_eq_left (by linarith), max_eq_left (by linarith)]
  constructor <;> linarith

/-- The affine formulas at cutoff at least `3/8`. -/
private theorem short_later {c : ℝ} (hc : 3 / 8 ≤ c) :
    shortCutoff c = 1 / 2 - c ∧ shortMass c = 7 / 60 - 4 / 15 * c := by
  unfold shortCutoff shortMass shortHighCap
  rw [min_eq_right (by linarith), max_eq_right (by linarith)]
  constructor <;> linarith

/-- The short threshold is positive and forms a valid packing gate for the Lev type. -/
theorem shortMass_pos_and_cutoff_le {c : ℝ} (hcl : 53 / 144 ≤ c) (hch : c ≤ 9 / 22) :
    0 < shortMass c ∧ shortCutoff c ≤ 12 * shortMass c := by
  rcases le_or_gt c (3 / 8) with hc | hc
  · obtain ⟨hA, hp⟩ := short_first hc
    rw [hA, hp]
    constructor <;> linarith
  · obtain ⟨hA, hp⟩ := short_later hc.le
    rw [hA, hp]
    constructor <;> linarith

/-- A short donor exceeding the threshold has `d k < 12`, and the two highest groups of
possible orders start beyond the first two cutoff strips. -/
theorem short_parameter_gate {c : ℝ} {d k : ℕ} (hcl : 53 / 144 ≤ c) (hch : c ≤ 9 / 22)
    (hgate : d * k * shortMass c < shortCutoff c) :
    d * k < 12 ∧ (9 ≤ d * k → 3 / 8 < c) ∧ (10 ≤ d * k → 2 / 5 < c) := by
  obtain ⟨hp, hcap⟩ := shortMass_pos_and_cutoff_le hcl hch
  have hdk : (d : ℝ) * k < 12 := lt_of_mul_lt_mul_right (hgate.trans_le hcap) hp.le
  refine ⟨by exact_mod_cast hdk, ?_, ?_⟩
  · intro hd
    by_contra! hc
    obtain ⟨hA, hp'⟩ := short_first hc
    have hreal : (9 : ℝ) ≤ (d : ℝ) * k := by exact_mod_cast hd
    linarith only [mul_le_mul_of_nonneg_right hreal hp.le, hgate, hA, hp', hcl]
  · intro hd
    by_contra! hc
    have hreal : (10 : ℝ) ≤ (d : ℝ) * k := by exact_mod_cast hd
    rcases le_or_gt c (3 / 8) with hc' | hc'
    · obtain ⟨hA, hp'⟩ := short_first hc'
      linarith only [mul_le_mul_of_nonneg_right hreal hp.le, hgate, hA, hp', hcl]
    · obtain ⟨hA, hp'⟩ := short_later hc'.le
      linarith only [mul_le_mul_of_nonneg_right hreal hp.le, hgate, hA, hp', hc]

/-- On the short band, any positive short donor of the admissible type has conductor strictly
below the target, including when its step divides six. -/
theorem short_conductor_lt_one {c m b : ℝ} {d k : ℕ}
    (hcl : 53 / 144 ≤ c) (hch : c ≤ 9 / 22) (hd : 1 ≤ d) (hk : 1 ≤ k)
    (hm : shortMass c < m) (hb : b ≤ shortCutoff c)
    (hspan : d * k * m ≤ b) (hspan' : b ≤ d * (k + 1) * m) :
    k * (2 * b - (k + 1) * d * m) < 1 := by
  obtain ⟨hp, -⟩ := shortMass_pos_and_cutoff_le hcl hch
  have hm0 := hp.trans hm
  have hdk0 : 0 < (d : ℝ) * k := by positivity
  have hd0 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hgate := (mul_lt_mul_of_pos_left hm hdk0).trans_le (hspan.trans hb)
  have hdk := (short_parameter_gate hcl hch hgate).1
  have hk12 : k < 12 := (Nat.le_mul_of_pos_left k hd).trans_lt hdk
  rcases le_or_gt k 7 with hk7 | hk7
  · have hb' : b ≤ 1 / 8 := hb.trans (min_le_left _ _)
    have hk0 : (0 : ℝ) ≤ k := by positivity
    have hkc : (k : ℝ) ≤ 7 := by exact_mod_cast hk7
    have hspan'' : b ≤ (k + 1) * d * m := by linarith
    have hleft := mul_le_mul_of_nonneg_left (show 2 * b - (k + 1) * d * m ≤ 1 / 8 by linarith) hk0
    linarith
  · have hdm : shortMass c < (d : ℝ) * m := hm.trans_le (le_mul_of_one_le_left hm0.le hd0)
    rcases le_or_gt c (3 / 8) with hc | hc
    · obtain ⟨hA, hp'⟩ := short_first hc
      rw [hA] at hb
      rw [hp'] at hdm
      interval_cases k <;> norm_num at * <;> linarith
    · obtain ⟨hA, hp'⟩ := short_later hc.le
      rw [hA] at hb
      rw [hp'] at hdm
      interval_cases k <;> norm_num at * <;> linarith

/-- The short-prefix Lev ceiling at any admissible step that does not divide six. -/
theorem short_conductor_le_ceiling {c m b : ℝ} {d k : ℕ}
    (hcl : 53 / 144 ≤ c) (hch : c ≤ 9 / 22) (hd : 1 ≤ d) (hk : 1 ≤ k) (hd6 : ¬ d ∣ 6)
    (hm : shortMass c < m) (hb : b ≤ shortCutoff c)
    (hspan : d * k * m ≤ b) (hspan' : b ≤ d * (k + 1) * m) :
    k * (2 * b - (k + 1) * d * m) ≤ shortCeiling c d ∧
      shortCeiling c d ≤ c ∧ 2 * c + shortCeiling c d ≤ 1 := by
  obtain ⟨hp, -⟩ := shortMass_pos_and_cutoff_le hcl hch
  have hm0 := hp.trans hm
  have hdk0 : 0 < (d : ℝ) * k := by positivity
  have hgate := (mul_lt_mul_of_pos_left hm hdk0).trans_le (hspan.trans hb)
  have hdk := (short_parameter_gate hcl hch hgate).1
  have hd4 : 4 ≤ d := by
    by_contra! hd'
    exact hd6 (by interval_cases d <;> decide)
  have hd12 : d < 12 := (Nat.le_mul_of_pos_right d hk).trans_lt hdk
  have hspan'' : b ≤ (k + 1) * d * m := by linarith
  have hAhi : shortCutoff c ≤ 1 / 8 := min_le_left _ _
  have hAhalf : shortCutoff c ≤ 1 / 2 - c := min_le_right _ _
  have hbound := mul_le_mul_of_nonneg_left (show 2 * b - (k + 1) * d * m ≤ shortCutoff c by linarith)
    (Nat.cast_nonneg (α := ℝ) k)
  by_cases he : d = 4
  · subst d
    have hk2 : (k : ℝ) ≤ 2 := by exact_mod_cast (show k ≤ 2 by omega)
    have hA0 : 0 ≤ shortCutoff c := ((mul_pos hdk0 hp).trans hgate).le
    change _ ≤ 2 * shortCutoff c ∧ 2 * shortCutoff c ≤ c ∧ 2 * c + 2 * shortCutoff c ≤ 1
    exact ⟨hbound.trans (mul_le_mul_of_nonneg_right hk2 hA0),
      by linarith [hAhi], by linarith [hAhalf]⟩
  by_cases he' : d = 5
  · subst d
    have hk2 : k ≤ 2 := by omega
    change _ ≤ 3 / 22 ∧ 3 / 22 ≤ c ∧ 2 * c + 3 / 22 ≤ 1
    refine ⟨?_, by linarith, by linarith⟩
    interval_cases k
    · norm_num at hbound ⊢
      linarith [hAhi]
    · rcases le_or_gt c (3 / 8) with hc | hc
      · obtain ⟨hA, hp'⟩ := short_first hc
        rw [hA] at hb
        rw [hp'] at hm
        norm_num at *
        linarith
      · obtain ⟨hA, hp'⟩ := short_later hc.le
        rw [hA] at hb
        rw [hp'] at hm
        norm_num at *
        linarith
  have hd7 : 7 ≤ d := by
    by_contra! hd'
    have : d = 6 := by omega
    subst d
    exact hd6 dvd_rfl
  have hk1 : k = 1 := by
    by_contra hne
    have hprod := Nat.mul_le_mul hd7 (show 2 ≤ k by omega)
    omega
  subst k
  simp [shortCeiling, he, he']
  have hdR : (7 : ℝ) ≤ d := by exact_mod_cast hd7
  refine ⟨?_, by linarith, by linarith⟩
  rcases le_or_gt c (3 / 8) with hc | hc
  · obtain ⟨hA, hp'⟩ := short_first hc
    rw [hA] at hb
    rw [hp'] at hm
    interval_cases d <;> norm_num at * <;> linarith
  · obtain ⟨hA, hp'⟩ := short_later hc.le
    rw [hA] at hb
    rw [hp'] at hm
    interval_cases d <;> norm_num at * <;> linarith

end Erdos361.Row10
