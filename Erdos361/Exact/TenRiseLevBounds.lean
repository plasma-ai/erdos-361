module

public import Erdos361.Exact.TenRiseData
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Lev bounds for the rising three-band interval

For two windows every possible Lev type is excluded. For three windows
only the first block of step one survives. Its tenfold and elevenfold
intervals bound both endpoints of the first cluster.
-/

@[expose] public section

namespace Erdos361.Reciprocal

variable {d j : ℕ} {a p w : ℝ}

/-- The open Lev intervals miss the target on compatible lattices and
the reflection of the dense tail on every lattice. -/
def TenRiseLev (d j : ℕ) (a p w : ℝ) : Prop :=
  ∀ h : ℕ, 2 * j ≤ h →
    let L := h * a + 2 * j * w - j * (j + 1) * d * p
    let R := h * a + (h - 2 * (j : ℝ)) * w + j * (j + 1) * d * p
    (d ∣ h → d ∣ 420 → L < 1 → R ≤ 1) ∧
    (L < 1 - 921 / 3080 → R ≤ 1 - 921 / 3080)

theorem ten_rise_lev_two (ha : 33 / 280 ≤ a) (hb : a < (1 - 921 / 3080) / 5)
    (hp : (3 * (3 / 56) - a) / 2 ≤ p) (hw : w ≤ 921 / 3080 - 2 * a)
    (hd : 1 ≤ d) (hj : 1 ≤ j) (hpack : d * j * p ≤ w)
    (hwidth : w ≤ d * (j + 1) * p) (hlev : TenRiseLev d j a p w) : False := by
  have hdj : d * j ≤ 2 := by
    by_contra! h
    have h₃ : (3 : ℝ) ≤ (d : ℝ) * j := by exact_mod_cast (show 3 ≤ d * j by omega)
    linarith [mul_le_mul_of_nonneg_right h₃ (show 0 ≤ p by linarith)]
  have hd' : d ≤ 2 := (Nat.le_mul_of_pos_right d hj).trans hdj
  rcases (show d = 1 ∨ d = 2 by omega) with rfl | rfl
  · rw [one_mul] at hdj
    rcases (show j = 1 ∨ j = 2 by omega) with rfl | rfl
    · have h₇ := (hlev 7 (by decide)).1 (by decide) (by decide)
      have h₈ := (hlev 8 (by decide)).1 (by decide) (by decide)
      have h₅ := (hlev 5 (by decide)).2
      norm_num at hpack hwidth h₇ h₈ h₅
      specialize h₇ (by linarith)
      have hlo : 1 ≤ 8 * a + 2 * w - 2 * p := by
        by_contra! h
        linarith [h₈ h]
      linarith [h₅ (by linarith)]
    · have h₇ := (hlev 7 (by decide)).1 (by decide) (by decide)
      norm_num at hpack hwidth h₇
      linarith [h₇ (by linarith)]
  · obtain rfl : j = 1 := by omega
    have h₅ := (hlev 5 (by decide)).2
    norm_num at hpack hwidth h₅
    linarith [h₅ (by linarith)]

/-- Constraints retained from the surviving block. -/
def TenRiseBlock (a p w : ℝ) : Prop :=
  3 / 56 - a / 2 ≤ p ∧ p ≤ w ∧ 10 * a + 8 * w + 2 * p ≤ 1 ∧
    1 ≤ 11 * a + 2 * w - 2 * p

theorem ten_rise_lev_three (ha : 5 / 56 ≤ a) (hb : a ≤ 921 / 3080 / 3)
    (hp : 3 / 56 - a / 2 ≤ p) (hw : w ≤ 921 / 3080 - 3 * a)
    (hd : 1 ≤ d) (hj : 1 ≤ j) (hpack : d * j * p ≤ w)
    (hwidth : w ≤ d * (j + 1) * p) (hlev : TenRiseLev d j a p w) :
    d = 1 ∧ j = 1 ∧ TenRiseBlock a p w := by
  have hdj : d * j ≤ 3 := by
    by_contra! h
    have h₄ : (4 : ℝ) ≤ (d : ℝ) * j := by exact_mod_cast (show 4 ≤ d * j by omega)
    linarith [mul_le_mul_of_nonneg_right h₄ (show 0 ≤ p by linarith)]
  have hd₃ := (Nat.le_mul_of_pos_right d hj).trans hdj
  have hj₃ := (Nat.le_mul_of_pos_left j hd).trans hdj
  have htypes : d = 1 ∧ j = 1 ∨ d = 1 ∧ j = 2 ∨ d = 1 ∧ j = 3 ∨
      d = 2 ∧ j = 1 ∨ d = 3 ∧ j = 1 := by
    interval_cases d <;> interval_cases j <;> omega
  rcases htypes with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have h₁₀ := (hlev 10 (by decide)).1 (by decide) (by decide)
    have h₁₁ := (hlev 11 (by decide)).1 (by decide) (by decide)
    norm_num at hpack hwidth h₁₀ h₁₁
    specialize h₁₀ (by linarith)
    refine ⟨rfl, rfl, hp, hpack, h₁₀, ?_⟩
    by_contra! h
    linarith [h₁₁ h]
  · have h₁₀ := (hlev 10 (by decide)).1 (by decide) (by decide)
    norm_num at hpack hwidth h₁₀
    linarith [h₁₀ (by linarith)]
  · have h₁₀ := (hlev 10 (by decide)).1 (by decide) (by decide)
    norm_num at hpack hwidth h₁₀
    linarith [h₁₀ (by linarith)]
  · have h₁₀ := (hlev 10 (by decide)).1 (by decide) (by decide)
    norm_num at hpack hwidth h₁₀
    linarith [h₁₀ (by linarith)]
  · have h₉ := (hlev 9 (by decide)).1 (by decide) (by decide)
    norm_num at hpack hwidth h₉
    linarith [h₉ (by linarith)]

theorem ten_rise_block_bounds (h : TenRiseBlock a p w) :
    997 / 11000 ≤ a ∧ a ≤ 1022 / 11000 ∧ 1089 / 11000 ≤ a + w ∧ a + w ≤ 1104 / 11000 := by
  obtain ⟨hp, hpack, h₁₀, h₁₁⟩ := h
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

end Erdos361.Reciprocal
