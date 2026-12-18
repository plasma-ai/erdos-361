module

public import Erdos361.UpperBound.Anchors.A4.Upper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Rank comparisons for A4, piece U

The five-slot and four-slot words supply support ranks, with the short support packed into
width `b - 3 a`. The comparisons below handle all admissible orders on multiples of 420. -/

@[expose] public section

namespace Erdos361.Reciprocal

open A4

/-- Five-slot ranks and the physical width exclude equality. -/
theorem fifths_bridge_not_fiveRanks {a b X Z V : ℝ} {e r₁ r₂ : ℕ}
    (ha₁ : 1 / 9 ≤ a) (ha₂ : a ≤ 17 / 150) (hblo : (1 + 5 * a) / 4 < b)
    (hb : b ≤ 59 / 140) (hm : 1 / 10 ≤ X + Z + V) (hL : 2 * X + V ≤ a)
    (hR : X + 2 * Z ≤ a) (he : 8 ≤ e) (he₀ : ¬ e ∣ 420)
    (hcontain : r₂ ≤ r₁) (hrank : r₁ + 4 * r₂ ≤ e + 3)
    (h₈ : e = 8 → r₂ ≤ 1) (hZ : e * Z ≤ r₁ * a)
    (hV : e * V ≤ r₂ * (b - 3 * a)) : False := by
  set w := b - 3 * a
  have hw : 0 < w := by linarith
  have hwa : w ≤ a := by linarith
  have ha : 0 < a := by linarith
  have he' : (0 : ℝ) < e := by exact_mod_cast (show 0 < e by omega)
  have hVlow : 2 / 15 - a ≤ V := by linarith
  rcases Nat.lt_or_ge e 16 with hsmall | hlarge
  · have hs : 13 * r₂ ≤ 3 * e := by
      rcases small_orders he hsmall he₀ with rfl | rfl | rfl | rfl
      · have := h₈ rfl
        omega
      · omega
      · omega
      · omega
    have hs' : 13 * (r₂ : ℝ) ≤ 3 * (e : ℝ) := by exact_mod_cast hs
    have hwidth := mul_le_mul_of_nonneg_right hs' hw.le
    have hmul : (e : ℝ) * (13 * V) ≤ e * (3 * w) := by linarith
    have hmass := le_of_mul_le_mul_left hmul he'
    linarith
  · have hlarge' : (16 : ℝ) ≤ e := by exact_mod_cast hlarge
    have hrank' : (r₁ : ℝ) + 4 * r₂ ≤ (e : ℝ) + 3 := by exact_mod_cast hrank
    have h₁ := mul_le_mul_of_nonneg_left hZ hw.le
    have h₂ := mul_le_mul_of_nonneg_left hV (show 0 ≤ 4 * a by linarith)
    have h₃ := mul_le_mul_of_nonneg_right hrank' (mul_nonneg ha.le hw.le)
    have h₄ := mul_nonneg (show 0 ≤ (e : ℝ) - 16 by linarith) (mul_nonneg ha.le hw.le)
    have hup : w * Z + 4 * a * V ≤ 19 / 16 * a * w := by
      apply le_of_mul_le_mul_left _ he'
      linarith
    have hZlow : 1 / 10 - a / 2 - V / 2 ≤ Z := by linarith
    have h₅ := mul_le_mul_of_nonneg_left hZlow hw.le
    have h₆ := mul_le_mul_of_nonneg_left hVlow (show 0 ≤ 4 * a - w / 2 by linarith)
    have h₇ := mul_le_mul_of_nonneg_right (show 5 / 17 * a ≤ 1 / 30 by linarith) hw.le
    have h₈' := mul_le_mul_of_nonneg_left (show 14 / 57 * w ≤ 2 / 15 - a by linarith) ha.le
    have h₉ : 0 < a * w := mul_pos ha hw
    linarith

/-- Four-slot ranks and the physical width exclude equality, including order eleven. -/
theorem fifths_bridge_not_fourRanks {a b X Z V : ℝ} {e r₀ r₁ r₂ : ℕ}
    (ha₁ : 1 / 9 ≤ a) (ha₂ : a < 7 / 60) (hblo : (1 + 5 * a) / 4 < b)
    (hb : b ≤ 59 / 140) (hm : 1 / 10 ≤ X + Z + V) (hL : 2 * X + V ≤ a)
    (hR : X + 2 * Z ≤ a) (hsplit : 4 * b - 1 - 6 * a ≤ 0 ∨ 17 / 150 ≤ a)
    (he : 8 ≤ e) (he₀ : ¬ e ∣ 420) (hcontain₁ : r₂ ≤ r₁) (hcontain₀ : r₁ ≤ r₀)
    (hrank : r₀ + r₁ + 2 * r₂ ≤ e + 2) (h₈ : e = 8 → r₂ ≤ 1)
    (hX : e * (X - max 0 (4 * b - 1 - 6 * a)) ≤ r₀ * a) (hZ : e * Z ≤ r₁ * a)
    (hV : e * V ≤ r₂ * (b - 3 * a)) : False := by
  set w := b - 3 * a
  set g := max 0 (4 * b - 1 - 6 * a)
  have hw : 0 < w := by linarith
  have hwa : w ≤ a := by linarith
  have ha : 0 < a := by linarith
  have he' : (0 : ℝ) < e := by exact_mod_cast (show 0 < e by omega)
  have hVlow : 2 / 15 - a ≤ V := by linarith
  rcases Nat.lt_or_ge e 16 with hsmall | hlarge
  · have hsmallRank : 13 * r₂ ≤ 3 * e ∨ (e = 11 ∧ r₁ = 3 ∧ r₂ = 3) := by
      rcases small_orders he hsmall he₀ with rfl | rfl | rfl | rfl
      · have := h₈ rfl
        omega
      · omega
      · omega
      · omega
    rcases hsmallRank with hr | ⟨rfl, rfl, rfl⟩
    · have hr' : 13 * (r₂ : ℝ) ≤ 3 * (e : ℝ) := by exact_mod_cast hr
      have hwidth := mul_le_mul_of_nonneg_right hr' hw.le
      have hmul : (e : ℝ) * (13 * V) ≤ e * (3 * w) := by linarith
      have hmass := le_of_mul_le_mul_left hmul he'
      linarith
    · norm_num at hZ hV
      linarith
  · have hlarge' : (16 : ℝ) ≤ e := by exact_mod_cast hlarge
    have hrank' : (r₀ : ℝ) + r₁ + 2 * r₂ ≤ (e : ℝ) + 2 := by exact_mod_cast hrank
    have h₁ := mul_le_mul_of_nonneg_left hX hw.le
    have h₂ := mul_le_mul_of_nonneg_left hZ hw.le
    have h₃ := mul_le_mul_of_nonneg_left hV (show 0 ≤ 2 * a by linarith)
    have h₄ := mul_le_mul_of_nonneg_right hrank' (mul_nonneg ha.le hw.le)
    have h₅ := mul_nonneg (show 0 ≤ (e : ℝ) - 16 by linarith) (mul_nonneg ha.le hw.le)
    have hup : w * (X + Z) + 2 * a * V ≤ 9 / 8 * a * w + w * g := by
      apply le_of_mul_le_mul_left _ he'
      linarith
    have h₆ := mul_le_mul_of_nonneg_left hm hw.le
    have h₇ := mul_le_mul_of_nonneg_left hVlow (show 0 ≤ 2 * a - w by linarith)
    have h₈' := mul_le_mul_of_nonneg_right (show 7 / 10 * a ≤ a - 1 / 30 by linarith) hw.le
    have h₉ : 0 < a * w := mul_pos ha hw
    rcases le_or_gt (4 * b - 1 - 6 * a) 0 with hχ | hχ
    · have hg : g = 0 := max_eq_left hχ
      have h₁₀ := mul_le_mul_of_nonneg_left (show 7 / 30 * w ≤ 2 / 15 - a by linarith) ha.le
      rw [hg, mul_zero, add_zero] at hup
      linarith
    · have hg : g = 4 * b - 1 - 6 * a := max_eq_right hχ.le
      have ha' : 17 / 150 ≤ a := hsplit.resolve_left hχ.not_ge
      have h₁₀ := mul_le_mul_of_nonneg_left (show 8 / 33 * w ≤ 2 / 15 - a by linarith) ha.le
      have h₁₁ := mul_le_mul_of_nonneg_right (show g ≤ 6 / 119 * a by linarith) hw.le
      linarith

end Erdos361.Reciprocal
