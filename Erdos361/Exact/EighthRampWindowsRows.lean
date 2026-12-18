module

public import Erdos361.Exact.EighthRampData
public import Erdos361.UpperBound.Rows.Row22.WindowRows
public import Erdos361.UpperBound.Rows.Row22.WindowInterpolation
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith

/-!
# Window inequalities on the order-eleven ramp at equality

The moving-window cells use three physical estimates. The estimates
are supplied as hypotheses, independently of the final comparison.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal.EighthRampWindows

open Shared Row22

/-- The inputs to the numerical window comparisons. -/
structure Inputs (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a s : ℝ) : Prop where
  mass : P s = (4 * s - 3 / 5) / 11
  lev : ∀ t, P t ≤ windowLev s t
  pair : ∀ {C lo : ℝ} {y : ℕ → ℕ} {Y : ℝ},
    (C, lo) ∈ T7.rampCells ∨ (C = 5 / 12 ∧ lo = 0) → lo ≤ a → IsActualPeriod U S y Y →
    ∀ u v, 0 ≤ u → 0 ≤ v → 2 * (u + v) ≤ 1 + Y → u + v - 3 * Y / 2 ≤ C →
      windowMass P Y u + windowMass P Y v ≤ Y / 2
  half : ∀ {Y u v : ℝ} {y : ℕ → ℕ} {q : ℕ}, IsActualPeriod U S y Y → 0 ≤ u → 0 ≤ v →
    2 * (u + v) ≤ 1 + Y → (q = 11 ∨ q = 13) →
    (q = 13 → 2 * u - Y ≤ 1 - 2 * s ∨ 2 * v - Y ≤ 1 - 2 * s) →
    windowMass P Y u + windowMass P Y v ≤ Y / 2 + Y / (2 * (q : ℝ))

/-- The scale intervals use the same endpoints as Row 22. -/
def StrictRange (lo hi : ℝ) : Prop :=
  ∀ (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a s : ℝ),
    StandingProfile U S P a → (∀ᶠ n in U, 420 ∣ n ∧ ¬ 11 ∣ n) → 91 / 240 ≤ s → s ≤ 27 / 70 →
    lo ≤ a → a ≤ hi → Inputs U S P a s → False

theorem join {lo mid hi : ℝ} (h₁ : StrictRange lo mid) (h₂ : StrictRange mid hi) :
    StrictRange lo hi := by
  intro U S P a s hP hclass hs₁ hs₂ hlo hhi
  rcases le_total a mid with h | h
  · exact h₁ U S P a s hP hclass hs₁ hs₂ hlo h
  · exact h₂ U S P a s hP hclass hs₁ hs₂ h hhi

/-- Pair two blocks of k consecutive windows using k times the
least period. -/
theorem block {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s C lo τ : ℝ} (k i j : ℕ) (hk : 0 < k)
    (hP : StandingProfile U S P a) (h : Inputs U S P a s)
    (hcell : (C, lo) ∈ T7.rampCells ∨ (C = 5 / 12 ∧ lo = 0)) (hlo : lo ≤ a)
    (hi : 0 ≤ windowHeight τ a i) (hj : 0 ≤ windowHeight τ a j)
    (hbud : 2 * (windowHeight τ a i + windowHeight τ a j) ≤ 1 + (k : ℝ) * a)
    (htail : windowHeight τ a i + windowHeight τ a j - 3 * ((k : ℝ) * a) / 2 ≤ C)
    (ha : 0 < a) :
    (P (windowHeight τ a i) - P (windowHeight τ a (i + k))) +
      (P (windowHeight τ a j) - P (windowHeight τ a (j + k))) ≤ ((k : ℝ) / 2) * a := by
  have hy := leastPositive_actualPeriod hP ha
  have hper : IsActualPeriod U S (fun n => k * leastPositive (S n)) ((k : ℝ) * a) :=
    ⟨hy.mem.mono fun n hn => by simpa [nsmul_eq_mul] using (S n).nsmul_mem hn k,
      by simpa only [Nat.cast_mul, mul_div_assoc] using hy.tendsto.const_mul (k : ℝ),
      mul_pos (Nat.cast_pos.mpr hk) ha⟩
  have h' := h.pair hcell hlo hper _ _ hi hj hbud htail
  rw [show (k : ℝ) * a / 2 = ((k : ℝ) / 2) * a by ring] at h'
  simpa only [windowMass, windowHeight_add] using h'

private theorem mix_lt {θ x y v : ℝ} (h₀ : 0 ≤ θ) (h₁ : θ ≤ 1)
    (hx : x < v) (hy : y < v) : θ * x + (1 - θ) * y < v := by
  rcases h₀.eq_or_lt with h | h
  · rw [← h]
    simpa using hy
  · linarith only [mul_lt_mul_of_pos_left hx h,
      mul_le_mul_of_nonneg_left hy.le (sub_nonneg.mpr h₁)]

/-- Strict corner bounds persist throughout the rectangle. -/
theorem strict_mix {θ η s v₀₀ v₀₁ v₁₀ v₁₁ : ℝ}
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1)
    (hs : s = θ * (91 / 240) + (1 - θ) * (27 / 70))
    (h₀₀ : v₀₀ < 1 / 12) (h₀₁ : v₀₁ < 1 / 12) (h₁₀ : v₁₀ < 3 / 35) (h₁₁ : v₁₁ < 3 / 35) :
    rectangleMix θ η v₀₀ v₀₁ v₁₀ v₁₁ < (4 * s - 3 / 5) / 11 := by
  have hx := mix_lt hη₀ hη₁ h₀₀ h₀₁
  have hy := mix_lt hη₀ hη₁ h₁₀ h₁₁
  rw [hs, rectangleMix]
  rcases hθ₀.eq_or_lt with h | h
  · rw [← h]
    linarith
  · linarith only [mul_lt_mul_of_pos_left hx h,
      mul_le_mul_of_nonneg_left hy.le (sub_nonneg.mpr hθ₁)]

theorem strict_cost {x y v : ℝ} (h₁ : x ≤ y) (h₂ : y < v) : x < v := h₁.trans_lt h₂

theorem strict_sum {x y v w : ℝ} (h₁ : x ≤ y) (h₂ : v < w) : x + v < y + w :=
  add_lt_add_of_le_of_lt h₁ h₂

theorem finish {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}
    (h : Inputs U S P a s) (hlt : P s < (4 * s - 3 / 5) / 11) : False :=
  h.mass.not_lt hlt

end Erdos361.Reciprocal.EighthRampWindows
