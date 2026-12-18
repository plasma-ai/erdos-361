module

public import Erdos361.UpperBound.General.Windows
public import Erdos361.Exact.FinalModElevenPrime
import Erdos361.Exact.FinalModElevenCap
import Mathlib.Tactic.Linarith

/-!
# The full window pair cap on the second order-eleven interval

At positive least scale the zero label cannot be full. This excludes
the exceptional conductor at equality. From scale 26/525 onwards the
last Row 24 cell covers the whole pair budget with room to spare.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

/-- A positive minimum leaves a gap in the zero label. -/
theorem final_eleven_no_tail (hP : StandingProfile U S P a) (hs₀ : 61 / 140 ≤ s)
    (hs₁ : s ≤ 4 / 9) (heq : P s = (5 * s - 1) / 11) (ha : 0 < a) :
    ¬ LabelTail U S 11 0 (1 - 2 * s) := by
  intro htail
  have hs : 0 < s := by linarith only [hs₀]
  obtain ⟨μ, lam, hL⟩ := exists_labelProfile U (S := S) (s := s) hs.le 11
  have hfull := final_eleven_conductor hP hL hs₀ hs₁ heq htail
  have hwidth := labelMass_le_width (by decide) hP hs.le hL 0
  rw [hfull] at hwidth
  exact (max_lt hs (sub_lt_self s ha)).not_ge hwidth

/-- The last cell covers all admissible pairs, including at both endpoints in `s`. -/
theorem final_eleven_windowPairCap (hP : StandingProfile U S P a)
    (h420 : ∀ᶠ n in U, 420 ∣ n) (hs₀ : 61 / 140 ≤ s) (hs₁ : s ≤ 4 / 9)
    (heq : P s = (5 * s - 1) / 11) (ha : 26 / 525 ≤ a) : WindowPairCap P a := by
  have hNo := final_eleven_no_tail hP hs₀ hs₁ heq (by linarith only [ha])
  have hcell : ((47 / 100 : ℝ), (9 / 500 : ℝ)) ∈ Row24.capCells := by
    simp [Row24.capCells]
  intro u v hu hv huv
  exact final_eleven_cap hP h420 hs₀ hs₁ heq hNo hcell (by linarith only [ha]) u v hu hv huv
    (by linarith only [ha, huv])

end Erdos361.Reciprocal
