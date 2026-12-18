module

public import Erdos361.UpperBound.General.Windows
import Erdos361.Exact.FinalElevenSeams
import Mathlib.Tactic.Linarith

/-!
# The six window bounds on the second order-eleven interval

At each of K = 8, 7, 6 the paired windows end at the cutoff or stop
earlier and leave a shell. Equality at the order-eleven bound then
forces one of the two closed bands G7 and G6 when s is below 4/9.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

/-- The two bounds for K windows, according to which cutoff is smaller. -/
private theorem window_alternatives (hP : StandingProfile U S P a)
    (hcap : WindowPairCap P a) (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1 / 2) (ha : 0 < a)
    (K : ℕ) (hK : 1 ≤ K) (hbottom : 1 ≤ (2 * (K : ℝ) + 5) * a) :
    4 * P s ≤ (K : ℝ) * a ∨ 4 * P s ≤ 4 * s - 1 - ((K : ℝ) - 1) * a := by
  have h := (overlappingWindows hP ha hcap s K hK hs₀ hs₁
    ((min_le_right _ _).trans (by linarith only [hbottom]))).2.1
  rcases min_choice s ((1 + (2 * (K : ℝ) - 1) * a) / 4) with hτ | hτ
  · rw [hτ] at h
    exact Or.inl (by linarith only [h])
  · rw [hτ] at h
    exact Or.inr (by linarith only [h])

/-- The eight-, seven- and six-window comparisons leave only G7 and G6. -/
private theorem final_eleven_window_bands (hP : StandingProfile U S P a) (hs₀ : 61 / 140 ≤ s)
    (hs₁ : s < 4 / 9) (ha₀ : 26 / 525 < a) (ha₁ : a ≤ 2 / 25)
    (heq : P s = (5 * s - 1) / 11) (hcap : WindowPairCap P a) :
    ((20 * s - 4) / 77 ≤ a ∧ a ≤ (24 * s - 7) / 55) ∨
      ((10 * s - 2) / 33 ≤ a ∧ a ≤ 2 / 25) := by
  have bounds := window_alternatives hP hcap (show 0 ≤ s by linarith only [hs₀])
    (by linarith only [hs₁]) (by linarith only [ha₀])
  -- W8 is strict. E8 puts the scale at or above half the target mass.
  have h₈ : (5 * s - 1) / 22 ≤ a := by
    have h := bounds 8 (by decide) (by push_cast; linarith only [ha₀])
    push_cast at h
    rcases h with h | h <;> linarith only [heq, hs₁, ha₀, h]
  -- W7 cannot tie below 4/9. E7 reaches the lower edge of G7.
  have h₇ : (20 * s - 4) / 77 ≤ a := by
    have h := bounds 7 (by decide) (by push_cast; linarith only [hs₀, h₈])
    push_cast at h
    rcases h with h | h <;> linarith only [heq, hs₁, h₈, h]
  rcases le_or_gt a ((24 * s - 7) / 55) with h | h
  · exact Or.inl ⟨h₇, h⟩
  -- Above G7, W6 is strict and E6 reaches G6.
  refine Or.inr ⟨?_, ha₁⟩
  have h₆ := bounds 6 (by decide) (by push_cast; linarith only [hs₀, h])
  push_cast at h₆
  rcases h₆ with h₆ | h₆ <;> linarith only [heq, h, h₆]

/-- The six window bounds and the two closed bands exclude equality up to scale 2/25. -/
theorem final_eleven_windows (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hs₀ : 61 / 140 ≤ s) (hs₁ : s < 4 / 9) (ha₀ : 26 / 525 < a) (ha₁ : a ≤ 2 / 25)
    (heq : P s = (5 * s - 1) / 11) (hcap : WindowPairCap P a) : False := by
  rcases final_eleven_window_bands hP hs₀ hs₁ ha₀ ha₁ heq hcap with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
  · exact final_eleven_G7 hP h420 hs₀ hs₁.le h₀ h₁ heq hcap
  · exact final_eleven_G6 hP h420 hs₀ hs₁.le h₀ h₁ heq hcap

end Erdos361.Reciprocal
