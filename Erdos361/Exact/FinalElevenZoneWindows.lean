module

public import Erdos361.UpperBound.General.Windows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Five window bounds below the packing region

Below the five-window cutoff, T5 and E2 force the two upper sides of
the Bx triangle. Above it, W5, E4 and E5 leave only B1 and B2.
-/

@[expose] public section

namespace Erdos361.Reciprocal

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

/-- Equality below the packing region forces one of three closed phase bands. -/
theorem final_eleven_zone_bands (hP : StandingProfile U S P a) (hs₀ : 61 / 140 ≤ s)
    (hs₁ : s < 4 / 9) (ha₀ : 2 / 25 ≤ a) (ha₁ : a < (18 - 24 * s) / 77)
    (heq : P s = (5 * s - 1) / 11) (hcap : WindowPairCap P a) :
    (a ≤ (24 * s - 7) / 44 ∧ a ≤ (15 - 20 * s) / 77) ∨
      ((20 * s - 4) / 55 ≤ a ∧ a ≤ (4 + 2 * s) / 55) ∨
      ((7 - 2 * s) / 66 ≤ a ∧ a ≤ (15 - 20 * s) / 66) := by
  have ha : 0 < a := by linarith
  have hs : 0 ≤ s := by linarith
  have hs' : s ≤ 1 / 2 := by linarith
  rcases le_or_gt a ((4 * s - 1) / 9) with hT | hT
  · have hleft : a ≤ (24 * s - 7) / 44 := by
      have h := (overlappingWindows hP ha hcap s 5 (by decide) hs hs'
        ((min_le_right _ _).trans (by push_cast; linarith))).2.1
      rw [min_eq_right (by push_cast; linarith)] at h
      push_cast at h
      linarith
    refine Or.inl ⟨hleft, ?_⟩
    have h := (overlappingWindows hP ha hcap s 4 (by decide) hs hs'
      ((min_le_right _ _).trans (by push_cast; linarith))).2.2 2
    dsimp only at h
    rw [min_eq_right (by push_cast; linarith), max_def] at h
    push_cast at h
    split_ifs at h <;> linarith
  have hW : (20 * s - 4) / 55 ≤ a := by
    have h := windowBound hP ha.le hcap s 5 (by linarith) (by push_cast; linarith)
      (by push_cast; linarith)
    push_cast at h
    linarith
  rcases le_or_gt a ((4 + 2 * s) / 55) with hB | hB
  · exact Or.inr (Or.inl ⟨hW, hB⟩)
  have hE : (7 - 2 * s) / 66 ≤ a := by
    have h := staggeredWindows hP ha hcap s 4 2 (by decide) hs' (by push_cast; linarith)
    push_cast at h
    simp only [max_def] at h
    split_ifs at h <;> linarith
  refine Or.inr (Or.inr ⟨hE, ?_⟩)
  have h := (overlappingWindows hP ha hcap s 3 (by decide) hs hs'
    ((min_le_right _ _).trans (by push_cast; linarith))).2.2 2
  dsimp only at h
  rw [min_eq_right (by push_cast; linarith), max_def] at h
  push_cast at h
  split_ifs at h <;> linarith

end Erdos361.Reciprocal
