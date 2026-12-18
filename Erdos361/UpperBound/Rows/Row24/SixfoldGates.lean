module

public import Erdos361.UpperBound.Shared.Basic
import Mathlib.Tactic.Linarith

/-! # Row 24: the donor choices in the sixfold region

The cells select the shorter of the prefix cutoff and the sixfold budget cutoff. The
projection loss and the vacancy split are affine on each cell. The two cells on either side of
the step-two boundary can share their donor choice.
-/

@[expose] public section

namespace Erdos361.Row24

/-- The lower bound on the mass of the prefix through `s - 2a`. -/
noncomputable def sixfoldDonorFloor (a s : ℝ) : ℝ := 4 / 3 * ((5 * s - 1) / 11) - a

/-- The upper bound on the mass of the donor tail in the light case. -/
def sixfoldTailCap (a s q v : ℝ) : ℝ := s - 2 * a - q - v

/-- The even-donor span comparison from Freiman and omission of the sixfold block. -/
def SixfoldEvenComparison (a s ε p τ : ℝ) : Prop :=
  3 * a / 4 + min (2 * (a / 3 + ε - p)) (1 / 4 - 3 * a / 2 - p) / 4 + τ ≤ (5 * s - 1) / 11

private theorem even_comparison_freiman {a s ε p τ : ℝ}
    (h : 3 * a / 4 + 2 * (a / 3 + ε - p) / 4 + τ ≤ (5 * s - 1) / 11) :
    SixfoldEvenComparison a s ε p τ := by
  unfold SixfoldEvenComparison
  linarith only [h, min_le_left (2 * (a / 3 + ε - p)) (1 / 4 - 3 * a / 2 - p)]

private theorem even_comparison_omission {a s ε p τ : ℝ}
    (h : 3 * a / 4 + (1 / 4 - 3 * a / 2 - p) / 4 + τ ≤ (5 * s - 1) / 11) :
    SixfoldEvenComparison a s ε p τ := by
  unfold SixfoldEvenComparison
  linarith only [h, min_le_right (2 * (a / 3 + ε - p)) (1 / 4 - 3 * a / 2 - p)]

/-- The endpoint and tail gates used by a donor of step two. -/
structure SixfoldEvenGates (a s q ε v : ℝ) : Prop where
  holeLeft : (1 - 6 * a) / 6 < 1 / 2 - s
  holeRight : 1 / 2 - a < s
  budget : 2 * s + (q - a) < 1
  tail : (q = s - 2 * a ∧ SixfoldEvenComparison a s ε (sixfoldDonorFloor a s) 0) ∨
    (4 * a + (q - a) + 2 * (s - 2 * a) < 1 ∧
      ((1 ≤ 6 * a + 12 * (sixfoldDonorFloor a s - sixfoldTailCap a s q v) + q ∧
          6 * a + (q - a) + (s - 2 * a) < 1 ∧
          SixfoldEvenComparison a s ε (sixfoldDonorFloor a s - (s - 2 * a - q) / 2)
            ((s - 2 * a - q) / 2)) ∨
        SixfoldEvenComparison a s ε (sixfoldDonorFloor a s - sixfoldTailCap a s q v)
          (sixfoldTailCap a s q v) ∨
        (1 / 2 - 2 * a - q ≤ 3 * (sixfoldDonorFloor a s - sixfoldTailCap a s q v) + sixfoldDonorFloor a s ∧
          SixfoldEvenComparison a s ε (sixfoldDonorFloor a s) 0)))

/-- The affine gates for the donor cutoff, projection loss, tail split and step types. -/
structure SixfoldDonorGates (a s q ε v : ℝ) : Prop where
  cutoff_gt : a < q
  cutoff_le : q ≤ s - 2 * a
  budget : 6 * q ≤ 1 + a
  loss_nonneg : 0 ≤ ε
  loss : 2 * q - 3 * a ≤ ε
  vacancy_nonneg : 0 ≤ v
  vacancy_le : 3 * v ≤ s - 2 * a - q
  rank : 2 * (q - a) ≤ 9 * (sixfoldDonorFloor a s - sixfoldTailCap a s q v)
  freiman : a + 3 * ε ≤ 9 * (sixfoldDonorFloor a s - sixfoldTailCap a s q v)
  span : q - a ≤ 5 * (sixfoldDonorFloor a s - sixfoldTailCap a s q v)
  stepOneLeft : 7 * a + (q - a) < 1
  stepOneRight : 1 / 7 ≤ a + sixfoldDonorFloor a s
  stepOneTail : q = s - 2 * a ∨
    (6 * a + (a / 3 + ε - (sixfoldDonorFloor a s - sixfoldTailCap a s q v)) + (s - 2 * a) ≤ 1 ∧
      1 ≤ 6 * a + 6 * (sixfoldDonorFloor a s - sixfoldTailCap a s q v) + q)
  blockSixLeft : 6 * a + (q - a) < 1
  stepThree : 1 ≤ 6 * a + 18 * (sixfoldDonorFloor a s - sixfoldTailCap a s q v)
  stepFour : q - a ≤ 4 * (sixfoldDonorFloor a s - sixfoldTailCap a s q v) ∨
    ((q - a) / 4 + 3 * (s - 2 * a - q) / 4 ≤ sixfoldDonorFloor a s ∧
      6 * a + 2 * (q - a) - 8 * (sixfoldDonorFloor a s - sixfoldTailCap a s q v) + (s - 2 * a) < 1 ∧
      1 ≤ 6 * a + 24 * (sixfoldDonorFloor a s - sixfoldTailCap a s q v) + q)
  heavy : v = 0 ∨
    (1 - 3 * (s - 2 * a) + 3 * v ≤ 10 / 23 ∧
      s - 1 + 3 * q + 3 * v ≤ (5 * s - 1) / 11 - 3 / 28)
  even : SixfoldEvenGates a s q ε v

/-- Every point of the sixfold region has a donor choice satisfying its affine gates. -/
theorem sixfold_donor_choices {a s : ℝ} (hs₀ : 61 / 140 ≤ s) (hs₁ : s ≤ 2468 / 5575)
    (ha₀ : 17 / 15 * ((5 * s - 1) / 11) ≤ a) (ha₁ : a ≤ 17 / 133) :
    ∃ q ε v : ℝ, SixfoldDonorGates a s q ε v := by
  rcases le_or_gt (6 * s) (1 + 13 * a) with hb | hb
  · rcases le_or_gt (2 * s) (7 * a) with he | he
    · refine ⟨s - 2 * a, 0, 0,
        ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, Or.inl rfl,
          ?_, ?_, Or.inl ?_, Or.inl rfl,
          ⟨?_, ?_, ?_, Or.inl ⟨rfl, even_comparison_omission ?_⟩⟩⟩⟩ <;>
        (try simp only [sixfoldDonorFloor, sixfoldTailCap]) <;> linarith
    · refine ⟨s - 2 * a, 2 * s - 7 * a, 0,
        ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, Or.inl rfl,
          ?_, ?_, Or.inl ?_, Or.inl rfl,
          ⟨?_, ?_, ?_, Or.inl ⟨rfl, even_comparison_freiman ?_⟩⟩⟩⟩ <;>
        (try simp only [sixfoldDonorFloor, sixfoldTailCap]) <;> linarith
  rcases le_or_gt (1 / 8) a with he | he
  · rcases le_or_gt (2 * s) (7 * a) with h | h
    · refine ⟨(1 + a) / 6, 0, 0,
        ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩,
          ?_, ?_, Or.inl ?_, Or.inl rfl,
          ⟨?_, ?_, ?_, Or.inr ⟨?_, Or.inr (Or.inl (even_comparison_freiman ?_))⟩⟩⟩⟩ <;>
        (try simp only [sixfoldDonorFloor, sixfoldTailCap]) <;> linarith
    · refine ⟨(1 + a) / 6, 0, 0,
        ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩,
          ?_, ?_, Or.inl ?_, Or.inl rfl,
          ⟨?_, ?_, ?_, Or.inr ⟨?_, Or.inr (Or.inl (even_comparison_omission ?_))⟩⟩⟩⟩ <;>
        (try simp only [sixfoldDonorFloor, sixfoldTailCap]) <;> linarith
  rcases le_or_gt (13 * (6 * s + 1) / 385) a with hv | hv
  · rcases le_or_gt (4 * s - 1) (6 * a) with hD | hD
    · refine ⟨(1 + a) / 6, (1 - 8 * a) / 3, 0,
        ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩,
          ?_, ?_, Or.inl ?_, Or.inl rfl,
          ⟨?_, ?_, ?_, Or.inr ⟨?_, Or.inr (Or.inl (even_comparison_freiman ?_))⟩⟩⟩⟩ <;>
        (try simp only [sixfoldDonorFloor, sixfoldTailCap]) <;> linarith
    · refine ⟨(1 + a) / 6, (1 - 8 * a) / 3, 0,
        ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩,
          ?_, ?_, Or.inr ⟨?_, ?_, ?_⟩, Or.inl rfl,
          ⟨?_, ?_, ?_, Or.inr ⟨?_, Or.inr (Or.inr ⟨?_, even_comparison_freiman ?_⟩)⟩⟩⟩⟩ <;>
        (try simp only [sixfoldDonorFloor, sixfoldTailCap]) <;> linarith
  refine ⟨(1 + a) / 6, (1 - 8 * a) / 3,
    ((5 * s - 1) / 11 - 3 / 28 - s + 1 - 3 * ((1 + a) / 6)) / 3,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩,
      ?_, ?_, Or.inl ?_, Or.inr ⟨?_, ?_⟩,
      ⟨?_, ?_, ?_, Or.inr ⟨?_, Or.inl ⟨?_, ?_, even_comparison_omission ?_⟩⟩⟩⟩⟩ <;>
    (try simp only [sixfoldDonorFloor, sixfoldTailCap]) <;> linarith

end Erdos361.Row24
