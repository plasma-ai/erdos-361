module

public import Erdos361.UpperBound.Rows.Row24.SixfoldGates
import Mathlib.Tactic.Linarith

/-!
# Strict comparisons for the first switch

At equality, choose the donor just below the sixfold budget. The vacancy
allowance keeps the span strictly below four times the donor mass.
-/

@[expose] public section

namespace Erdos361.Reciprocal

open Row24

/-- The strict margins needed when the short prefix attains its lower bound. -/
structure FinalElevenGates (a s q ε v : ℝ) : Prop extends SixfoldDonorGates a s q ε v where
  gap : v = 0 ∨ 1 - 3 * (s - 2 * a) + 3 * v < 3 / 7 ∧ s < 1 - 3 * q - 3 * v
  width : q - a < 4 * (1 / 7 - a - sixfoldTailCap a s q v)
  loss_lt : a + 3 * ε < 9 * (1 / 7 - a - sixfoldTailCap a s q v)
  triple : 1 < 6 * a + 18 * (1 / 7 - a - sixfoldTailCap a s q v)
  left : 6 * a + (q - a) + (s - 2 * a) < 1
  right : 1 < 6 * a + 6 * (1 / 7 - a - sixfoldTailCap a s q v) + q
  even_lt : 3 * a / 4 + (1 / 4 - 3 * a / 2 - (1 / 7 - a - (s - 2 * a - q) / 2)) / 4 +
    (s - 2 * a - q) / 2 < 3 / 28

private theorem gates_of_strict {a s q ε v : ℝ} (hs : s = 61 / 140)
    (ha : 17 / 140 ≤ a) (ha' : a ≤ 17 / 133)
    (hq : a < q) (ht : q ≤ s - 2 * a) (hb : 6 * q ≤ 1 + a)
    (he : 0 ≤ ε) (he' : 2 * q - 3 * a ≤ ε)
    (hv : 0 ≤ v) (hv' : 3 * v ≤ s - 2 * a - q)
    (hg : v = 0 ∨ 1 - 3 * (s - 2 * a) + 3 * v < 3 / 7 ∧ s < 1 - 3 * q - 3 * v)
    (hw : q - a < 4 * (1 / 7 - a - sixfoldTailCap a s q v))
    (hl : a + 3 * ε < 9 * (1 / 7 - a - sixfoldTailCap a s q v))
    (h₃ : 1 < 6 * a + 18 * (1 / 7 - a - sixfoldTailCap a s q v))
    (h₁ : 6 * a + (q - a) + (s - 2 * a) < 1)
    (h₂ : 1 < 6 * a + 6 * (1 / 7 - a - sixfoldTailCap a s q v) + q)
    (hcmp : 3 * a / 4 + (1 / 4 - 3 * a / 2 - (1 / 7 - a - (s - 2 * a - q) / 2)) / 4 +
      (s - 2 * a - q) / 2 < 3 / 28) : FinalElevenGates a s q ε v := by
  have hf : sixfoldDonorFloor a s = 1 / 7 - a := by unfold sixfoldDonorFloor; linarith
  have hheavy : v = 0 ∨ 1 - 3 * (s - 2 * a) + 3 * v ≤ 10 / 23 ∧
      s - 1 + 3 * q + 3 * v ≤ (5 * s - 1) / 11 - 3 / 28 := by
    rcases hg with h | ⟨h, h'⟩
    · exact Or.inl h
    · exact Or.inr ⟨by linarith, by linarith⟩
  have hc : SixfoldEvenComparison a s ε (sixfoldDonorFloor a s - (s - 2 * a - q) / 2)
      ((s - 2 * a - q) / 2) := by
    let p := sixfoldDonorFloor a s - (s - 2 * a - q) / 2
    unfold SixfoldEvenComparison
    have h := min_le_right (2 * (a / 3 + ε - p)) (1 / 4 - 3 * a / 2 - p)
    unfold p at h
    linarith
  have htail : 0 ≤ sixfoldTailCap a s q v := by unfold sixfoldTailCap; linarith
  refine ⟨⟨hq, ht, hb, he, he', hv, hv', ?_, ?_, ?_, ?_, ?_, Or.inr ⟨?_, ?_⟩,
    ?_, ?_, Or.inl ?_, hheavy, ⟨?_, ?_, ?_, Or.inr ⟨?_, Or.inl ⟨?_, h₁, hc⟩⟩⟩⟩,
    hg, hw, hl, h₃, h₁, h₂, hcmp⟩ <;> linarith

/-- Above the budget crossing, the whole short prefix serves as the donor. -/
theorem final_eleven_gates {a s : ℝ} (hs : s = 61 / 140)
    (ha : 17 / 140 ≤ a) (ha' : a ≤ 17 / 133) :
    ∃ q ε v : ℝ, FinalElevenGates a s q ε v := by
  rcases le_or_gt (s - 2 * a) ((1 + a) / 6 - 1 / 5000) with h | h
  · refine ⟨s - 2 * a, 1 / 500, 0, gates_of_strict hs ha ha' ?_ le_rfl ?_ ?_ ?_ ?_ ?_
      (Or.inl rfl) ?_ ?_ ?_ ?_ ?_ ?_⟩ <;> (try simp only [sixfoldTailCap]) <;> linarith
  rcases le_or_gt (611 / 5000) a with h' | h'
  · refine ⟨(1 + a) / 6 - 1 / 5000, (1 - 8 * a) / 3 - 1 / 2500, 0,
      gates_of_strict hs ha ha' ?_ h.le ?_ ?_ ?_ ?_ ?_ (Or.inl rfl) ?_ ?_ ?_ ?_ ?_ ?_⟩ <;>
      (try simp only [sixfoldTailCap]) <;> linarith
  refine ⟨(1 + a) / 6 - 1 / 5000, (1 - 8 * a) / 3 - 1 / 2500, 7 / 4 * (611 / 5000 - a),
    gates_of_strict hs ha ha' ?_ h.le ?_ ?_ ?_ ?_ ?_ (Or.inr ⟨?_, ?_⟩) ?_ ?_ ?_ ?_ ?_ ?_⟩ <;>
    (try simp only [sixfoldTailCap]) <;> linarith

end Erdos361.Reciprocal
