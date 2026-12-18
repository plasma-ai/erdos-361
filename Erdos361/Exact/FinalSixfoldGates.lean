module

public import Erdos361.UpperBound.Rows.Row24.SixfoldGates
import Mathlib.Tactic.Linarith

/-! # Strict sixfold estimates to the right of the first switch -/

@[expose] public section

namespace Erdos361.Reciprocal

open Row24

/-- Strict inequalities for the donor and its reflected intervals. -/
structure FinalSixfoldGates (a s q ε v : ℝ) : Prop extends SixfoldDonorGates a s q ε v where
  gap : v = 0 ∨ s - 1 + 3 * q + 3 * v < (5 * s - 1) / 11 - 3 / 28
  width : q - a < 4 * (sixfoldDonorFloor a s - sixfoldTailCap a s q v)
  loss_lt : a + 3 * ε < 9 * (sixfoldDonorFloor a s - sixfoldTailCap a s q v)
  triple : 1 < 6 * a + 18 * (sixfoldDonorFloor a s - sixfoldTailCap a s q v)
  left : 6 * a + a / 3 + ε - (sixfoldDonorFloor a s - sixfoldTailCap a s q v) + (s - 2 * a) < 1
  right : 1 < 6 * a + 6 * (sixfoldDonorFloor a s - sixfoldTailCap a s q v) + q
  even_left : s + a + 1 / 2 - 6 * (sixfoldDonorFloor a s - sixfoldTailCap a s q v) < 1
  even_lt : 3 * a / 4 +
    (1 / 4 - 3 * a / 2 - (sixfoldDonorFloor a s - (s - 2 * a - q) / 2)) / 4 +
    (s - 2 * a - q) / 2 < (5 * s - 1) / 11

variable {a s q ε : ℝ}

/-- Allow vacancies only when the raw donor floor is too low. -/
private theorem vacancy (hs : 61 / 140 < s) (hs' : s ≤ 2468 / 5575)
    (ha : 17 / 15 * ((5 * s - 1) / 11) ≤ a) (ha' : a ≤ 17 / 133)
    (h : q = s - 2 * a ∨ q = (1 + a) / 6)
    (he : ε = 0 ∨ ε = 2 * q - 3 * a) (hq : q ≤ s - 2 * a) (hb : 6 * q ≤ 1 + a) :
    ∃ v : ℝ, 0 ≤ v ∧ 3 * v ≤ s - 2 * a - q ∧
      (v = 0 ∨ 1 - 3 * (s - 2 * a) + 3 * v ≤ 10 / 23 ∧
        s - 1 + 3 * q + 3 * v < (5 * s - 1) / 11 - 3 / 28) ∧
      q - a < 4 * (sixfoldDonorFloor a s - sixfoldTailCap a s q v) ∧
      a + 3 * ε < 9 * (sixfoldDonorFloor a s - sixfoldTailCap a s q v) := by
  by_cases h₀ : q - a < 4 * (sixfoldDonorFloor a s - (s - 2 * a - q)) ∧
      a + 3 * ε < 9 * (sixfoldDonorFloor a s - (s - 2 * a - q))
  · refine ⟨0, le_rfl, by linarith, Or.inl rfl, ?_⟩
    simpa only [sixfoldTailCap, sub_zero] using h₀
  let v := ((5 * s - 1) / 11 - 3 / 28 - s + 1 - 3 * q) / 3 - (s - 61 / 140) / 1000
  unfold sixfoldDonorFloor at h₀
  have hq' : q = (1 + a) / 6 := by
    rcases h with ht | ht
    · exact (h₀ ⟨by linarith, by rcases he with he | he <;> linarith⟩).elim
    · exact ht
  refine ⟨v, ?_, ?_, Or.inr ⟨?_, ?_⟩, ?_, ?_⟩ <;>
    simp only [v, sixfoldTailCap, sixfoldDonorFloor] <;>
    rcases he with he | he <;> first | linarith | by_contra!; apply h₀; constructor <;> linarith

/-- Take the largest donor cutoff within the sixfold budget. -/
theorem final_sixfold_gates (hs : 61 / 140 < s) (hs' : s ≤ 2468 / 5575)
    (ha : 17 / 15 * ((5 * s - 1) / 11) ≤ a) (ha' : a ≤ 17 / 133) :
    ∃ q ε v : ℝ, FinalSixfoldGates a s q ε v := by
  let q := min (s - 2 * a) ((1 + a) / 6)
  let ε := max 0 (2 * q - 3 * a)
  have h : q = s - 2 * a ∨ q = (1 + a) / 6 := min_choice ..
  have he : ε = 0 ∨ ε = 2 * q - 3 * a := max_choice ..
  have hq : q ≤ s - 2 * a := min_le_left ..
  have hb : 6 * q ≤ 1 + a := by linarith [show q ≤ (1 + a) / 6 from min_le_right ..]
  obtain ⟨v, hv, hv', hg, hw, hf⟩ := vacancy hs hs' ha ha' h he hq hb
  have hgap : v = 0 ∨ s - 1 + 3 * q + 3 * v < (5 * s - 1) / 11 - 3 / 28 :=
    hg.imp_right fun hh => hh.2
  have hheavy := hg.imp_right fun hh => And.intro hh.1 hh.2.le
  have hc : SixfoldEvenComparison a s ε (sixfoldDonorFloor a s) 0 := by
    unfold SixfoldEvenComparison
    have hm := min_le_right (2 * (a / 3 + ε - sixfoldDonorFloor a s))
      (1 / 4 - 3 * a / 2 - sixfoldDonorFloor a s)
    unfold sixfoldDonorFloor at hm ⊢
    linarith
  have heven : SixfoldEvenGates a s q ε v := by
    refine ⟨by linarith, by linarith, by linarith, ?_⟩
    rcases h with ht | ht
    · exact Or.inl ⟨ht, hc⟩
    · refine Or.inr ⟨by linarith, Or.inr (Or.inr ⟨?_, hc⟩)⟩
      unfold sixfoldDonorFloor at hw ⊢
      linarith
  have hqa : a < q := by rcases h with ht | ht <;> linarith
  refine ⟨q, ε, v, ⟨⟨hqa, hq, hb, le_max_left .., le_max_right .., hv, hv',
    by linarith, hf.le, by linarith, ?_, ?_, Or.inr ⟨?_, ?_⟩, ?_, ?_, Or.inl hw.le,
    hheavy, heven⟩, hgap, hw, hf, ?_, ?_, ?_, ?_, ?_⟩⟩
  all_goals
    try simp only [sixfoldDonorFloor, sixfoldTailCap]
  all_goals
    rcases h with ht | ht <;> first | linarith | rcases he with he | he <;> linarith

end Erdos361.Reciprocal
