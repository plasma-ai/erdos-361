module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace Erdos361

open scoped BigOperators

variable {α β γ : Type*} [Fintype α]

/-- The mean of `f` at the points carrying label `b`. -/
noncomputable def cellValue (π : α → β) (f : α → ℝ) (b : β) : ℝ := by
  classical
  exact 𝔼 x ∈ Finset.univ.filter (fun x => π x = b), f x

/-- Conditional averaging on the partition induced by a label map. -/
noncomputable def cellMean (π : α → β) (f : α → ℝ) (x : α) : ℝ :=
  cellValue π f (π x)

/-- Averaging preserves the unit interval. The cell of `x` contains `x`. -/
theorem cellMean_unit_interval (π : α → β) (f : α → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (x : α) :
    0 ≤ cellMean π f x ∧ cellMean π f x ≤ 1 := by
  classical
  unfold cellMean cellValue
  exact ⟨Finset.expect_nonneg (fun y _ => (hf y).1),
    Finset.expect_le ⟨x, by simp⟩ (fun y _ => (hf y).2)⟩

/-- For an indicator function the cell average is the fraction of occupied points. -/
theorem cellValue_indicator [DecidableEq α] [DecidableEq β] (π : α → β) (A : Finset α) (b : β) :
    cellValue π (fun x => if x ∈ A then 1 else 0) b =
      ((A.filter fun x => π x = b).card : ℝ) /
        (Finset.univ.filter fun x => π x = b).card := by
  classical
  rw [cellValue, Finset.expect_eq_sum_div_card]
  congr 1
  · simp only [Finset.sum_boole]
    congr 2
    ext x
    simp [and_comm]
  · congr 2
    ext x
    simp

/-- The energy of the conditional mean of a unit-interval function is in `[0,1]`. -/
theorem cellMean_energy_unit_interval [Nonempty α] (π : α → β) (f : α → ℝ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    0 ≤ (𝔼 x, (cellMean π f x) ^ 2) ∧ (𝔼 x, (cellMean π f x) ^ 2) ≤ 1 := by
  refine ⟨Finset.expect_nonneg (fun _ _ => sq_nonneg _), Finset.expect_le Finset.univ_nonempty ?_⟩
  intro x _
  obtain ⟨h0, h1⟩ := cellMean_unit_interval π f hf x
  nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1)]

/-- Conditional averaging preserves correlation with any function of the label. -/
theorem cellMean_mul_step (π : α → β) (f : α → ℝ) (w : β → ℝ) :
    (𝔼 x, cellMean π f x * w (π x)) = 𝔼 x, f x * w (π x) := by
  classical
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card]
  congr 1
  let labels := Finset.univ.image π
  have hmem (x : α) (_ : x ∈ (Finset.univ : Finset α)) : π x ∈ labels :=
    Finset.mem_image_of_mem π (Finset.mem_univ x)
  rw [← Finset.sum_fiberwise_of_maps_to hmem, ← Finset.sum_fiberwise_of_maps_to hmem (fun x => f x * w (π x))]
  apply Finset.sum_congr rfl
  intro b _
  let cell := Finset.univ.filter fun x => π x = b
  have heq {x : α} (hx : x ∈ cell) : π x = b := (Finset.mem_filter.mp hx).2
  calc
    _ = ∑ _x ∈ cell, cellValue π f b * w b :=
      Finset.sum_congr rfl fun _ hx => by simp only [cellMean, heq hx]
    _ = ((cell.card : ℝ) * cellValue π f b) * w b := by simp [mul_assoc]
    _ = (∑ x ∈ cell, f x) * w b := by rw [cellValue, Finset.card_mul_expect]
    _ = _ := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ hx => by rw [heq hx]

/-- The residual has zero mean against every real step function on the cells. -/
theorem cellMean_sub_orthogonal (π : α → β) (f : α → ℝ) (w : β → ℝ) :
    (𝔼 x, (f x - cellMean π f x) * w (π x)) = 0 := by
  simp only [sub_mul, Finset.expect_sub_distrib, cellMean_mul_step, sub_self]

/-- The energy gained under refinement is the mean square change of the cell means. -/
theorem cellMean_energy_refinement (π : α → β) (ρ : α → γ) (forget : γ → β)
    (href : ∀ x, π x = forget (ρ x)) (f : α → ℝ) :
    (𝔼 x, (cellMean ρ f x) ^ 2) = (𝔼 x, (cellMean π f x) ^ 2) +
      (𝔼 x, (cellMean ρ f x - cellMean π f x) ^ 2) := by
  have hcross : (𝔼 x, cellMean ρ f x * cellMean π f x) = 𝔼 x, (cellMean π f x) ^ 2 := by
    calc
      _ = 𝔼 x, f x * cellMean π f x := by
        simpa only [cellMean, href] using cellMean_mul_step ρ f (fun b => cellValue π f (forget b))
      _ = _ := by simpa only [cellMean, pow_two] using (cellMean_mul_step π f (cellValue π f)).symm
  have hexpand : (𝔼 x, (cellMean ρ f x - cellMean π f x) ^ 2) =
      (𝔼 x, (cellMean ρ f x) ^ 2) + (𝔼 x, (cellMean π f x) ^ 2) -
        (𝔼 x, cellMean ρ f x * cellMean π f x) - (𝔼 x, cellMean ρ f x * cellMean π f x) := by
    rw [← Finset.expect_add_distrib, ← Finset.expect_sub_distrib, ← Finset.expect_sub_distrib]
    exact Finset.expect_congr rfl fun _ _ => by ring
  linarith

end Erdos361
