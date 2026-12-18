module

public import Erdos361.CellProjection
public import Erdos361.ReflectedCellMass
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Basic.Real.Basic

public section

namespace Erdos361

/-- From each reflected pair with an eligible heavy cell, choose one such cell.
The total size of the chosen cells covers the original mass on the eligible
cells, up to the light-cell error. Eligibility need not be reflection invariant. -/
theorem exists_reflected_mask {ι : Type*} [Fintype ι] (σ : Equiv.Perm ι)
    (hσ : Function.Involutive σ) (eligible : Finset ι)
    (hfree : ∀ i ∈ eligible, σ i ≠ i) (size mass : ι → ℝ) {θ : ℝ} (hθ : 0 ≤ θ)
    (hsize : ∀ i, 0 ≤ size i) (hmass : ∀ i, 0 ≤ mass i)
    (hpair : ∀ i, mass i + mass (σ i) ≤ size i) :
    ∃ M ⊆ eligible, (∀ i ∈ M, σ i ∉ M) ∧ (∀ i ∈ M, θ * size i < mass i) ∧
      ∑ i ∈ eligible, mass i ≤ ∑ i ∈ M, size i + θ * ∑ i ∈ eligible, size i := by
  classical
  let rank := Fintype.equivFin ι
  let heavy := eligible.filter fun i => θ * size i < mass i
  let M := heavy.filter fun i => σ i ∉ heavy ∨ rank i < rank (σ i)
  have hdisj (i) (hi : i ∈ M) : σ i ∉ M := by
    obtain ⟨hih, hchoose⟩ := Finset.mem_filter.mp hi
    intro hs
    obtain ⟨hsh, hschoose⟩ := Finset.mem_filter.mp hs
    rw [hσ i] at hschoose
    exact (lt_asymm (hchoose.resolve_left (not_not.mpr hsh)))
      (hschoose.resolve_left (not_not.mpr hih))
  have hcover : heavy ⊆ M ∪ M.map σ.toEmbedding := by
    intro i hi
    by_cases h : i ∈ M
    · exact Finset.mem_union_left _ h
    · have hnot : ¬ (σ i ∉ heavy ∨ rank i < rank (σ i)) := fun ho =>
        h (Finset.mem_filter.mpr ⟨hi, ho⟩)
      obtain ⟨hσi, hle⟩ := not_or.mp hnot
      have hlt : rank (σ i) < rank i := lt_of_le_of_ne (le_of_not_gt hle)
        (fun heq => hfree i (Finset.mem_filter.mp hi).1 (rank.injective heq))
      have hmem : σ i ∈ M := Finset.mem_filter.mpr
        ⟨not_not.mp hσi, Or.inr (by simpa only [hσ i] using hlt)⟩
      exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨σ i, hmem, hσ i⟩)
  have hd : Disjoint M (M.map σ.toEmbedding) := by
    apply Finset.disjoint_left.mpr
    intro i hi hs
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hs
    exact hdisj j hj hi
  have hmassheavy : ∑ i ∈ heavy, mass i ≤ ∑ i ∈ M, size i := by
    calc
      _ ≤ ∑ i ∈ M ∪ M.map σ.toEmbedding, mass i :=
        Finset.sum_le_sum_of_subset_of_nonneg hcover (fun i _ _ => hmass i)
      _ = ∑ i ∈ M, (mass i + mass (σ i)) := by
        rw [Finset.sum_union hd, Finset.sum_map, Finset.sum_add_distrib]
        rfl
      _ ≤ _ := Finset.sum_le_sum fun i _ => hpair i
  have hmasslight : ∑ i ∈ eligible \ heavy, mass i ≤ θ * ∑ i ∈ eligible, size i := by
    calc
      _ ≤ ∑ i ∈ eligible \ heavy, θ * size i := by
        apply Finset.sum_le_sum
        intro i hi
        obtain ⟨hie, hih⟩ := Finset.mem_sdiff.mp hi
        exact le_of_not_gt fun h => hih (Finset.mem_filter.mpr ⟨hie, h⟩)
      _ ≤ ∑ i ∈ eligible, θ * size i :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun i _ _ => mul_nonneg hθ (hsize i))
      _ = _ := (Finset.mul_sum ..).symm
  refine ⟨M, (Finset.filter_subset ..).trans (Finset.filter_subset ..), hdisj,
    fun i hi => (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2, ?_⟩
  calc
    _ = ∑ i ∈ heavy, mass i + ∑ i ∈ eligible \ heavy, mass i :=
      (Finset.sum_sdiff (f := mass) (Finset.filter_subset ..)).symm.trans (add_comm _ _)
    _ ≤ _ := add_le_add hmassheavy hmasslight

/-- Rounding an avoiding set by its partition cells produces a reflected-pair
free union of cells. Only light cells and the original mass on ineligible
labels enter the error. Its indicator is dominated by the original cell mean
divided by the density threshold. -/
theorem round_reflected_cells {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (π : α → β) (r : Equiv.Perm α) (σ : Equiv.Perm β)
    (hσ : Function.Involutive σ) (hπ : ∀ x, π (r x) = σ (π x))
    (eligible : Finset β) (hfree : ∀ i ∈ eligible, σ i ≠ i)
    (A : Finset α) (havoid : ∀ x ∈ A, r x ∉ A) {θ : ℝ} (hθ : 0 < θ) :
    ∃ M ⊆ eligible, (∀ i ∈ M, σ i ∉ M) ∧
      (let B := Finset.univ.filter fun x => π x ∈ M
       (∀ x ∈ B, r x ∉ B) ∧
       (A.card : ℝ) ≤ B.card + θ * Fintype.card α + (A.filter (fun x => π x ∉ eligible)).card ∧
       ∀ x, (if x ∈ B then (1 : ℝ) else 0) ≤ cellMean π (fun y => if y ∈ A then 1 else 0) x / θ) := by
  classical
  let size (i : β) : ℝ := (labelFiber π Finset.univ i).card
  let mass (i : β) : ℝ := (labelFiber π A i).card
  have hpair (i : β) : mass i + mass (σ i) ≤ size i := by
    dsimp [size, mass]
    exact_mod_cast card_add_reflected_labelFiber_le π r σ hπ A havoid i
  obtain ⟨M, hsub, hdisj, hdense, hcount⟩ := exists_reflected_mask σ hσ eligible hfree size mass hθ.le
    (fun _ => Nat.cast_nonneg _) (fun _ => Nat.cast_nonneg _) hpair
  have hcard (T : Finset α) (I : Finset β) :
      ∑ i ∈ I, ((labelFiber π T i).card : ℝ) = (T.filter fun x => π x ∈ I).card := by
    exact_mod_cast Finset.sum_card_fiberwise_eq_card_filter T I π
  refine ⟨M, hsub, hdisj, ?_, ?_, ?_⟩
  · intro x hx hrx
    have hx' := (Finset.mem_filter.mp hx).2
    have hrx' := (Finset.mem_filter.mp hrx).2
    exact hdisj _ hx' (hπ x ▸ hrx')
  · dsimp only [mass, size] at hcount
    rw [hcard, hcard, hcard] at hcount
    have huniv : ((Finset.univ.filter (fun x => π x ∈ eligible)).card : ℝ) ≤ Fintype.card α := by
      exact_mod_cast (Finset.card_le_univ (Finset.univ.filter (fun x => π x ∈ eligible)))
    have hsplit : ((A.filter (fun x => π x ∈ eligible)).card : ℝ) +
        (A.filter (fun x => π x ∉ eligible)).card = A.card := by
      exact_mod_cast (Finset.card_filter_add_card_filter_not (s := A) (fun x => π x ∈ eligible))
    exact hsplit.symm.le.trans (add_le_add_left
      (hcount.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left huniv hθ.le))) _)
  · intro x
    rw [cellMean, cellValue_indicator]
    change (if x ∈ Finset.univ.filter (fun z => π z ∈ M) then (1 : ℝ) else 0) ≤ mass (π x) / size (π x) / θ
    by_cases hx : π x ∈ M
    · simp [hx, le_div_iff₀ hθ]
      have hpos : 0 < size (π x) := by
        have hem : x ∈ labelFiber π Finset.univ (π x) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
        dsimp [size]
        exact_mod_cast Finset.card_pos.mpr ⟨x, hem⟩
      exact (le_div_iff₀ hpos).mpr (hdense _ hx).le
    · simp [hx]
      exact div_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hθ.le

end Erdos361
