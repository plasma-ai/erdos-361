module

public import Erdos361.ArcReduction
public import Mathlib.Data.Finset.Sigma
public import Mathlib.Data.Fintype.Pi

@[expose] public section

namespace Erdos361

/-- The finite family of grid patterns tested by the removal step. -/
noncomputable def gridPatterns (D K : ℕ) : Finset ((k : ℕ) × (Fin k → Fin D)) := by
  classical
  exact (Finset.Icc 3 K).sigma fun k => Finset.univ.filter (ListedArcs (D := D) (k := k))

@[simp] theorem mem_gridPatterns {D K k : ℕ} (j : Fin k → Fin D) :
    ⟨k, j⟩ ∈ gridPatterns D K ↔ 3 ≤ k ∧ k ≤ K ∧ ListedArcs j := by
  classical
  simp [gridPatterns, Finset.mem_sigma, and_assoc]

/-- Color the members of an endpoint-free mask by their open grid cells. -/
theorem exists_mask_grid_color {D n : ℕ} {A : Finset ℕ} (hD : 0 < D)
    (hcell : ∀ x ∈ A, ∃ j : Fin D, InGridCell n j x) :
    ∃ color : ℕ → Fin D, ∀ x ∈ A, InGridCell n (color x) x := by
  classical
  refine ⟨fun x => if hx : x ∈ A then (hcell x hx).choose else ⟨0, hD⟩, ?_⟩
  intro x hx
  simpa [hx] using (hcell x hx).choose_spec

/-- Integer division at the scaled cutoff gives a uniform bound on arity. -/
theorem div_floor_cutoff_le {a : ℚ} {n : ℕ} (ha : 0 < a) (hn : 0 < n) :
    n / (⌊a * n⌋₊ + 1) ≤ ⌊1 / a⌋₊ := by
  let k := n / (⌊a * n⌋₊ + 1)
  have hb : (k : ℚ) * (⌊a * n⌋₊ + 1 : ℚ) ≤ n := by
    exact_mod_cast Nat.div_mul_le_self n (⌊a * n⌋₊ + 1)
  apply Nat.le_floor
  apply (le_div_iff₀ ha).mpr
  apply le_of_mul_le_mul_right (a := (n : ℚ)) _ (by exact_mod_cast hn)
  rw [mul_assoc, one_mul]
  exact (mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one (a * n)).le (Nat.cast_nonneg k)).trans hb

/-- A tuple of mask elements with ordinary sum `n` enters the finite grid tests. -/
theorem mem_gridPatterns_of_sum_eq {D n K k : ℕ} (hn : 0 < n) (hfine : K < D)
    (hk : 3 ≤ k) (hK : k ≤ K) (color : ℕ → Fin D) (x : Fin k → ℕ)
    (hcell : ∀ i, InGridCell n (color (x i)) (x i)) (hsum : (∑ i, x i) = n) :
    ⟨k, color ∘ x⟩ ∈ gridPatterns D K := by
  apply (mem_gridPatterns _).mpr
  exact ⟨hk, hK, ((sum_eq_iff_listed_modular_zero (j := color ∘ x) hn (hK.trans_lt hfine)
    hcell).mp hsum).1⟩

/-- Members of a residue mask disjoint from its negative cannot sum to `n`. -/
theorem sum_ne_of_mask_neg_disjoint {n : ℕ} {B : Finset (ZMod n)}
    (hneg : ∀ z ∈ B, -z ∉ B) {x y : ℕ} (hx : (x : ZMod n) ∈ B) (hy : (y : ZMod n) ∈ B) :
    x + y ≠ n := by
  intro h
  have hz : (x : ZMod n) + y = 0 := by rw [← Nat.cast_add, h, ZMod.natCast_self]
  exact hneg _ hx ((eq_neg_of_add_eq_zero_right hz) ▸ hy)

end Erdos361
