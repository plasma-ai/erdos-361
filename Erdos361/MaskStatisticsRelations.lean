module

public import Mathlib.Algebra.BigOperators.Group.Finset.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
public import Mathlib.GroupTheory.OrderOfElement

/-!
# Affine frequency tests

The constant coefficient is the contribution of the first circle coordinate.
One finite list of integer rows records frequency equalities and the exact
orders of frequencies whose order is at most a specified cutoff.
-/

@[expose] public section

namespace Erdos361

/-- Integer coefficients of the free phases, followed by the constant term. -/
abbrev AffineFreq (d : ℕ) := (Fin d → ℤ) × ℤ

namespace AffineFreq

variable {d n m : ℕ}

/-- Evaluate an integer affine frequency at the phase parameters modulo `n`. -/
def eval (a : AffineFreq d) (ξ : Fin d → ZMod n) : ZMod n :=
  (a.2 : ZMod n) + ∑ j, (a.1 j : ZMod n) * ξ j

/-- The weight on the first phase coordinate is the constant coefficient. -/
def ofOptionWeights (k : Option (Fin d) → ℤ) : AffineFreq d := (fun i => k (some i), k none)

theorem eval_ofOptionWeights (k : Option (Fin d) → ℤ) (η : Option (Fin d) → ZMod n)
    (hbase : η none = 1) :
    (ofOptionWeights k).eval (fun i => η (some i)) = ∑ i, (k i : ZMod n) * η i := by
  simp [Fintype.sum_option, eval, ofOptionWeights, hbase]

/-- The coordinate form returning one of the chosen phase parameters. -/
def coord (i : Fin d) : AffineFreq d := (Pi.single i 1, 0)

@[simp] theorem eval_coord (i : Fin d) (ξ : Fin d → ZMod n) :
    (coord i).eval ξ = ξ i := by
  classical
  simp [coord, eval, Pi.single_apply, ite_mul]

@[simp] theorem eval_zero (ξ : Fin d → ZMod n) : (0 : AffineFreq d).eval ξ = 0 := by
  simp [eval]

@[simp] theorem eval_add (a b : AffineFreq d) (ξ : Fin d → ZMod n) :
    (a + b).eval ξ = a.eval ξ + b.eval ξ := by
  simp [eval, add_mul, Finset.sum_add_distrib, add_left_comm, add_assoc]

@[simp] theorem eval_sub (a b : AffineFreq d) (ξ : Fin d → ZMod n) :
    (a - b).eval ξ = a.eval ξ - b.eval ξ := by
  simp [eval, sub_mul, Finset.sum_sub_distrib]
  abel

@[simp] theorem eval_nsmul (r : ℕ) (a : AffineFreq d) (ξ : Fin d → ZMod n) :
    (r • a).eval ξ = r • a.eval ξ := by
  induction r with
  | zero => simp
  | succ r ih => simp only [succ_nsmul, eval_add, ih]

/-- The zero test associated to an affine frequency is one integer matrix row. -/
theorem eval_eq_zero_iff (a : AffineFreq d) (ξ : Fin d → ZMod n) :
    a.eval ξ = 0 ↔ ∑ j, (a.1 j : ZMod n) * ξ j = ((-a.2 : ℤ) : ZMod n) := by
  rw [eval, Int.cast_neg, add_eq_zero_iff_neg_eq, eq_comm]

/-- The finite set of rows vanishing on the phase assignment. -/
noncomputable def pattern (tests : Finset (AffineFreq d)) (ξ : Fin d → ZMod n) :
    Finset (AffineFreq d) := by
  classical
  exact tests.filter fun a => a.eval ξ = 0

@[simp] theorem mem_pattern (tests : Finset (AffineFreq d)) (ξ : Fin d → ZMod n)
    (a : AffineFreq d) : a ∈ pattern tests ξ ↔ a ∈ tests ∧ a.eval ξ = 0 := by
  classical
  simp [pattern]

/-- Equality of the two Boolean patterns gives the same truth value to each listed row. -/
theorem eval_zero_iff_of_pattern_eq {tests : Finset (AffineFreq d)}
    {ξ : Fin d → ZMod n} {ζ : Fin d → ZMod m} (h : pattern tests ξ = pattern tests ζ)
    {a : AffineFreq d} (ha : a ∈ tests) : a.eval ξ = 0 ↔ a.eval ζ = 0 := by
  simpa only [mem_pattern, ha, true_and] using
    (show a ∈ pattern tests ξ ↔ a ∈ pattern tests ζ by rw [h])

/-- Differences test frequency equality, and the first `R` multiples test order. -/
noncomputable def comparisonTests (freqs : Finset (AffineFreq d)) (R : ℕ) :
    Finset (AffineFreq d) := by
  classical
  exact ((freqs ×ˢ freqs).image fun p => p.1 - p.2) ∪
    (((Finset.Icc 1 R) ×ˢ freqs).image fun p => p.1 • p.2)

theorem sub_mem_comparisonTests (freqs : Finset (AffineFreq d)) (R : ℕ) {a b : AffineFreq d}
    (ha : a ∈ freqs) (hb : b ∈ freqs) : a - b ∈ comparisonTests freqs R := by
  classical
  apply Finset.mem_union_left
  exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩

theorem nsmul_mem_comparisonTests (freqs : Finset (AffineFreq d)) {r R : ℕ}
    {a : AffineFreq d} (hr : r ∈ Finset.Icc 1 R) (ha : a ∈ freqs) :
    r • a ∈ comparisonTests freqs R := by
  classical
  apply Finset.mem_union_right
  exact Finset.mem_image.mpr ⟨(r, a), Finset.mem_product.mpr ⟨hr, ha⟩, rfl⟩

/-- The same pattern forces exactly the same frequency collisions, even across different moduli. -/
theorem eval_eq_iff_of_comparison_pattern {freqs : Finset (AffineFreq d)} {R : ℕ}
    {ξ : Fin d → ZMod n} {ζ : Fin d → ZMod m}
    (h : pattern (comparisonTests freqs R) ξ = pattern (comparisonTests freqs R) ζ)
    {a b : AffineFreq d} (ha : a ∈ freqs) (hb : b ∈ freqs) :
    a.eval ξ = b.eval ξ ↔ a.eval ζ = b.eval ζ := by
  simpa only [eval_sub, sub_eq_zero] using
    eval_zero_iff_of_pattern_eq h (sub_mem_comparisonTests freqs R ha hb)

/-- Orders up to `R` are recovered exactly. All higher orders have the common code `R + 1`. -/
theorem min_addOrderOf_eq_of_comparison_pattern [NeZero n] [NeZero m]
    {freqs : Finset (AffineFreq d)} {R : ℕ} {ξ : Fin d → ZMod n} {ζ : Fin d → ZMod m}
    (h : pattern (comparisonTests freqs R) ξ = pattern (comparisonTests freqs R) ζ)
    {a : AffineFreq d} (ha : a ∈ freqs) :
    min (addOrderOf (a.eval ξ)) (R + 1) = min (addOrderOf (a.eval ζ)) (R + 1) := by
  have same (r : ℕ) (hr : r ∈ Finset.Icc 1 R) :
      addOrderOf (a.eval ξ) ∣ r ↔ addOrderOf (a.eval ζ) ∣ r := by
    simpa only [addOrderOf_dvd_iff_nsmul_eq_zero, eval_nsmul] using
      eval_zero_iff_of_pattern_eq h (nsmul_mem_comparisonTests freqs hr ha)
  have hx := addOrderOf_pos (a.eval ξ)
  have hy := addOrderOf_pos (a.eval ζ)
  by_cases hxR : addOrderOf (a.eval ξ) ≤ R
  · have hyx := (same _ (Finset.mem_Icc.mpr ⟨hx, hxR⟩)).mp (dvd_refl _)
    have hyR := (Nat.le_of_dvd hx hyx).trans hxR
    have hxy := (same _ (Finset.mem_Icc.mpr ⟨hy, hyR⟩)).mpr (dvd_refl _)
    rw [Nat.dvd_antisymm hxy hyx]
  · have hyR : R < addOrderOf (a.eval ζ) := by
      by_contra! hle
      have hxy := (same _ (Finset.mem_Icc.mpr ⟨hy, hle⟩)).mpr (dvd_refl _)
      exact hxR ((Nat.le_of_dvd hy hxy).trans hle)
    omega

end AffineFreq
end Erdos361
