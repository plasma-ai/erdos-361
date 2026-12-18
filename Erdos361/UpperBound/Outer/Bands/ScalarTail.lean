module

public import Erdos361.UpperBound.Outer.Bands.ScalarRows
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Finite staircase bounds for scalar samples at small scales -/

@[expose] public section

namespace Erdos361

/-- At most `(top - t) / a + 1` equally spaced samples of spacing `a` exceed `t`. -/
theorem scalar_sample_count_le {top t a : ℝ} (ha : 0 < a) (ht : t ≤ top) (M : ℕ) :
    let samples := (Finset.range M).filter fun i : ℕ => t < top - (i : ℝ) * a
    (samples.card : ℝ) * a ≤ top - t + a := by
  classical
  dsimp only
  let q := (top - t) / a
  have hq : 0 ≤ q := div_nonneg (sub_nonneg.mpr ht) ha.le
  have hsub : (Finset.range M).filter (fun i : ℕ => t < top - (i : ℝ) * a) ⊆
      Finset.range ⌈q⌉₊ := by
    intro i hi
    rw [Finset.mem_range, Nat.lt_ceil, lt_div_iff₀ ha]
    linarith [(Finset.mem_filter.mp hi).2]
  have hcard := Finset.card_le_card hsub
  have hcast : (((Finset.range M).filter fun i : ℕ =>
      t < top - (i : ℝ) * a).card : ℝ) ≤ ⌈q⌉₊ := by
    exact_mod_cast (show ((Finset.range M).filter fun i : ℕ => t < top - (i : ℝ) * a).card ≤
        ⌈q⌉₊ from hcard.trans_eq (Finset.card_range _))
  have hceil := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one hq) ha
  have hqmul : q * a = top - t := div_mul_cancel₀ _ ha.ne'
  linarith [mul_le_mul_of_nonneg_right hcast ha.le]

/-- A staircase represented by a starting value and upward jumps strictly to the right
of their thresholds. -/
noncomputable def scalarStair (base : ℝ) (steps : List (ℝ × ℝ)) (t : ℝ) : ℝ := by
  classical
  exact base + (steps.map fun p => if p.1 < t then p.2 else 0).sum

/-- Compare the right samples of a staircase with its integral plus one spacing times the
total jump size. The integral is the sum of the rectangular layers above the thresholds. -/
theorem sum_scalarStair_le {top a base : ℝ} {M : ℕ} (ha : 0 < a) (hb : 0 ≤ base)
    (hM : (M : ℝ) * a ≤ top) (steps : List (ℝ × ℝ))
    (hs : ∀ p ∈ steps, p.1 ≤ top ∧ 0 ≤ p.2) :
    ∑ i ∈ Finset.range M, a * scalarStair base steps (top - (i : ℝ) * a) ≤
      top * base + (steps.map fun p => (top - p.1 + a) * p.2).sum := by
  classical
  induction steps with
  | nil =>
    simpa [scalarStair, nsmul_eq_mul, mul_assoc] using mul_le_mul_of_nonneg_right hM hb
  | cons p ps ih =>
    have hp := hs p (List.mem_cons_self ..)
    have hps := ih (fun r hr => hs r (List.mem_cons_of_mem _ hr))
    have hstep :
        ∑ i ∈ Finset.range M, a * (if p.1 < top - (i : ℝ) * a then p.2 else 0) ≤
          (top - p.1 + a) * p.2 := by
      let ok := fun i : ℕ => p.1 < top - (i : ℝ) * a
      simp only [mul_ite, mul_zero]
      change ∑ i ∈ Finset.range M, (if ok i then a * p.2 else 0) ≤ _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (scalar_sample_count_le ha hp.1 M) hp.2
    have heq (i : ℕ) :
        a * scalarStair base (p :: ps) (top - (i : ℝ) * a) =
          a * (if p.1 < top - (i : ℝ) * a then p.2 else 0) +
            a * scalarStair base ps (top - (i : ℝ) * a) := by
      simp only [scalarStair, List.map_cons, List.sum_cons]
      ring
    simp_rw [heq]
    rw [Finset.sum_add_distrib]
    simp only [List.map_cons, List.sum_cons]
    linarith

/-- The sample model is below a staircase sum if all the row densities are bounded by
that staircase. This is the part of the scalar cover that includes the zero-scale endpoint. -/
theorem sum_scalarRows_le_stair {k : ℕ} {a cap strip base : ℝ} {P L : ℕ → ℝ}
    {mass : ℕ → ℝ} (ha : 0 < a) (hb : 0 ≤ base)
    (hL : ∀ h, 0 ≤ L h ∧ 1 / (h : ℝ) ≤ L h)
    (hm : ScalarRowModel k a P L cap strip mass) (steps : List (ℝ × ℝ))
    (hs : ∀ p ∈ steps, p.1 ≤ bandJoin k ∧ 0 ≤ p.2)
    (hbound : ∀ t ∈ Set.Ioc (0 : ℝ) (bandJoin k),
      scalarDensity P L cap (scalarArity a t) ≤ scalarStair base steps t) :
    ∑ i ∈ Finset.range ⌊bandJoin k / a⌋₊, mass i ≤
      bandJoin k * base + (steps.map fun p => (bandJoin k - p.1 + a) * p.2).sum := by
  let M := ⌊bandJoin k / a⌋₊
  have htop : 0 ≤ bandJoin k := by unfold bandJoin bandBaseline; positivity
  have hM : (M : ℝ) * a ≤ bandJoin k :=
    (le_div_iff₀ ha).mp (Nat.floor_le (div_nonneg htop ha.le))
  calc
    _ ≤ ∑ i ∈ Finset.range M, a * scalarStair base steps (bandJoin k - (i : ℝ) * a) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hi' : (i : ℝ) < M := by exact_mod_cast Finset.mem_range.mp hi
      have hit : bandJoin k - (i : ℝ) * a ∈ Set.Ioc (0 : ℝ) (bandJoin k) :=
        ⟨by linarith [mul_lt_mul_of_pos_right hi' ha], sub_le_self _ (by positivity)⟩
      exact (scalarRowModel_le_density ha hL hm (Finset.mem_range.mp hi)).trans
        (mul_le_mul_of_nonneg_left (hbound _ hit) ha.le)
    _ ≤ _ := sum_scalarStair_le ha hb hM steps hs

end Erdos361
