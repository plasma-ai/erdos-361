module

public import Erdos361.Certificates.Row3Gap.Checker
public import Erdos361.Certificates.Dual
import Erdos361.Certificates.Row3Grid.Sound
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic.Linarith

/-! # Soundness of the middle-gap certificates -/

@[expose] public section

namespace Erdos361.Certificates.Row3Gap

open Row3Lower (Power goal)

noncomputable def rowValue (L : Cell) (m : ℕ → ℝ) (r : Row) : ℝ :=
  ∑ x ∈ Finset.range L.size, (coeff r x : ℝ) * m x

/-- Interpret a checked row using only the bins listed in its certificate. -/
theorem rowValue_eq_terms {L : Cell} {r : Row} (hr : rowOK L r = true) (m : ℕ → ℝ) :
    rowValue L m r = (r.terms.map fun t => (t.2 : ℝ) * m t.1).sum := by
  classical
  simp only [rowOK, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hr
  let c (t : ℕ × ℤ) (x : ℕ) : ℝ := if t.1 = x then 1 else 0
  have hcoeff (x : ℕ) : (coeff r x : ℝ) = (r.terms.map fun t => (t.2 : ℝ) * c t x).sum := by
    simp only [coeff, Int.cast_list_sum, List.map_map, Function.comp_def]
    exact congrArg List.sum (List.map_congr_left fun t _ => by
      by_cases ht : t.1 = x <;> simp [c, ht])
  calc
    rowValue L m r = ∑ x ∈ Finset.range L.size, (r.terms.map fun t => (t.2 : ℝ) * c t x).sum * m x := by
      simp only [rowValue, hcoeff]
    _ = (r.terms.map fun t => (t.2 : ℝ) * ∑ x ∈ Finset.range L.size, c t x * m x).sum :=
      sum_load_mul r.terms L.size (fun t => (t.2 : ℝ)) c m
    _ = (r.terms.map fun t => (t.2 : ℝ) * m t.1).sum := by
      exact congrArg List.sum (List.map_congr_left fun t ht => by
        simp only [c, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_range,
          hr.2 t ht, ite_true])

private theorem load_cast (rows : List Row) (x : ℕ) :
    (load rows x : ℝ) = (rows.map fun r => (r.weight : ℝ) * (coeff r x : ℝ)).sum := by
  simp only [load, Rat.cast_list_sum, List.map_map, Function.comp_def, Rat.cast_mul, Rat.cast_intCast]

/-- A checked leaf bounds the total mass using the weighted rows and the site caps. -/
theorem leaf_sound {L : Cell} {rows : List Row} (h : leafOK L rows = true) (m : ℕ → ℝ)
    (hnonneg : ∀ x < L.size, 0 ≤ m x)
    (hsite : ∀ x < L.size, m x ≤ (siteCap L x : ℝ))
    (hrow : ∀ r ∈ rows, rowValue L m r ≤ (r.cap : ℝ)) :
    ∑ x ∈ Finset.range L.size, m x ≤ (goal : ℝ) * (nlo L : ℝ) := by
  simp only [leafOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨hrows, hscore⟩ := h
  let res (x : ℕ) : ℝ := (residual rows x : ℝ)
  have hres (x : ℕ) : 0 ≤ res x := by
    have hq : (0 : ℚ) ≤ residual rows x := le_max_left _ _
    simpa only [res, Rat.cast_zero] using (Rat.cast_le (K := ℝ)).mpr hq
  have hweight (r : Row) (hr : r ∈ rows) : 0 ≤ (r.weight : ℝ) := by
    have hq := hrows r hr
    simp only [rowOK, Bool.and_eq_true, decide_eq_true_eq] at hq
    exact_mod_cast hq.1.le
  have hload (x : ℕ) :
      1 ≤ (rows.map fun r => (r.weight : ℝ) * (coeff r x : ℝ)).sum + res x := by
    have hq : (1 : ℚ) - load rows x ≤ residual rows x := le_max_right _ _
    have hR : (1 : ℝ) - (load rows x : ℝ) ≤ res x := by
      simpa only [res, Rat.cast_sub, Rat.cast_one] using (Rat.cast_le (K := ℝ)).mpr hq
    rw [load_cast] at hR
    linarith
  have hscore' : (score L rows : ℝ) ≤ (goal : ℝ) * (nlo L : ℝ) := by exact_mod_cast hscore
  calc
    ∑ x ∈ Finset.range L.size, m x
        ≤ ∑ x ∈ Finset.range L.size,
          ((rows.map fun r => (r.weight : ℝ) * (coeff r x : ℝ)).sum + res x) * m x :=
      Finset.sum_le_sum fun x hx => le_mul_of_one_le_left
        (hnonneg x (Finset.mem_range.mp hx)) (hload x)
    _ = (rows.map fun r => (r.weight : ℝ) * rowValue L m r).sum +
        ∑ x ∈ Finset.range L.size, res x * m x := by
      simp only [add_mul, Finset.sum_add_distrib, sum_load_mul, rowValue]
    _ ≤ (rows.map fun r => (r.weight : ℝ) * (r.cap : ℝ)).sum +
        ∑ x ∈ Finset.range L.size, res x * (siteCap L x : ℝ) :=
      add_le_add (List.sum_le_sum fun r hr => mul_le_mul_of_nonneg_left (hrow r hr) (hweight r hr))
        (Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left
          (hsite x (Finset.mem_range.mp hx)) (hres x))
    _ = (score L rows : ℝ) := by
      simp only [score, Rat.cast_add, Rat.cast_list_sum, List.map_map, Function.comp_def,
        Rat.cast_mul, Row3Grid.sum_range_list, res]
    _ ≤ (goal : ℝ) * (nlo L : ℝ) := hscore'

/-- The physical row obligations at every leaf, with the branch choices in scope. -/
def Tree.rowsHold (R : List (Power × Bool) → Row → Prop) (choices : List (Power × Bool)) :
    Tree → Prop
  | .leaf rows => ∀ r ∈ rows, R choices r
  | .split w fixed growing => fixed.rowsHold R ((w, true) :: choices) ∧
    growing.rowsHold R ((w, false) :: choices)

/-- An entire tree is sound when its two branches exhaust each projected power's alternatives
and its weighted rows follow from the corresponding choices. -/
theorem tree_sound {L : Cell} {T : Tree} (h : treeOK L T = true) (m : ℕ → ℝ)
    (hnonneg : ∀ x < L.size, 0 ≤ m x)
    (hsite : ∀ x < L.size, m x ≤ (siteCap L x : ℝ))
    (C : Power × Bool → Prop) (hcase : ∀ w, powerOK L w = true → C (w, true) ∨ C (w, false))
    {choices : List (Power × Bool)}
    (hrows : T.rowsHold (fun cs r => (∀ c ∈ cs, C c) → rowValue L m r ≤ (r.cap : ℝ)) choices)
    (hchoices : ∀ c ∈ choices, C c) :
    ∑ x ∈ Finset.range L.size, m x ≤ (goal : ℝ) * (nlo L : ℝ) := by
  induction T generalizing choices with
  | leaf rows =>
    exact leaf_sound h m hnonneg hsite fun r hr => hrows r hr hchoices
  | split w fixed growing ihFixed ihGrowing =>
    simp only [treeOK, Bool.and_eq_true] at h
    rcases hcase w h.1.1 with hf | hg
    · refine ihFixed h.1.2 hrows.1 ?_
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact hf
      · exact hchoices c hc
    · refine ihGrowing h.2 hrows.2 ?_
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact hg
      · exact hchoices c hc

/-- A checked list covers the real interval, allowing consecutive cells to overlap. -/
theorem chain_cover {high : ℚ} (cells : List Cell) (prev : ℚ)
    (h : chainOK high prev cells = true) {a : ℝ} (hlo : (prev : ℝ) ≤ a)
    (hhi : a ≤ (high : ℝ)) (hne : cells ≠ []) :
    ∃ L ∈ cells, (L.lo : ℝ) ≤ a ∧ a ≤ (L.hi : ℝ) := by
  induction cells generalizing prev with
  | nil => exact (hne rfl).elim
  | cons L rest ih =>
    simp only [chainOK, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases ha : a ≤ (L.hi : ℝ)
    · exact ⟨L, List.mem_cons_self, (Rat.cast_le.mpr h.1.1).trans hlo, ha⟩
    · have hn : rest ≠ [] := by
        intro hz
        subst rest
        have hend : high ≤ L.hi := of_decide_eq_true h.2
        exact ha (hhi.trans (Rat.cast_le.mpr hend))
      obtain ⟨K, hK, hk⟩ := ih L.hi h.2 (le_of_not_ge ha) hn
      exact ⟨K, List.mem_cons_of_mem _ hK, hk⟩

end Erdos361.Certificates.Row3Gap
