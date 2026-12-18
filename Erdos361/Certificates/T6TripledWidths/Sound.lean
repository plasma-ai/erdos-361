module

public import Erdos361.Certificates.T6TripledWidths.Checker
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Soundness of the tripled width certificates -/

@[expose] public section

namespace Erdos361.Certificates.T6TripledWidths

/-- The required physical inequalities, in the integer unit chosen by the core. The value
`m i` is the physical width at residue `i` multiplied by the common denominator. -/
def WidthRows (c : Core) (a : Case) (m : ℕ → ℝ) : Prop :=
  (∀ i ∈ a.columns, 0 ≤ m i) ∧ (∀ i ∈ a.columns, m i ≤ (c.cap i : ℝ)) ∧
  match a.witness with
  | .dual row _ => (a.columns.map fun i => (row.coeff i : ℝ) * m i).sum ≤ (row.bound c : ℝ)
  | _ => True

private theorem dual_upper (c : Core) (a : Case) (row : WordRow) (d : ℕ) (m : ℕ → ℝ)
    (hm : ∀ i ∈ a.columns, 0 ≤ m i) (hc : ∀ i ∈ a.columns, m i ≤ (c.cap i : ℝ))
    (hr : (a.columns.map fun i => (row.coeff i : ℝ) * m i).sum ≤ (row.bound c : ℝ)) :
    (d : ℝ) * (a.columns.map m).sum ≤ (row.bound c : ℝ) + (residual c a row d : ℝ) := by
  have hterm (i : ℕ) (hi : i ∈ a.columns) :
      (d : ℝ) * m i ≤ (row.coeff i : ℝ) * m i + ((d - row.coeff i : ℕ) : ℝ) * c.cap i := by
    by_cases hd : row.coeff i ≤ d
    · have hrest := mul_le_mul_of_nonneg_left (hc i hi)
        (Nat.cast_nonneg (α := ℝ) (d - row.coeff i))
      rw [Nat.cast_sub hd] at hrest ⊢
      linarith
    · have hdc : d ≤ row.coeff i := (lt_of_not_ge hd).le
      rw [Nat.sub_eq_zero_of_le hdc, Nat.cast_zero, zero_mul, add_zero]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hdc) (hm i hi)
  have hsum := List.sum_le_sum hterm
  rw [List.sum_map_mul_left, List.sum_map_add] at hsum
  have hs : (residual c a row d : ℝ) =
      (a.columns.map fun i => ((d - row.coeff i : ℕ) : ℝ) * c.cap i).sum := by
    simp [residual, Int.cast_list_sum, List.map_map, Function.comp_def]
  rw [hs]
  exact hsum.trans (add_le_add hr le_rfl)

/-- A checked support has normalized total width strictly below `3/56` whenever the physical
widths satisfy its individual caps and specified word row. -/
theorem case_sound {c : Core} {a : Case} (hcheck : caseOK c a = true)
    {m : ℕ → ℝ} (hrows : WidthRows c a m) :
    (a.columns.map m).sum / c.denominator / c.order < 3 / 56 := by
  simp only [caseOK, Bool.and_eq_true, Nat.blt_eq] at hcheck
  obtain ⟨⟨⟨ho, hd⟩, _⟩, hw⟩ := hcheck
  have ho' : (0 : ℝ) < c.order := by exact_mod_cast ho
  have hd' : (0 : ℝ) < c.denominator := by exact_mod_cast hd
  obtain ⟨hm, hc, hr⟩ := hrows
  have hscore : (a.columns.map m).sum < (c.benchmark : ℝ) / 56 := by
    cases hwitness : a.witness with
    | impossible i =>
      simp only [hwitness, Bool.and_eq_true, List.contains_iff_mem, decide_eq_true_eq] at hw
      have hneg : (c.cap i : ℝ) < 0 := by exact_mod_cast hw.2
      linarith [hm i hw.1, hc i hw.1]
    | direct =>
      simp only [hwitness, decide_eq_true_eq] at hw
      have hnum : 56 * ((a.columns.map c.cap).sum : ℝ) < (c.benchmark : ℝ) := by
        exact_mod_cast hw
      simp only [Int.cast_list_sum, List.map_map, Function.comp_def] at hnum
      have hsum := List.sum_le_sum hc
      linarith
    | dual row divisor =>
      simp only [hwitness, Bool.and_eq_true, Nat.blt_eq, decide_eq_true_eq] at hw
      simp only [hwitness] at hr
      have hdiv : (0 : ℝ) < divisor := by exact_mod_cast hw.1.2
      have hnum : 56 * ((row.bound c : ℝ) + (residual c a row divisor : ℝ)) <
          (c.benchmark : ℝ) * (divisor : ℝ) := by exact_mod_cast hw.2
      apply (mul_lt_mul_iff_of_pos_left hdiv).mp
      nlinarith only [hnum, dual_upper c a row divisor m hm hc hr]
  rw [div_lt_iff₀ ho', div_lt_iff₀ hd']
  convert hscore using 1
  push_cast [Core.benchmark]
  ring

end Erdos361.Certificates.T6TripledWidths
