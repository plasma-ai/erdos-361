module

public import Erdos361.Certificates.Row17Saturated.Checker
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Soundness of the saturated-label sparse duals -/

@[expose] public section

namespace Erdos361.Certificates.Row17Saturated

variable {k : ℕ}


/-- Real evaluation of an integer coefficient vector. -/
noncomputable def dot (x : Coord k → ℝ) (f : Coord k → ℤ) : ℝ :=
  ∑ i, (f i : ℝ) * x i

/-- Real evaluation of a sparse row. -/
noncomputable def Line.eval (row : Line k) (x : Coord k → ℝ) : ℝ :=
  ((row.coeffs.map fun (i, c) => (c : ℝ) * x i)).sum

private theorem coeffs_eq {x : Coord k → ℝ} (terms : List (Coord k × ℤ)) :
    dot x (fun i => (terms.map fun (j, q) => if i = j then q else 0).sum) =
      ((terms.map fun (i, c) => (c : ℝ) * x i)).sum := by
  induction terms with
  | nil => simp [dot]
  | cons head tail ih =>
    obtain ⟨j, q⟩ := head
    simp only [List.map_cons, List.sum_cons] at *
    unfold dot at ih ⊢
    simp only [Int.cast_add, add_mul, Finset.sum_add_distrib, ih]
    congr 1
    simp only [Int.cast_ite, Int.cast_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]

/-- The sparse and dense evaluations agree. -/
theorem Line.dot_eq_eval (row : Line k) (x : Coord k → ℝ) : dot x row.coeff = row.eval x :=
  coeffs_eq row.coeffs

private theorem weighted_eq (ctx : Context k) (x : Coord k → ℝ) (terms : List (Row k × ℕ)) :
    dot x (fun i => (terms.map fun (row, w) => (w : ℤ) * (row.line ctx).coeff i).sum) =
      (terms.map fun (row, w) => (w : ℝ) * (row.line ctx).eval x).sum := by
  induction terms with
  | nil => simp [dot]
  | cons head tail ih =>
    obtain ⟨r, w⟩ := head
    simp only [List.map_cons, List.sum_cons] at *
    rw [← (r.line ctx).dot_eq_eval]
    unfold dot at ih ⊢
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, add_mul, mul_assoc,
      Finset.sum_add_distrib, ← Finset.mul_sum, ih]

private theorem box_term {l u q : ℤ} {x : ℝ} (hl : (l : ℝ) ≤ 6 * x) (hu : 6 * x ≤ (u : ℝ)) :
    6 * ((q : ℝ) * x) ≤ ((max (l * q) (u * q) : ℤ) : ℝ) := by
  rcases le_total (0 : ℝ) q with h | h
  · have h' : ((u * q : ℤ) : ℝ) ≤ ((max (l * q) (u * q) : ℤ) : ℝ) := by exact_mod_cast le_max_right _ _
    rw [Int.cast_mul] at h'
    nlinarith only [mul_le_mul_of_nonneg_right hu h, h']
  · have h' : ((l * q : ℤ) : ℝ) ≤ ((max (l * q) (u * q) : ℤ) : ℝ) := by exact_mod_cast le_max_left _ _
    rw [Int.cast_mul] at h'
    nlinarith only [mul_le_mul_of_nonpos_right hl h, h']

/-- A checked dual bounds the surplus of every real point satisfying its physical rows. -/
theorem cert_sound {ctx : Context k} {phase : Phase k} {cert : Cert k}
    (hc : certOK ctx phase cert = true) (x : Coord k → ℝ)
    (hbox : ∀ i, (lower6 i : ℝ) ≤ 6 * x i ∧ 6 * x i ≤ (upper6 phase i : ℝ))
    (hrow : ∀ row : Row k, row.allowed ctx phase = true → (row.line ctx).eval x ≤ (row.line ctx).bound) :
    dot x (objective ctx.order) + ctx.order ≤ 0 := by
  simp only [certOK, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨hden, hrows⟩, hcheck⟩ := hc
  let R := residual ctx cert
  let A := cert.terms.map fun (row, w) => (w : ℝ) * (row.line ctx).eval x
  let B := cert.terms.map fun (row, w) => (w : ℝ) * ((row.line ctx).bound : ℝ)
  have hAB : A.sum ≤ B.sum := List.sum_le_sum fun p hp =>
    mul_le_mul_of_nonneg_left (hrow _ (List.all_eq_true.mp hrows _ hp)) (Nat.cast_nonneg _)
  have hsum : (cert.denom : ℝ) * dot x (objective ctx.order) = A.sum + dot x R := by
    rw [← weighted_eq ctx x cert.terms]
    dsimp only [dot, R, residual]
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, sub_mul, mul_assoc,
      Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  have hboxR : 6 * dot x R ≤ ∑ i, ((max (lower6 i * R i) (upper6 phase i * R i) : ℤ) : ℝ) := by
    rw [dot, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => box_term (hbox i).1 (hbox i).2
  have hcheck' : 6 * ((ctx.order : ℝ) * cert.denom + B.sum) +
      ∑ i, ((max (lower6 i * R i) (upper6 phase i * R i) : ℤ) : ℝ) ≤ 0 := by
    have hc' : (↑(6 * ((ctx.order : ℤ) * cert.denom +
      (cert.terms.map fun (row, weight) => (weight : ℤ) * (row.line ctx).bound).sum) +
      ((List.finRange (2 * k + 2)).map fun i =>
        max (lower6 i * R i) (upper6 phase i * R i)).sum) : ℝ) ≤ 0 := by exact_mod_cast hcheck
    push_cast only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Int.cast_list_sum] at hc'
    simpa only [B, List.map_map, Function.comp_def, Int.cast_mul, Int.cast_natCast,
      ← List.sum_toFinset _ (List.nodup_finRange _), List.toFinset_finRange] using hc'
  have hden' : (0 : ℝ) < cert.denom := by exact_mod_cast hden
  by_contra! h
  have hh := mul_pos hden' h
  nlinarith only [hsum, hboxR, hcheck', hAB, hh]

/-- A fully checked table supplies a sound dual for the selected phase. -/
theorem table_sound {ctx : Context k} {table : Array (Cert k)} (h : TableOK ctx table)
    (phase : Phase k) (x : Coord k → ℝ)
    (hbox : ∀ i, (lower6 i : ℝ) ≤ 6 * x i ∧ 6 * x i ≤ (upper6 phase i : ℝ))
    (hrow : ∀ row : Row k, row.allowed ctx phase = true → (row.line ctx).eval x ≤ (row.line ctx).bound) :
    dot x (objective ctx.order) + ctx.order ≤ 0 :=
  cert_sound (h phase) x hbox hrow

end Erdos361.Certificates.Row17Saturated
