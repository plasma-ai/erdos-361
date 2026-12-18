module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


/-! # A natural-number checker for strict integer affine certificates -/

@[expose] public section

namespace Erdos361.Certificates.Row16MiddleMinimum

/-- An integer affine form, using separate natural-number coefficient vectors. -/
structure Row where
  positive : Fin 5 → ℕ
  negative : Fin 5 → ℕ
  strict : Bool

/-- Evaluate the form at `[s,a,p,m,1]`. -/
noncomputable def Row.eval (r : Row) (x : Fin 5 → ℝ) : ℝ :=
  ∑ j, ((r.positive j : ℝ) - r.negative j) * x j

/-- The inequality attached to this row. -/
def Row.Holds (r : Row) (x : Fin 5 → ℝ) : Prop :=
  if r.strict then 0 < r.eval x else 0 ≤ r.eval x

/-- A single coefficient of the natural weighted sum. -/
def weighted (coeff : Row → Fin 5 → ℕ) (rows : Fin 10 → Row) (w : Fin 10 → ℕ)
    (j : Fin 5) : ℕ := ∑ i, w i * coeff (rows i) j

/-- A valid certificate cancels all variable coordinates and has a negative constant,
or a zero constant with positive weight on a strict input. -/
def branchOK (rows : Fin 10 → Row) (w : Fin 10 → ℕ) : Bool :=
  let pos := weighted Row.positive rows w
  let neg := weighted Row.negative rows w
  (List.finRange 4).all (fun j => pos j.castSucc == neg j.castSucc) &&
    (decide (pos (Fin.last 4) < neg (Fin.last 4)) ||
      (pos (Fin.last 4) == neg (Fin.last 4) &&
        (List.finRange 10).any fun i => (rows i).strict && decide (0 < w i)))

private theorem weighted_eval (rows : Fin 10 → Row) (w : Fin 10 → ℕ) (x : Fin 5 → ℝ) :
    ∑ i, (w i : ℝ) * (rows i).eval x =
      ∑ j, ((weighted Row.positive rows w j : ℝ) - weighted Row.negative rows w j) * x j := by
  simp only [Row.eval, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp only [weighted, Nat.cast_sum, Nat.cast_mul, ← Finset.sum_sub_distrib, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- A checked branch is incompatible with simultaneous validity of its ten input rows. -/
theorem branchOK_sound {rows : Fin 10 → Row} {w : Fin 10 → ℕ} {x : Fin 5 → ℝ}
    (hx : x (Fin.last 4) = 1) (hcheck : branchOK rows w = true)
    (hrows : ∀ i, (rows i).Holds x) : False := by
  simp only [branchOK, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, beq_iff_eq,
    List.any_eq_true, decide_eq_true_eq] at hcheck
  obtain ⟨hzero, hconst⟩ := hcheck
  have hsum := weighted_eval rows w x
  rw [Fin.sum_univ_castSucc (fun j : Fin 5 =>
    ((weighted Row.positive rows w j : ℝ) - weighted Row.negative rows w j) * x j)] at hsum
  have hv : (∑ j : Fin 4,
      ((weighted Row.positive rows w j.castSucc : ℝ) - weighted Row.negative rows w j.castSucc) *
        x j.castSucc) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    rw [hzero j (List.mem_finRange j), sub_self, zero_mul]
  rw [hv, zero_add, hx, mul_one] at hsum
  have hr (i : Fin 10) : 0 ≤ (rows i).eval x := by
    have h := hrows i
    unfold Row.Holds at h
    split at h
    · exact h.le
    · exact h
  have hnonneg (i : Fin 10) : 0 ≤ (w i : ℝ) * (rows i).eval x :=
    mul_nonneg (Nat.cast_nonneg _) (hr i)
  rcases hconst with hconst | ⟨hconst, i, _, hstrict, hw⟩
  · have hc : (weighted Row.positive rows w (Fin.last 4) : ℝ) <
        weighted Row.negative rows w (Fin.last 4) := by exact_mod_cast hconst
    have hp := Finset.sum_nonneg (s := Finset.univ) (fun i _ => hnonneg i)
    linarith only [hsum, hc, hp]
  · have hp : 0 < (rows i).eval x := by simpa [Row.Holds, hstrict] using hrows i
    have hprod : 0 < (w i : ℝ) * (rows i).eval x := mul_pos (Nat.cast_pos.mpr hw) hp
    have hsumpos := Finset.sum_pos' (s := Finset.univ) (fun i _ => hnonneg i)
      ⟨i, Finset.mem_univ _, hprod⟩
    rw [hconst, sub_self] at hsum
    linarith only [hsum, hsumpos]

end Erdos361.Certificates.Row16MiddleMinimum
