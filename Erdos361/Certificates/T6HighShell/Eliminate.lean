module

public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Exact elimination of affine inequalities in the high donor shells -/

@[expose] public section

namespace Erdos361.Certificates.T6HighShell

/-- An affine upper bound on a finite real vector. -/
structure Bound (n : ℕ) where
  /-- Coefficients in order of the remaining variables. -/
  coeff : Fin n → ℚ
  /-- Upper bound on the linear form. -/
  rhs : ℚ

/-- A real vector satisfies the stated rational upper bound. -/
def Bound.Holds {n : ℕ} (b : Bound n) (x : Fin n → ℝ) : Prop :=
  ∑ i, (b.coeff i : ℝ) * x i ≤ (b.rhs : ℝ)

/-- Keep a row whose first coefficient is zero, dropping that coordinate. -/
def Bound.drop {n : ℕ} (b : Bound (n + 1)) : Bound n :=
  ⟨fun i => b.coeff i.succ, b.rhs⟩

/-- Multiply two rows by the positive magnitudes of the opposite first
coefficients and add, eliminating their first coordinate. -/
def Bound.combine {n : ℕ} (p m : Bound (n + 1)) : Bound n :=
  ⟨fun i => p.coeff 0 * m.coeff i.succ - m.coeff 0 * p.coeff i.succ,
    p.coeff 0 * m.rhs - m.coeff 0 * p.rhs⟩

/-- One elimination step keeps the zero rows and pairs positive with negative rows. -/
def eliminate {n : ℕ} (bs : List (Bound (n + 1))) : List (Bound n) :=
  (bs.filter fun b => b.coeff 0 == 0).map Bound.drop ++
    (bs.filter fun b => decide (0 < b.coeff 0)).flatMap fun p =>
      (bs.filter fun b => decide (b.coeff 0 < 0)).map (p.combine ·)

private theorem holds_drop {n : ℕ} {b : Bound (n + 1)} {x : Fin (n + 1) → ℝ}
    (h : b.Holds x) (hz : b.coeff 0 = 0) : b.drop.Holds (fun i => x i.succ) := by
  unfold Bound.Holds at h ⊢
  rw [Fin.sum_univ_succ, hz, Rat.cast_zero, zero_mul, zero_add] at h
  exact h

private theorem holds_combine {n : ℕ} {p m : Bound (n + 1)} {x : Fin (n + 1) → ℝ}
    (hp : p.Holds x) (hm : m.Holds x) (hp₀ : 0 ≤ p.coeff 0) (hm₀ : m.coeff 0 ≤ 0) :
    (p.combine m).Holds (fun i => x i.succ) := by
  unfold Bound.Holds at hp hm ⊢
  rw [Fin.sum_univ_succ] at hp hm
  have hp' : (0 : ℝ) ≤ p.coeff 0 := by exact_mod_cast hp₀
  have hm' : (m.coeff 0 : ℝ) ≤ 0 := by exact_mod_cast hm₀
  simp only [Bound.combine, Rat.cast_sub, Rat.cast_mul, sub_mul, mul_assoc, Finset.sum_sub_distrib,
    ← Finset.mul_sum]
  linarith only [mul_le_mul_of_nonneg_left hp (neg_nonneg.mpr hm'),
    mul_le_mul_of_nonneg_left hm hp']

/-- The tail of any solution is a solution of the eliminated rows. -/
theorem eliminate_sound {n : ℕ} {bs : List (Bound (n + 1))} {x : Fin (n + 1) → ℝ}
    (hx : ∀ b ∈ bs, b.Holds x) :
    ∀ b ∈ eliminate bs, b.Holds (fun i => x i.succ) := by
  intro b hb
  simp only [eliminate, List.mem_append, List.mem_map, List.mem_filter, beq_iff_eq,
    List.mem_flatMap, decide_eq_true_eq] at hb
  rcases hb with ⟨r, ⟨hr, hz⟩, rfl⟩ | ⟨p, ⟨hp, hp₀⟩, m, ⟨hm, hm₀⟩, rfl⟩
  · exact holds_drop (hx r hr) hz
  · exact holds_combine (hx p hp) (hx m hm) hp₀.le hm₀.le

/-- A negative constant after all variables have been eliminated proves that
the original three-variable inequalities were infeasible. -/
def infeasible (bs : List (Bound 3)) : Bool :=
  (eliminate (eliminate (eliminate bs))).any fun b => decide (b.rhs < 0)

/-- A verified infeasibility test excludes every real solution. -/
theorem infeasible_sound {bs : List (Bound 3)} (h : infeasible bs = true)
    (x : Fin 3 → ℝ) (hx : ∀ b ∈ bs, b.Holds x) : False := by
  obtain ⟨b, hb, hc⟩ := List.any_eq_true.mp h
  have hw := eliminate_sound (eliminate_sound (eliminate_sound hx)) b hb
  have hc' : (b.rhs : ℝ) < 0 := by exact_mod_cast of_decide_eq_true hc
  simp only [Bound.Holds, Finset.univ_eq_empty, Finset.sum_empty] at hw
  exact hc'.not_ge hw

end Erdos361.Certificates.T6HighShell
