module

public import Erdos361.Certificates.Kernel
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact elimination of strict and non-strict affine inequalities

Fourier–Motzkin elimination on rows with `SQ` coefficients. A row carries a strictness flag,
so the checker can refute a system whose closure is feasible at one boundary point, such as
`score > bound` on a polytope whose maximum of `score - bound` is exactly zero. A combined row
is strict when either of its rows is. After every variable is eliminated, a row `0 ≤ c` with
`c < 0`, or `0 < c` with `c ≤ 0`, refutes the system.
-/

@[expose] public section

namespace Erdos361.Certificates.LevBranches

/-- An affine inequality `∑ coeff i * x i ≤ rhs`, strict when `strict` is set. -/
structure Row (n : ℕ) where
  /-- Coefficients in order of the remaining variables. -/
  coeff : Fin n → SQ
  /-- The right side. -/
  rhs : SQ
  /-- Whether the inequality is strict. -/
  strict : Bool

/-- The value of the linear form of a row. -/
def Row.lhs {n : ℕ} (r : Row n) (x : Fin n → ℝ) : ℝ :=
  ∑ i, ((r.coeff i).val : ℝ) * x i

/-- A real vector satisfies the row. -/
def Row.Holds {n : ℕ} (r : Row n) (x : Fin n → ℝ) : Prop :=
  r.lhs x ≤ (r.rhs.val : ℝ) ∧ (r.strict = true → r.lhs x < (r.rhs.val : ℝ))

/-- Keep a row whose first coefficient is zero, dropping that coordinate. -/
def Row.drop {n : ℕ} (r : Row (n + 1)) : Row n :=
  ⟨fun i => r.coeff i.succ, r.rhs, r.strict⟩

/-- Multiply two rows by the magnitudes of the opposite first coefficients and add,
eliminating their first coordinate. -/
def Row.combine {n : ℕ} (p m : Row (n + 1)) : Row n :=
  ⟨fun i => SQ.sub (SQ.mul (p.coeff 0) (m.coeff i.succ)) (SQ.mul (m.coeff 0) (p.coeff i.succ)),
    SQ.sub (SQ.mul (p.coeff 0) m.rhs) (SQ.mul (m.coeff 0) p.rhs), p.strict || m.strict⟩

/-- One elimination step keeps the zero rows and pairs positive with negative rows. -/
def eliminate {n : ℕ} (rs : List (Row (n + 1))) : List (Row n) :=
  (rs.filter fun r => SQ.le (r.coeff 0) (SQ.ofNat 0) && SQ.le (SQ.ofNat 0) (r.coeff 0)).map
      Row.drop ++
    (rs.filter fun r => SQ.lt (SQ.ofNat 0) (r.coeff 0)).flatMap fun p =>
      (rs.filter fun r => SQ.lt (r.coeff 0) (SQ.ofNat 0)).map (p.combine ·)

/-- Eliminate every variable. -/
def eliminateAll : (n : ℕ) → List (Row n) → List (Row 0)
  | 0, rs => rs
  | n + 1, rs => eliminateAll n (eliminate rs)

/-- A row without variables that no real vector satisfies. -/
def Row.contradictory (r : Row 0) : Bool :=
  SQ.lt r.rhs (SQ.ofNat 0) || (r.strict && SQ.le r.rhs (SQ.ofNat 0))

/-- The rows have no common real solution, by elimination. -/
def infeasible {n : ℕ} (rs : List (Row n)) : Bool :=
  (eliminateAll n rs).any Row.contradictory

private theorem lhs_succ {n : ℕ} (r : Row (n + 1)) (x : Fin (n + 1) → ℝ) :
    r.lhs x = ((r.coeff 0).val : ℝ) * x 0 + ∑ i : Fin n, ((r.coeff i.succ).val : ℝ) * x i.succ :=
  Fin.sum_univ_succ _

private theorem holds_drop {n : ℕ} {r : Row (n + 1)} {x : Fin (n + 1) → ℝ}
    (h : r.Holds x) (hz : (r.coeff 0).val = 0) : r.drop.Holds (fun i => x i.succ) := by
  have hl : r.drop.lhs (fun i => x i.succ) = r.lhs x := by
    rw [lhs_succ, hz, Rat.cast_zero, zero_mul, zero_add]
    rfl
  exact ⟨hl ▸ h.1, fun hs => hl ▸ h.2 hs⟩

private theorem holds_combine {n : ℕ} {p m : Row (n + 1)} {x : Fin (n + 1) → ℝ}
    (hp : p.Holds x) (hm : m.Holds x) (hp₀ : 0 < (p.coeff 0).val) (hm₀ : (m.coeff 0).val < 0) :
    (p.combine m).Holds (fun i => x i.succ) := by
  have hc : (0 : ℝ) < (p.coeff 0).val := by exact_mod_cast hp₀
  have he : (0 : ℝ) < -((m.coeff 0).val : ℝ) := by
    rw [neg_pos]
    exact_mod_cast hm₀
  have hl : (p.combine m).lhs (fun i => x i.succ) =
      ((p.coeff 0).val : ℝ) * m.lhs x - ((m.coeff 0).val : ℝ) * p.lhs x := by
    simp only [Row.lhs, Row.combine, SQ.val_sub, SQ.val_mul, Rat.cast_sub, Rat.cast_mul,
      Fin.sum_univ_succ, sub_mul, Finset.sum_sub_distrib, mul_add, Finset.mul_sum, mul_assoc]
    ring
  have hr : ((p.combine m).rhs.val : ℝ) =
      ((p.coeff 0).val : ℝ) * m.rhs.val - ((m.coeff 0).val : ℝ) * p.rhs.val := by
    simp only [Row.combine, SQ.val_sub, SQ.val_mul, Rat.cast_sub, Rat.cast_mul]
  refine ⟨?_, fun hs => ?_⟩
  · rw [hl, hr]
    nlinarith [mul_le_mul_of_nonneg_left hm.1 hc.le, mul_le_mul_of_nonneg_left hp.1 he.le]
  · rw [hl, hr]
    rcases Bool.or_eq_true_iff.mp hs with h | h
    · nlinarith [mul_le_mul_of_nonneg_left hm.1 hc.le, mul_lt_mul_of_pos_left (hp.2 h) he]
    · nlinarith [mul_lt_mul_of_pos_left (hm.2 h) hc, mul_le_mul_of_nonneg_left hp.1 he.le]

/-- The tail of any solution is a solution of the eliminated rows. -/
theorem eliminate_sound {n : ℕ} {rs : List (Row (n + 1))} {x : Fin (n + 1) → ℝ}
    (hx : ∀ r ∈ rs, r.Holds x) :
    ∀ r ∈ eliminate rs, r.Holds (fun i => x i.succ) := by
  intro r hr
  simp only [eliminate, List.mem_append, List.mem_map, List.mem_filter, Bool.and_eq_true,
    List.mem_flatMap, SQ.le_iff, SQ.lt_iff, SQ.val_ofNat, Nat.cast_zero] at hr
  rcases hr with ⟨q, ⟨hq, hz, hz'⟩, rfl⟩ | ⟨p, ⟨hp, hp₀⟩, m, ⟨hm, hm₀⟩, rfl⟩
  · exact holds_drop (hx q hq) (le_antisymm hz hz')
  · exact holds_combine (hx p hp) (hx m hm) hp₀ hm₀

/-- A solution of the rows gives a solution of the fully eliminated rows. -/
theorem eliminateAll_sound :
    ∀ {n : ℕ} {rs : List (Row n)} {x : Fin n → ℝ}, (∀ r ∈ rs, r.Holds x) →
      ∀ r ∈ eliminateAll n rs, r.Holds (fun i => i.elim0)
  | 0, _, x, hx => by
    have h : x = fun i => i.elim0 := funext fun i => i.elim0
    exact h ▸ hx
  | n + 1, rs, x, hx => @eliminateAll_sound n (eliminate rs) (fun i => x i.succ) (eliminate_sound hx)

/-- A verified infeasibility test excludes every real solution. -/
theorem infeasible_sound {n : ℕ} {rs : List (Row n)} (h : infeasible rs = true)
    (x : Fin n → ℝ) (hx : ∀ r ∈ rs, r.Holds x) : False := by
  obtain ⟨r, hr, hc⟩ := List.any_eq_true.mp h
  obtain ⟨h₁, h₂⟩ := eliminateAll_sound hx r hr
  have hl : r.lhs (fun i => i.elim0) = 0 := Fin.sum_univ_zero _
  rw [hl] at h₁ h₂
  rcases Bool.or_eq_true_iff.mp hc with hc | hc
  · have hc' : (r.rhs.val : ℝ) < 0 := by
      have := (SQ.lt_iff _ _).mp hc
      rw [SQ.val_ofNat, Nat.cast_zero] at this
      exact_mod_cast this
    exact hc'.not_ge h₁
  · obtain ⟨hs, hc⟩ := Bool.and_eq_true_iff.mp hc
    have hc' : (r.rhs.val : ℝ) ≤ 0 := by
      have := (SQ.le_iff _ _).mp hc
      rw [SQ.val_ofNat, Nat.cast_zero] at this
      exact_mod_cast this
    exact (h₂ hs).not_ge hc'

end Erdos361.Certificates.LevBranches
