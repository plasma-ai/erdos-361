module

public import Erdos361.CircleGridLabel
public import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Tactic.Linarith

@[expose] public section

namespace Erdos361

def reflectGridIndex {H : ℕ} [NeZero H] : Fin H × Bool → Fin H × Bool
  | (j, false) => (j.rev, false)
  | (j, true) => (-j, true)

theorem reflectGridIndex_involutive {H : ℕ} [NeZero H] :
    Function.Involutive (reflectGridIndex (H := H)) := by
  rintro ⟨j, b⟩
  cases b <;> simp [reflectGridIndex]

/-- Reflection of the open cell based at `j` is the open cell immediately
before `-j`. The endpoint at `j` is sent to the endpoint at `-j`. -/
def circleGridReflection (H : ℕ) [NeZero H] : Equiv.Perm (Fin H × Bool) where
  toFun := reflectGridIndex
  invFun := reflectGridIndex
  left_inv := reflectGridIndex_involutive
  right_inv := reflectGridIndex_involutive

@[simp] theorem circleGridReflection_open (H : ℕ) [NeZero H] (j : Fin H) :
    circleGridReflection H (j, false) = (j.rev, false) := rfl

@[simp] theorem circleGridReflection_endpoint (H : ℕ) [NeZero H] (j : Fin H) :
    circleGridReflection H (j, true) = (-j, true) := rfl

theorem circleGridReflection_involutive (H : ℕ) [NeZero H] :
    Function.Involutive (circleGridReflection H) := reflectGridIndex_involutive

private theorem circleRep_neg_of_pos (z : UnitAddCircle) (hz : 0 < circleRep z) :
    circleRep (-z) = 1 - circleRep z := by
  have hmem : 1 - circleRep z ∈ Set.Ico 0 1 := ⟨by linarith [(circleRep_mem z).2], by linarith⟩
  have hcoe : ((1 - circleRep z : ℝ) : UnitAddCircle) = -z := by
    rw [AddCircle.coe_sub, AddCircle.coe_period, coe_circleRep, zero_sub]
  rw [← hcoe]
  exact circleRep_coe hmem

/-- The uniform circle grid is equivariant under negation, including points
lying exactly at a grid endpoint. -/
theorem circleGridLabel_neg (H : ℕ) [NeZero H] (z : UnitAddCircle) :
    circleGridLabel H (-z) = circleGridReflection H (circleGridLabel H z) := by
  have hH : (0 : ℝ) < H := Nat.cast_pos.mpr (NeZero.pos H)
  generalize hj : circleGridLabel H z = label
  obtain ⟨j, b⟩ := label
  cases b
  · obtain ⟨hlo, hhi⟩ := (circleGridLabel_eq_open_iff H z j).mp hj
    have hz : 0 < circleRep z := pos_of_mul_pos_right (Nat.cast_nonneg j.val |>.trans_lt hlo) hH.le
    rw [circleGridReflection_open, circleGridLabel_eq_open_iff, circleRep_neg_of_pos z hz, mul_sub,
      mul_one, Fin.val_rev, Nat.cast_sub j.isLt, Nat.cast_succ]
    exact ⟨by linarith, by linarith⟩
  · have he := (circleGridLabel_eq_endpoint_iff H z j).mp hj
    rw [circleGridReflection_endpoint, circleGridLabel_eq_endpoint_iff]
    by_cases hz : circleRep z = 0
    · have hz' : z = 0 := by rw [← coe_circleRep z, hz]; rfl
      have hj0 : j = 0 := by
        have hjv : (j.val : ℝ) = 0 := by simpa [hz] using he.symm
        exact Fin.ext (by simpa using Nat.cast_eq_zero.mp hjv)
      simpa [hz', hj0] using he
    · have hpos := lt_of_le_of_ne (circleRep_mem z).1 (Ne.symm hz)
      have hj0 : j ≠ 0 := by
        intro h
        apply (mul_pos hH hpos).ne'
        simpa [h] using he
      rw [Fin.val_neg, ite_eq_right hj0, Nat.cast_sub j.isLt.le, circleRep_neg_of_pos z hpos, mul_sub,
        mul_one, he]

/-- When `H` is even, no open cell coincides with its reflection. -/
theorem circleGridReflection_open_ne_self {H : ℕ} [NeZero H] (hH : 2 ∣ H) (j : Fin H) :
    circleGridReflection H (j, false) ≠ (j, false) := by
  intro h
  have hj := congrArg (fun b : Fin H × Bool => b.1.val) h
  change j.rev.val = j.val at hj
  rw [Fin.val_rev] at hj
  obtain ⟨k, hk⟩ := hH
  have := j.isLt
  omega

end Erdos361
