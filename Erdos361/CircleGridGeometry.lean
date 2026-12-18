module

public import Erdos361.ArcBoundary
public import Erdos361.CircleGridLabel

public section

open Set

namespace Erdos361

/-- The interior label is exactly the open arc between two consecutive grid points. -/
theorem circleGridLabel_open_fiber (H : ℕ) [NeZero H] (j : Fin H) :
    {z : UnitAddCircle | circleGridLabel H z = (j, false)} =
      circleArc (j.val / H : ℝ) ((j.val + 1 : ℝ) / H) := by
  have hH : (0 : ℝ) < H := Nat.cast_pos.mpr (NeZero.pos H)
  have hj : (j.val : ℝ) + 1 ≤ H := by exact_mod_cast j.isLt
  ext z
  change circleGridLabel H z = (j, false) ↔ z ∈ _
  have hz := coe_mem_circleArc_iff (div_nonneg (Nat.cast_nonneg j.val) hH.le)
    ((div_le_one hH).mpr hj) (circleRep_mem z)
  rw [coe_circleRep] at hz
  rw [circleGridLabel_eq_open_iff, hz]
  simp only [mem_Ioo, div_lt_iff₀ hH, lt_div_iff₀ hH, mul_comm (circleRep z)]

/-- The endpoint label consists of the single point `j / H` on the circle. -/
theorem circleGridLabel_endpoint_fiber (H : ℕ) [NeZero H] (j : Fin H) :
    {z : UnitAddCircle | circleGridLabel H z = (j, true)} =
      {((j.val / H : ℝ) : UnitAddCircle)} := by
  have hH : (0 : ℝ) < H := Nat.cast_pos.mpr (NeZero.pos H)
  have hj : (j.val / H : ℝ) ∈ Ico 0 1 :=
    ⟨div_nonneg (Nat.cast_nonneg _) hH.le, (div_lt_one hH).mpr (by exact_mod_cast j.isLt)⟩
  ext z
  change circleGridLabel H z = (j, true) ↔ z = _
  rw [circleGridLabel_eq_endpoint_iff, mul_comm, ← eq_div_iff hH.ne']
  constructor
  · intro h
    simpa using congrArg (fun x : ℝ => (x : UnitAddCircle)) h
  · rintro rfl
    exact circleRep_coe hj

/-- Every cell, including a boundary singleton, has finite frontier. -/
theorem finite_frontier_circleGridLabel_fiber (H : ℕ) [NeZero H] (b : Fin H × Bool) :
    (frontier {z : UnitAddCircle | circleGridLabel H z = b}).Finite := by
  obtain ⟨j, b⟩ := b
  cases b with
  | false => rw [circleGridLabel_open_fiber]; exact finite_frontier_circleArc _ _
  | true =>
    rw [circleGridLabel_endpoint_fiber]
    exact (finite_singleton _).subset (frontier_subset_closure.trans isClosed_singleton.closure_eq.subset)

end Erdos361
