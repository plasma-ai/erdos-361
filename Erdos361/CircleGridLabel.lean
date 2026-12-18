module

public import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith

@[expose] public section

namespace Erdos361

/-- The coordinate of a point of the circle in the half-open interval `[0,1)`. -/
noncomputable def circleRep (z : UnitAddCircle) : ℝ := AddCircle.equivIco (1 : ℝ) 0 z

theorem circleRep_mem (z : UnitAddCircle) : circleRep z ∈ Set.Ico 0 1 := by
  simpa [circleRep] using (AddCircle.equivIco (1 : ℝ) 0 z).property

@[simp] theorem coe_circleRep (z : UnitAddCircle) : (circleRep z : UnitAddCircle) = z :=
  AddCircle.coe_equivIco

theorem circleRep_coe {t : ℝ} (ht : t ∈ Set.Ico 0 1) : circleRep (t : UnitAddCircle) = t :=
  AddCircle.equivIco_coe_of_mem (by simpa using ht)

theorem circleGrid_floor_lt (H : ℕ) [NeZero H] (z : UnitAddCircle) :
    ⌊H * circleRep z⌋₊ < H := by
  have hH : (0 : ℝ) < H := Nat.cast_pos.mpr (NeZero.pos H)
  exact (Nat.floor_lt' (NeZero.ne H)).mpr (by simpa using mul_lt_mul_of_pos_left (circleRep_mem z).2 hH)

/-- Open arcs are indexed by their left endpoint; the Boolean distinguishes that
endpoint from the interior of its arc. -/
noncomputable def circleGridLabel (H : ℕ) [NeZero H] (z : UnitAddCircle) : Fin H × Bool :=
  (⟨⌊H * circleRep z⌋₊, circleGrid_floor_lt H z⟩,
    decide (H * circleRep z = (⌊H * circleRep z⌋₊ : ℝ)))

theorem circleGridLabel_eq_open_iff (H : ℕ) [NeZero H] (z : UnitAddCircle) (j : Fin H) :
    circleGridLabel H z = (j, false) ↔
      (j.val : ℝ) < H * circleRep z ∧ H * circleRep z < j.val + 1 := by
  let t := (H : ℝ) * circleRep z
  have ht : 0 ≤ t := mul_nonneg (Nat.cast_nonneg _) (circleRep_mem z).1
  change (⟨⌊t⌋₊, _⟩, decide (t = (⌊t⌋₊ : ℝ))) = (j, false) ↔ _
  simp only [Prod.mk.injEq, Fin.ext_iff, decide_eq_false_iff_not]
  constructor
  · rintro ⟨h, hne⟩
    change (j.val : ℝ) < t ∧ t < j.val + 1
    rw [← h]
    exact ⟨lt_of_le_of_ne (Nat.floor_le ht) (Ne.symm hne), Nat.lt_floor_add_one t⟩
  · rintro ⟨hlo, hhi⟩
    have h : ⌊t⌋₊ = j.val := Nat.floor_eq_on_Ico _ _ ⟨hlo.le, hhi⟩
    exact ⟨h, by rw [h]; exact ne_of_gt hlo⟩

theorem circleGridLabel_eq_endpoint_iff (H : ℕ) [NeZero H] (z : UnitAddCircle) (j : Fin H) :
    circleGridLabel H z = (j, true) ↔ H * circleRep z = (j.val : ℝ) := by
  let t := (H : ℝ) * circleRep z
  change (⟨⌊t⌋₊, _⟩, decide (t = (⌊t⌋₊ : ℝ))) = (j, true) ↔ t = _
  simp only [Prod.mk.injEq, Fin.ext_iff, decide_eq_true_eq]
  constructor
  · rintro ⟨h, ht⟩
    simpa [h] using ht
  · intro h
    simp [h]

end Erdos361
