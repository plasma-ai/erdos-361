module

public import Erdos361.Certificates.T6Order50.Cover
public import Erdos361.Certificates.T6Order50.WidthData
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-! # The order-50 individual-width bound -/

@[expose] public section

namespace Erdos361.Certificates.T6Order50

/-- The largest computed individual-width bound of the 14 enumerated cores. -/
theorem directWidth_le_of_mem {core : List ℕ} (hcore : core ∈ cores) :
    directWidth core ≤ 200911497610339 / 4026979687500000 := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hcore
  rw [← getElem!_pos cores i hi]
  have hbound : i < 14 := hi
  interval_cases i
  · rw [checkedWidth0]
  · rw [checkedWidth1]
  · rw [checkedWidth2]
  · rw [checkedWidth3]
  · rw [checkedWidth4]
  · rw [checkedWidth5]; norm_num
  · rw [checkedWidth6]; norm_num
  · rw [checkedWidth7]; norm_num
  · rw [checkedWidth8]; norm_num
  · rw [checkedWidth9]; norm_num
  · rw [checkedWidth10]; norm_num
  · rw [checkedWidth11]; norm_num
  · rw [checkedWidth12]; norm_num
  · rw [checkedWidth13]; norm_num

/-- The individual width inequalities at a checked core give mass below `3/56`. -/
theorem normalized_width_lt_benchmark {core : List ℕ} {w : ℕ → ℝ}
    (hcore : core ∈ cores) (hw : WidthsHold core w) :
    (∑ r ∈ Finset.range 50, w r) / 50 < 3 / 56 := by
  apply (normalized_width_le_direct hw).trans_lt
  have hr : directWidth core < 3 / 56 := (directWidth_le_of_mem hcore).trans_lt (by norm_num)
  have hc : (directWidth core : ℝ) < ((3 / 56 : ℚ) : ℝ) := Rat.cast_lt.mpr hr
  simpa only [Rat.cast_div, Rat.cast_ofNat] using hc

end Erdos361.Certificates.T6Order50
