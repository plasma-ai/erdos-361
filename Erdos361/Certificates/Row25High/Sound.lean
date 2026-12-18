module

public import Erdos361.Certificates.Row25High.Checker
public import Erdos361.Certificates.Dual
import Mathlib.Data.Rat.BigOperators

/-! # Soundness of the High dual arithmetic -/

@[expose] public section

namespace Erdos361.Certificates.Row25High

/-- Every checked dual bounds the sum of masses satisfying its rows. -/
theorem dual_le {rows : Dual} {size : ℕ} {goal : ℚ} (h : dualOK rows size goal = true)
    (m : ℕ → ℝ) (hm : ∀ i, 0 ≤ m i)
    (hrows : ∀ r ∈ rows,
      ∑ i ∈ Finset.range size, (r.coefficient i : ℝ) * m i ≤ (r.cap : ℝ)) :
    ∑ i ∈ Finset.range size, m i ≤ (goal : ℝ) := by
  simp only [dualOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hw, hload⟩, hcost⟩ := h
  have hloadR (i : ℕ) (hi : i < size) :
      (1 : ℝ) ≤ (rows.map fun r => (r.weight : ℝ) * (r.coefficient i : ℝ)).sum := by
    have hi' := Rat.cast_le (K := ℝ).mpr (hload i (List.mem_range.mpr hi))
    simpa only [Dual.load, Rat.cast_one, Rat.cast_list_sum, List.map_map, Function.comp_def,
      Rat.cast_mul, Rat.cast_intCast] using hi'
  have hsum := sum_le_of_dual rows size (fun r => (r.weight : ℝ))
    (fun r i => (r.coefficient i : ℝ)) (fun r => (r.cap : ℝ)) m hm
    (fun r hr => by exact_mod_cast (hw r hr).2) hrows hloadR
  have hcostR := Rat.cast_le (K := ℝ).mpr hcost
  simp only [Dual.cost, Rat.cast_list_sum, List.map_map, Function.comp_def, Rat.cast_mul] at hcostR
  exact hsum.trans hcostR

end Erdos361.Certificates.Row25High
