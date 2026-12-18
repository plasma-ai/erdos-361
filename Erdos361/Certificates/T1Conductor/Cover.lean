module

public import Erdos361.Certificates.T1Conductor.Geometry
public import Erdos361.Certificates.T1Conductor.Rows
import Erdos361.Certificates.T1Conductor.Sound
import Erdos361.Certificates.T1Conductor.Tables
import Mathlib.Tactic.Linarith

/-! # The upper-cutoff conductor bounds over every positive support -/

@[expose] public section

namespace Erdos361.Certificates.T1Conductor

/-- The check covers the entire prefix mass at every gate in a supported quotient. -/
theorem cap {e : ℕ} {g : Gate} {u : ℕ → ℝ} (he : Supported e) (hg : g ∈ gates e)
    (hw : WordRows e (target e) g.cutoff.val g.ceiling.val u) :
    (∑ r ∈ Finset.range e, u r) ≤ (e : ℝ) * g.bound.val := by
  classical
  let E := (Finset.range e).filter (fun r => 0 < r ∧ 0 < u r)
  have he0 : 0 < e := by rcases he with rfl | rfl | rfl | rfl <;> decide
  have hE (r : ℕ) (hr : r ∈ E) : 0 < r ∧ r < e ∧ r ≠ target e := by
    obtain ⟨hre, hr0, hu⟩ := Finset.mem_filter.mp hr
    refine ⟨hr0, Finset.mem_range.mp hre, ?_⟩
    rintro rfl
    exact hu.ne' hw.absent
  have hbound : E.card ≤ (labels e (target e)).length := by simpa using (support_sublist hE).length_le
  have htable : ∃ es, levelOK e (target e) E.card (gates e) es = true := by
    rcases he with rfl | rfl | rfl | rfl
    · exact order7_checked E.card hbound
    · exact order9_checked E.card hbound
    · exact order11_checked E.card hbound
    · exact order13_checked E.card hbound
  obtain ⟨es, hes⟩ := htable
  obtain ⟨hlo, hhi, -⟩ := gate_geometry he hg
  have hcap := levelOK_sound hes hg hE hlo hhi (fun _ hr => (Finset.mem_filter.mp hr).2.2) hw
  have hsum : (∑ r ∈ insert 0 E, u r) = ∑ r ∈ Finset.range e, u r := by
    apply Finset.sum_subset
    · intro r hr
      rcases Finset.mem_insert.mp hr with rfl | hr
      · exact Finset.mem_range.mpr he0
      · exact Finset.mem_range.mpr (hE r hr).2.1
    · intro r hr hmiss
      have hr0 : 0 < r := Nat.pos_of_ne_zero fun h => hmiss (h.symm ▸ Finset.mem_insert_self 0 E)
      apply le_antisymm _ (hw.nonneg r)
      exact le_of_not_gt fun hu => hmiss (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hr, hr0, hu⟩))
  rwa [hsum] at hcap

end Erdos361.Certificates.T1Conductor
