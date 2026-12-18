module

public import Erdos361.Certificates.T1Conductor.Gates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Cutoff geometry of the conductor tables -/

@[expose] public section

namespace Erdos361.Certificates.T1Conductor

/-- The target for each order, after relabeling by a unit. -/
def target (e : ℕ) : ℕ := if e = 9 then 3 else 1

/-- The orders covered by the upper-cutoff conductor tables. -/
def Supported (e : ℕ) : Prop := e = 7 ∨ e = 9 ∨ e = 11 ∨ e = 13

/-- A table's cutoff and conductor values. -/
def gates (e : ℕ) : List Gate :=
  match e with
  | 7 => gates7
  | 9 => gates9
  | 11 => gates11
  | 13 => gates13
  | _ => []

/-- Verify the geometric hypotheses and compare the bound with the ramp at the left endpoint. -/
def geometryOK (g : Gate) : Bool :=
  NQ.le (NQ.ofFrac 1 3) g.cutoff && NQ.le g.cutoff (NQ.ofFrac 1 2) &&
    NQ.le g.ceiling g.cutoff && NQ.le (NQ.add g.cutoff g.ceiling) (NQ.ofNat 1) &&
    NQ.le (NQ.add (NQ.nsmul 5 g.bound) (NQ.ofFrac 1 4)) (NQ.nsmul 2 g.left)

/-- Every supplied conductor gate has the required geometry. -/
theorem gate_geometries : (gates7 ++ gates9 ++ gates11 ++ gates13).all geometryOK = true := by
  decide +kernel

/-- All data gates support the physical word rows and bound the increase across the strip. -/
theorem gate_geometry {e : ℕ} {g : Gate} (he : Supported e) (hg : g ∈ gates e) :
    (1 : ℝ) / 3 ≤ g.cutoff.val ∧ (g.cutoff.val : ℝ) ≤ 1 / 2 ∧
      (0 : ℝ) ≤ g.ceiling.val ∧ (g.ceiling.val : ℝ) ≤ g.cutoff.val ∧
      (g.cutoff.val : ℝ) + g.ceiling.val ≤ 1 ∧
      (g.bound.val : ℝ) ≤ (2 * (g.left.val : ℝ) - 1 / 4) / 5 := by
  have hh : g ∈ gates7 ++ gates9 ++ gates11 ++ gates13 := by
    rcases he with rfl | rfl | rfl | rfl
    all_goals simp only [gates] at hg
    all_goals simp [hg]
  have h := List.all_eq_true.mp gate_geometries g hh
  simp only [geometryOK, Bool.and_eq_true_iff] at h
  obtain ⟨⟨⟨⟨hlo, hhi⟩, hC⟩, hsum⟩, hval⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hr : ((NQ.ofFrac 1 3).val : ℝ) ≤ g.cutoff.val := by exact_mod_cast (NQ.le_iff _ _).mp hlo
    simpa [NQ.val_ofFrac] using hr
  · have hr : (g.cutoff.val : ℝ) ≤ (NQ.ofFrac 1 2).val := by exact_mod_cast (NQ.le_iff _ _).mp hhi
    simpa [NQ.val_ofFrac] using hr
  · exact_mod_cast NQ.val_nonneg g.ceiling
  · exact_mod_cast (NQ.le_iff _ _).mp hC
  · exact_mod_cast (show g.cutoff.val + g.ceiling.val ≤ (1 : ℚ) by
      simpa [NQ.val_add, NQ.val_ofNat] using (NQ.le_iff _ _).mp hsum)
  · have hr := (NQ.le_iff _ _).mp hval
    rw [NQ.val_add, NQ.val_nsmul, NQ.val_nsmul] at hr
    have hreal : 5 * (g.bound.val : ℝ) + ((NQ.ofFrac 1 4).val : ℝ) ≤ 2 * (g.left.val : ℝ) := by
      exact_mod_cast hr
    norm_num [NQ.val_ofFrac] at hreal
    linarith

end Erdos361.Certificates.T1Conductor
