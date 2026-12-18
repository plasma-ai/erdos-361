module

public import Mathlib.Analysis.Complex.Circle

public section

namespace Erdos361

/-- A common finite binning of the unit circle approximates all unit-valued
characters to the same accuracy. Composing a character with `bin` gives its
phase partition, and `center` gives the constant approximant on each cell. -/
theorem exists_character_bins {δ : ℝ} (hδ : 0 < δ) :
    ∃ B : ℕ, ∃ center : Fin B → ℂ, ∃ bin : ℂ → Fin B,
      (∀ i, ‖center i‖ ≤ 1) ∧ ∀ z : ℂ, ‖z‖ = 1 → ‖z - center (bin z)‖ < δ := by
  classical
  obtain ⟨s, hunit, hs, hcover⟩ := (isCompact_sphere (0 : ℂ) 1).finite_cover_balls hδ
  let := hs.fintype
  let e := Fintype.equivFin s
  have hbin (z : ℂ) (hz : ‖z‖ = 1) : ∃ w : s, ‖z - w.val‖ < δ := by
    obtain ⟨w, hw⟩ := Set.mem_iUnion.mp (hcover (mem_sphere_zero_iff_norm.mpr hz))
    obtain ⟨hws, hzball⟩ := Set.mem_iUnion.mp hw
    exact ⟨⟨w, hws⟩, by simpa only [Metric.mem_ball, dist_eq_norm] using hzball⟩
  let bin (z : ℂ) : s := if hz : ‖z‖ = 1 then (hbin z hz).choose else (hbin 1 norm_one).choose
  refine ⟨Fintype.card s, fun i => (e.symm i).val, fun z => e (bin z), ?_, ?_⟩
  · intro i
    exact (mem_sphere_zero_iff_norm.mp (hunit (e.symm i).property)).le
  · intro z hz
    simpa only [Equiv.symm_apply_apply, bin, dite_eq_left hz] using (hbin z hz).choose_spec

end Erdos361
