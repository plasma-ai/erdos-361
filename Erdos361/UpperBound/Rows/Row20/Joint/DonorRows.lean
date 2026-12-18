module

public import Erdos361.Certificates.Row20Joint.DonorData
public import Erdos361.UpperBound.Rows.Row20.Joint.Donor
public import Erdos361.UpperBound.Rows.Row20.Joint.Rows

/-! # Closing the donor rows in the joint fixed and moving cover -/

@[expose] public section

namespace Erdos361.Row20.Joint

/-- Every row in the cover is standard or a checked translated donor. -/
theorem standard_or_donor :
    cells.all (fun c => c.rows.all fun r => standardRowOK c r || isDonorRow r) = true := by
  decide +kernel

/-- The checked translated suffixes supply the remaining physical rows in any subcover. -/
theorem residualProfileRowsOn_donor {s : ℝ} {selected : List Cell}
    (hselected : ∀ c ∈ selected, c ∈ cells) : ResidualProfileRowsOn s selected := by
  intro U S P a c hP hS _ _ _ _ hc _ hsr hal har r hr hrest
  have hsource := hselected c hc
  have hd := List.all_eq_true.mp (List.all_eq_true.mp standard_or_donor c hsource) r hr
  simp only [hrest, Bool.false_or] at hd
  have hsample : c.cutoff s ≤ (sampling c).val := by
    rw [cast_sampling]
    cases hf : c.fixed <;> simp [Cell.cutoff, hf, hsr, anchor]
  exact donorRow_sound hP hS hsample hal har (donorRow_checked hsource hr hd)

/-- At every ramp cutoff, its budgeted doubled and tripled gates supply all
physical certificate rows using the checked donor suffixes. -/
theorem profileRowsOn_of_pairGates {s : ℝ} (hs₀ : left ≤ s) (hs₁ : s ≤ right)
    {selected : List Cell} (hselected : ∀ c ∈ selected, c ∈ cells)
    (hdouble : PairGateAt (max anchor s) 2 (1 / 2))
    (htriple : PairGateAt (max anchor s) 3 (4 / 11)) : ProfileRowsOn s selected :=
  profileRowsOn_of_gates hs₀ hs₁ hselected hdouble htriple
    (residualProfileRowsOn_donor hselected)

end Erdos361.Row20.Joint
