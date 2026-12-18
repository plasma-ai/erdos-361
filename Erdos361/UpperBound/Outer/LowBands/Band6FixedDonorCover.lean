module

public import Erdos361.Certificates.LowBandsResidual.Band6PlainCells
public import Erdos361.UpperBound.Outer.LowBands.Band6FrozenCover
import Mathlib.Tactic.NormNum

/-! # Fixed top bounds on the band-six donor intervals -/

@[expose] public section

namespace Erdos361

open Certificates Certificates.LowBandsResidual
open Certificates.BandsScalar (real le_real)

/-- The two source intervals whose diverging top branch uses a donor. -/
def band6DonorCells : List Band6TerminalCell :=
  [band6PlainCell ⟨33, 447⟩ ⟨69, 895⟩ 2, band6PlainCell ⟨69, 895⟩ ⟨9, 111⟩ 2]

private theorem band6DonorCells_fixed_checked : band6DonorCells.all (fun c =>
    c.check && (band6FrozenRowSum c true).le (NQ.ofFrac 1 56)) = true := by
  decide +kernel

/-- The bounded top branch of each donor interval closes by its ordinary
frozen row caps. -/
theorem band6_fixed_donor_rows_le {c : Band6TerminalCell} (hc : c ∈ band6DonorCells)
    {a : ℝ} {mass : ℕ → ℝ} (ha : 0 < a) (hlo : real c.lo < a) (hhi : a ≤ real c.hi)
    (hm : ScalarRowModel 6 a residualSmall6 residualLarge6 (real (band6TopCap true))
      (real (band6StripCap true)) mass) :
    ∑ i ∈ Finset.range ⌊bandJoin 6 / a⌋₊, mass i ≤ 1 / 56 := by
  have hok := List.all_eq_true.mp band6DonorCells_fixed_checked c hc
  simp only [Bool.and_eq_true] at hok
  rw [band6Terminal_floor hok.1 ha hlo hhi]
  have hsum := band6FrozenRowSum_sound (fixed := true)
    (fun i hi => band6_frozen_row_le hok.1 ha hlo hhi hm (i := i) hi)
  have hbase := le_real hok.2
  norm_num [real, NQ.val_ofFrac] at hbase
  exact hsum.trans hbase

end Erdos361
