module

public import Erdos361.Exact.TenSideMidData
import Erdos361.Exact.TenSideMidCentralGrid
import Erdos361.Exact.TenSideMidDouble

/-! # Excluding the middle switch scales by double growth and the central grid -/

@[expose] public section

namespace Erdos361.Reciprocal

/-- Double growth forces a positive donor and the unit bracket,
whose checked grid excludes the switch mass. -/
theorem ten_side_mid_central {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (D : TenSideMidSwitch U S P a)
    (ha : 1099 / 20000 ≤ a) (hb : a < 24 / 385) : False := by
  obtain ⟨hc, hp⟩ := ten_side_mid_double D ha hb
  obtain ⟨b, y, H⟩ := ten_side_mid_central_lev D ha hc hp
  exact ten_side_mid_central_grid D H

end Erdos361.Reciprocal
