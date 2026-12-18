module

public import Erdos361.Certificates.Ranks.Bounds
import Erdos361.Certificates.Ranks.Row13Data0

/-! # The rank bound for row 13 at odd orders from eleven through sixty-nine -/

@[expose] public section

namespace Erdos361.Certificates.Ranks

/-- At odd orders `11` to `69` that do not divide `30`, the rank costs force the
remaining mass, including one zero residue of width `c`, below `95 / 396` times `e * c`. -/
theorem row13_finite_bound {e m : ℕ} {c L : ℝ} {z : ℕ → ℝ}
    (he : 11 ≤ e) (he' : e ≤ 69) (hodd : e % 2 = 1) (hmod : ¬e ∣ 30)
    (hm : m ≤ (e - 1) / 2) (hc : 0 ≤ c) (hL : 17 * c / 12 ≤ L) (hz : RankCosts 30 e m L z) :
    (m + 1 : ℝ) * c - (∑ j ∈ Finset.Icc 1 m, z j) ≤ e * (95 / 396) * c := by
  let i := (e - 11) / 2
  have heq : 11 + 2 * i = e := by omega
  have hlen : row13Chunk0.length = 30 := by decide +kernel
  have hi : i < row13Chunk0.length := by omega
  obtain ⟨w, hw⟩ := ordersOK_find row13Chunk0_ok hi (heq.symm ▸ hmod) (heq.symm ▸ hm)
  exact row13OK_sound (by omega) hc hL hz (heq ▸ hw)

end Erdos361.Certificates.Ranks
