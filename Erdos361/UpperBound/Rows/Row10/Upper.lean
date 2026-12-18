module

public import Erdos361.UpperBound.Shared.Scaled
import Erdos361.UpperBound.Rows.Row10.High
import Erdos361.UpperBound.Rows.Row10.Ordinary
import Erdos361.UpperBound.Rows.Row10.OrderFiveConductor
import Erdos361.UpperBound.Rows.Row10.Rank
import Erdos361.UpperBound.Rows.Row10.SmallMin
import Mathlib.Tactic.Linarith

/-! # The full scale cover for the upper cutoffs of row 10 -/

@[expose] public section

open Filter

namespace Erdos361

/-- The vanishing and small minimum scales are covered after excluding the three conductors. -/
theorem row10_small_min_scaled {c : ℝ} (hlo : 9 / 22 ≤ c) (hhi : c ≤ 17 / 36) :
    ScaledPrefixBound 6 c (2 / 5 * c - 1 / 20) 0 (1 / 100) := by
  apply Shared.scaledPrefixBound_of_profiles
  intro U S P a hP hS _ _ ha hex
  have hr : (2 * c - 1 / 4) / 5 < P c := by linarith
  have h5 : ¬ Row10.HasConductor U S 5 c :=
    fun h => hr.not_ge (Row10.profile_le_of_orderFive_conductor hP hlo hhi h)
  obtain ⟨b, hb, hleft, hright⟩ := Certificates.T1Windows.exists_ordinary_strip hlo hhi
  obtain ⟨C7, C9, hm7, hm9, hC7, hC9⟩ := Certificates.T1Windows.smallCeilingRows hb
  have hcaps := Row10.strip_conductors_excluded hP (hS.mono fun _ h => h.1) hlo hhi hr hb hleft hright
  have h7 : ¬ Row10.HasConductor U S 7 (1 / 3) := fun h => hcaps (C7, 1) hm7 (h.mono hC7)
  have h9 : ¬ Row10.HasConductor U S 9 (1 / 3) := fun h => hcaps (C9, 2) hm9 (h.mono hC9)
  linarith [Row10.smallMin_profile_saving hP hS hlo hhi ha h5 h7 h9]

/-- At the upper cutoffs the small, ordinary, rank, and large-minimum windows cover `[0,c]`. -/
theorem row10_upper_scaled {c : ℝ} (hlo : 9 / 22 ≤ c) (hhi : c ≤ 17 / 36) :
    ScaledPrefixBound 6 c (2 / 5 * c - 1 / 20) 0 c := by
  apply ScaledPrefixBound.of_cover
  intro a ha0 hac
  rcases le_or_gt a (1 / 100) with ha | ha
  · exact ⟨0, 1 / 100, ha0, ha, row10_small_min_scaled hlo hhi⟩
  rcases le_or_gt a (2 / 25) with ha' | ha'
  · exact ⟨1 / 100, 2 / 25, ha.le, ha', row10_ordinary_scaled hlo hhi⟩
  rcases le_or_gt a ((2 * c - 1 / 4) / 5) with hr | hr
  · exact ⟨2 / 25, _, ha'.le, hr, row10_rank_scaled hlo hhi⟩
  rcases le_or_gt c (7 / 16) with hc | hc
  · exact ⟨1 / 2 - c, c, by linarith, hac, row10_high_lower_scaled hlo hc⟩
  · exact ⟨2 * c - 6 * ((2 * c - 1 / 4) / 5), c, by linarith, hac, row10_high_upper_scaled hc.le hhi⟩

end Erdos361
