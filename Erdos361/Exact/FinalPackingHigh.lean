module

public import Erdos361.Exact.FinalPackingGeometry
import Erdos361.Exact.FinalPackingWide
import Erdos361.Exact.FinalPackingStep
import Erdos361.Exact.FinalPackingUnitScore
import Erdos361.Exact.FinalSwitchProfile

/-! # Strictness above the X7 reduction, including the boundary at the gap -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Row24

/-- The common mass floor and the reduced arms exclude all six donor branches. -/
theorem final_packing_high {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (hP : StandingProfile U S P a) (hd : ∀ᶠ n in U, 420 ∣ n)
    (hs : 61 / 140 ≤ s) (hu : s < 4 / 9) (hb : a ≤ (24 * s - 7) / 33)
    (ht : a ≤ 27 / 250) (hx : AboveX7 a s) : P s < (5 * s - 1) / 11 := by
  refine lt_of_le_of_ne (final_eleven_bound hP hd hs hu.le) fun he => ?_
  have hp := (final_packing_upper_floor hP hd hs hu hb he hx).2.2.1
  obtain ⟨c, hc, hm, b, d, f, hbr, hd', hf, hscore⟩ :=
    final_packing_geometry hP hd hs hu hb ht he hx
  have hw := fun {b : ℝ} (h : UpperPackingBranch s a ((5 * s - 1) / 11)
    ((24 * s - 7) / 33) (P (s - 3 * a)) False False b) =>
    final_packing_wide hs hu hb ht hx hp h hd' hf
  cases hbr with
  | wide h => exact hw (.wide h) hscore
  | unitTwo h h₉ => exact hw (.unitTwo h h₉) hscore
  | unitThreeLeft h h₉ => exact hw (.unitThreeLeft h h₉) hscore
  | unitThreeRight h h₉ => exact hw (.unitThreeRight h h₉) hscore
  | stepTwo hv h h₈ h₁₀ =>
    exact final_packing_step hc hm hv hs hu hb ht hp hd' hf h h₈ h₁₀ hscore
  | unitOne hv h₉ h₁₀ hq =>
    exact final_packing_unit_score hc hm hs hu hb ht hv hp hd' hf h₉ h₁₀ hq hscore

end Erdos361.Reciprocal
