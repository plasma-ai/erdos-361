module

public import Erdos361.UpperBound.Rows.Row24.UpperPackingBranches
import Erdos361.UpperBound.Rows.Row3.PowerLayers
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! # The actual donor span at the packing threshold -/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

open Row24 Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

private theorem donor_layer (D : UpperPackingDonor U S P a s)
    (hP : StandingProfile U S P a) {l m : ℝ} (hl : 0 ≤ l) (hlm : l ≤ m) (hm : m ≤ s - 3 * a) :
    (P m - P l) * D.step ≤ m - l := by
  classical
  have : NeZero D.step := ⟨by have := D.step_pos; omega⟩
  have hcut (x : ℝ) (hx : 0 ≤ x) : Tendsto (fun n : ℕ => (⌊x * (n : ℝ)⌋₊ : ℝ) / n) U (𝓝 x) :=
    tendsto_div_of_abs_sub_le hP.le_atTop (Eventually.of_forall (abs_floor_sub_le hx))
  have h := Row3.layer_le_of_labels hP (hcut l hl) (hcut m (hl.trans hlm)) {D.label} (by
    filter_upwards [D.prefix_class] with n hn
    refine ⟨Nat.floor_mono (mul_le_mul_of_nonneg_right hlm (Nat.cast_nonneg n)), ?_⟩
    intro z hz hz₀ hzm
    exact Finset.mem_singleton.mpr (hn.2 z hz (lt_of_le_of_lt (Nat.zero_le _) hz₀)
      (hzm.trans (Nat.floor_mono (mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg n))))))
  simpa only [Finset.card_singleton, Nat.cast_one, one_mul] using h

/-- The donor span pays for the entire generator gap, even when its step exceeds one. -/
theorem final_packing_span (D : UpperPackingDonor U S P a s)
    (hP : StandingProfile U S P a) {β B : ℝ} (ha : 0 ≤ a) (haβ : a ≤ β) (hβB : β ≤ B)
    (hp : B - a ≤ P (s - 3 * a))
    (hflat : P β = P B) :
    (D.step : ℝ) * P (s - 3 * a) + (B - β) ≤ D.top - a := by
  have hsite := profile_sub_le hP.toIsProfile D.least_le
  have hzero := profileZeroBelowScale U S P a hP.toIsProfile hP.scale a le_rfl
  have hb : B ≤ D.top := by linarith [D.mass]
  have hlo := donor_layer D hP ha haβ (hβB.trans (hb.trans D.top_le))
  have hhi := donor_layer D hP (ha.trans (haβ.trans hβB)) hb D.top_le
  linear_combination hlo + hhi +
    (D.step : ℝ) * hzero - (D.step : ℝ) * hflat - (D.step : ℝ) * D.mass


end Erdos361.Reciprocal
