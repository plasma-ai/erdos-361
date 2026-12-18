module

public import Erdos361.Exact.TwoBandTerminal
import Erdos361.Exact.TwoBandMidEight
import Erdos361.Exact.TwoBandMidJointCosts
import Erdos361.Exact.TwoBandMidJointRows
import Erdos361.Exact.TwoBandSmallJoint
import Erdos361.Exact.TwoBandSmallSparse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The joint cover at 83/280 -/

@[expose] public section

namespace Erdos361.Reciprocal

open Row20 Row20.Joint

/-- Every joint cell testing the left endpoint or the larger
anchor gives strictly less mass than the plateau. -/
theorem two_band_mid_joint {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (D : TwoBandTerminal U S P a (83 / 280))
    (hp : WindowPairCapUpTo P a (921 / 3080))
    (hl : 27 / 1000 < a) (hu : a ≤ 1223 / 29260) : False := by
  have ha : 0 < a := by linarith
  have hm : 3 / 56 ≤ P (921 / 3080) := D.hm.ge.trans
    (Shared.profile_monotone D.hP.toIsProfile (by norm_num))
  obtain ⟨c, hc, hsl, hsr, hal, har⟩ := rectangle_cover (s := 83 / 280)
    le_rfl (by norm_num [right]) hl.le hu
  have hcutoff : c.cutoff (83 / 280) ≤ ((sampling c).val : ℝ) := by
    rw [cast_sampling]
    cases h : c.fixed <;> simp [Cell.cutoff, h, hsr, anchor]
  have hbottom : c.cutoff (83 / 280) - (c.bins : ℝ) * a ≤ a := by
    have hsample := hcutoff.trans (sampled_le_bins (List.all_eq_true.mp cells_ok c hc))
    have hscale := mul_le_mul_of_nonneg_left hal (Nat.cast_nonneg (α := ℝ) (c.bins + 1))
    push_cast at hsample hscale
    linarith only [hsample, hscale]
  have hrows := two_band_mid_joint_rows D ha hp (two_band_small_joint D (by linarith) hu)
    (two_band_small_sparse D ha hu) (fun _ ht hb => ordinary420_pureEight D.hP D.hS hl.le hu hm ht hb)
    hc hsl hsr hal har
  have hpos := Cell.position_mem hal har
  have hmass := two_band_mid_joint_cost c hc hsl hsr hpos.1 hpos.2
    (m := fun i => windowMass P a (c.cutoff (83 / 280) - (i : ℝ) * a))
    (fun _ => sub_nonneg.mpr (Shared.profile_monotone D.hP.toIsProfile (sub_le_self _ D.ha)))
    hrows
  rw [← windowTelescoping D.hP _ c.bins hbottom] at hmass
  cases h : c.fixed
  · simp [Cell.cutoff, h, D.hm] at hmass
  · exact hm.not_gt (by simpa [Cell.cutoff, h, anchor] using hmass)

end Erdos361.Reciprocal
