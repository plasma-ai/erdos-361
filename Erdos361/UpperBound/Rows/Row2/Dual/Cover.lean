module

public import Erdos361.Certificates.Row2Dual.Data
public import Erdos361.UpperBound.Anchors.A15.Statement
public import Erdos361.UpperBound.Rows.Row2.Dual.Donor
public import Erdos361.UpperBound.Rows.Row2.Dual.Elementary
public import Erdos361.UpperBound.Rows.Row2.Dual.Sparse
public import Erdos361.UpperBound.Rows.Row2.Reverse
public import Erdos361.UpperBound.Rows.Row2.PureEightResidual
public import Erdos361.UpperBound.Rows.Row2.PureRanks
public import Erdos361.UpperBound.Rows.Row20.Joint.PureRows

import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # The fixed dual cover for the middle scales of Row 2 -/

@[expose] public section

open Filter

namespace Erdos361.Row2.Dual

open Erdos361.Certificates Erdos361.Row20.Joint

/-- Every scale in the middle range lies in a checked fixed cell. -/
theorem scale_cover {a : ℝ} (ha₀ : dualStart ≤ a) (ha₁ : a ≤ highStart) :
    ∃ c ∈ cells, (c.aLo.val : ℝ) ≤ a ∧ a ≤ c.aHi.val := by
  have hlo : ((NQ.ofFrac 27 1000).val : ℝ) ≤ a := by
    simpa [NQ.val_ofFrac, dualStart] using ha₀
  have hhi : a ≤ ((NQ.ofFrac 1223 29260).val : ℝ) := by
    simpa [NQ.val_ofFrac, highStart] using ha₁
  have hleft : (slab.lo.val : ℝ) ≤ cutoff := by norm_num [slab, NQ.val, NQ.den, cutoff]
  have hright : cutoff ≤ (slab.hi.val : ℝ) := by norm_num [slab, NQ.val, NQ.den, cutoff]
  obtain ⟨c, hc, _, _, hal, har⟩ := scaleCover_sound hleft hright hhi (slab.select cells)
    (NQ.ofFrac 27 1000) hlo (by norm_num [NQ.val_ofFrac]) slab_ok
  exact ⟨c, Slab.mem_of_select hc, hal, har⟩

private def fixedRowOK (c : Cell) (r : Row) : Bool :=
  elementaryRowOK c r || pairRowOK 2 (NQ.ofFrac 1 2) c r ||
    pairRowOK 3 (NQ.ofFrac 359 1000) c r || sparseRowOK c r ||
    pureRowOK 12 (NQ.ofFrac 1 8) c r || pureRowOK 8 (NQ.ofFrac 1 7) c r || isDonorRow r

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem fixedRows_ok : cells.all (fun c => c.rows.all (fixedRowOK c)) = true := by
  simp only [cells, List.all_append, Bool.and_eq_true]
  repeat' apply And.intro
  all_goals decide +kernel

/-- All 183 fixed dual cells follow from the doubled and tripled comparison gates. -/
theorem scaled_dual (hdouble : A15.DoubledGate)
    (htripled : TripledWindowGate dualStart highStart (359 / 1000)) :
    ScaledPrefixBound 4620 cutoff bound dualStart highStart := by
  apply Shared.scaledPrefixBound_of_profiles
  intro U S P a hP hS ha₀ hal har hex
  obtain ⟨c, hc, hcl, hcr⟩ := scale_cover hal har
  obtain ⟨hfixed, hcheck⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp cells_ok c hc)
  have hpos := Cell.position_mem hcl hcr
  have ha : 0 < a := lt_of_lt_of_le (by norm_num [dualStart]) hal
  have hS420 : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n) :=
    hS.mono fun _ hn => ⟨(by decide : 420 ∣ 4620).trans hn.1, hn.2⟩
  have hpair₂ (t u : ℝ) (ht : 0 ≤ t) (hu : 0 ≤ u) (htc : t ≤ cutoff) (huc : u ≤ cutoff)
      (hb : (2 : ℕ) * (t + u) ≤ 1 + a) :
      windowMass P a t + windowMass P a u ≤ ((NQ.ofFrac 1 2).val : ℝ) * a := by
    have h := hdouble U S P a hP hS420 hex hal t u ht htc hu huc (by simpa using hb)
    norm_num [NQ.val_ofFrac]
    linarith
  have hpair₃ (t u : ℝ) (ht : 0 ≤ t) (hu : 0 ≤ u) (htc : t ≤ cutoff) (huc : u ≤ cutoff)
      (hb : (3 : ℕ) * (t + u) ≤ 1 + a) :
      windowMass P a t + windowMass P a u ≤ ((NQ.ofFrac 359 1000).val : ℝ) * a := by
    simpa [NQ.val_ofFrac] using
      htripled U S P a hP hS ha hal har hex t u ht hu htc huc (by simpa using hb)
  have hcut : 0 ≤ cutoff := by norm_num [cutoff]
  have hsampling : cutoff ≤ (sampling c).val := by rw [cast_sampling, hfixed]; exact le_rfl
  have hbottom : cutoff - (c.bins : ℝ) * a ≤ a := by
    have hsample := sampled_le_bins hcheck
    rw [cast_sampling] at hsample
    simp only [hfixed, ite_true] at hsample
    change cutoff ≤ _ at hsample
    have hscale := mul_le_mul_of_nonneg_left hcl (show (0 : ℝ) ≤ (c.bins + 1 : ℕ) by positivity)
    push_cast at hsample hscale
    linarith
  have hphysical : RowsHold c (c.position a) (fun i => windowMass P a (cutoff - (i : ℝ) * a)) := by
    intro r hr
    by_cases hel : elementaryRowOK c r = true
    · exact elementaryRow_sound hP ha hcl hcr hel
    · by_cases hp₂ : pairRowOK 2 (NQ.ofFrac 1 2) c r = true
      · exact pairRow_sound hP ha le_rfl hcut (by norm_num [cutoff]) (NQ.ofFrac 1 2)
          (fun t u ht htc hu huc hb => hpair₂ t u ht hu htc huc hb) hsampling hcl hcr hp₂
      · by_cases hp₃ : pairRowOK 3 (NQ.ofFrac 359 1000) c r = true
        · exact pairRow_sound hP ha (by decide) hcut (by norm_num [cutoff]) (NQ.ofFrac 359 1000)
            (fun t u ht htc hu huc hb => hpair₃ t u ht hu htc huc hb) hsampling hcl hcr hp₃
        · by_cases hsp : sparseRowOK c r = true
          · exact sparseRow_sound hP hS ha₀ (har.trans (by norm_num [highStart, cutoff])) hex hcl hcr hsp
          · by_cases hp₁₂ : pureRowOK 12 (NQ.ofFrac 1 8) c r = true
            · apply pureRow_sound hP ha₀ 12 (NQ.ofFrac 1 8) _ hsampling hcl hcr hp₁₂
              intro t ht hb
              have h := twelfth_window hP hS ha ht (by simpa using hb)
              norm_num [NQ.val_ofFrac]
              linarith only [h]
            · by_cases hp₈ : pureRowOK 8 (NQ.ofFrac 1 7) c r = true
              · apply pureRow_sound hP ha₀ 8 (NQ.ofFrac 1 7) _ hsampling hcl hcr hp₈
                intro t ht hb
                have h := eighth_window hP hS hal har hex ht (by simpa using hb)
                norm_num [NQ.val_ofFrac]
                linarith only [h]
              · have h := List.all_eq_true.mp (List.all_eq_true.mp fixedRows_ok c hc) r hr
                have hd : isDonorRow r = true := by
                  simpa only [fixedRowOK, Bool.eq_false_iff.mpr hel, Bool.eq_false_iff.mpr hp₂,
                    Bool.eq_false_iff.mpr hp₃, Bool.eq_false_iff.mpr hsp, Bool.eq_false_iff.mpr hp₁₂,
                    Bool.eq_false_iff.mpr hp₈, Bool.false_or] using h
                exact fixedDonorRow_sound hP hS hc hcl hcr hr hd
  have hmass := cell_sound hcheck hpos.1 hpos.2 (m := fun i =>
    windowMass P a (cutoff - (i : ℝ) * a))
    (fun i => sub_nonneg.mpr (Shared.profile_monotone hP.toIsProfile
      (sub_le_self (cutoff - (i : ℝ) * a) ha₀)))
    hphysical
  rw [← windowTelescoping hP cutoff c.bins hbottom, fixed_budget hfixed] at hmass
  exact hex.not_ge (by simpa only [Row20.benchmark, bound] using hmass)

end Erdos361.Row2.Dual
