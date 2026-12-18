module

public import Erdos361.Exact.FourthProfileThirteenLowerWord
import Erdos361.Exact.FourthProfileThirteenLowerDual
import Erdos361.UpperBound.Rows.Row25.LowerWedgeSlab0Aux
import Erdos361.UpperBound.Rows.Row25.LowerWedgeSlab1Aux
import Erdos361.UpperBound.Rows.Row25.LowerWedgeSlab2Aux
import Erdos361.UpperBound.Rows.Row25.LowerWedgeSlab3Aux
import Erdos361.UpperBound.Rows.Row25.LowerWedgeSlab4Aux
import Erdos361.UpperBound.Rows.Row25.LowerWedgeSlab5Aux
import all Erdos361.UpperBound.Rows.Row25.LowerWedgeSelected
import all Erdos361.UpperBound.Rows.Row25.LowerWedgeNonWord
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Erdos361.UpperBound.Rows.Row25.HighPureRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Strict exclusion in the lower wedge of the order-thirteen bound -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Row25 Shared Certificates.Row3Gap

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

section

open Certificates.Row25High Certificates.Row25Upper

/-- The checked coordinate row holds for the standing profile on its closed cell. -/
private theorem fourth_thirteen_nonword {L : LowerWedgeCell} {r : Certificates.Row3Gap.Row}
    {k : LowerWedgeNonWord} (hcheck : k.check L r = true)
    (hP : StandingProfile U S P a) (hdiv : ∀ᶠ n in U, 4620 ∣ n)
    (hs' : s ≤ 47 / 200) (ha : 1 / 40 ≤ a)
    (ha' : a ≤ 1593 / 8000 * s) (htop : windowMass P a s ≤ a / 4)
    (hlo : (L.slo : ℝ) ≤ s) (hhi : s ≤ (L.shi : ℝ))
    (hzlo : (L.zlo : ℝ) * s ≤ a) (hzhi : a ≤ (L.zhi : ℝ) * s)
    (hcut : L.cutoff s a ≤ s) (hslots : (L.windows : ℝ) * a ≤ L.cutoff s a) :
    ∑ j ∈ Finset.range L.windows, (Certificates.Row3Gap.coeff r j : ℝ) *
      windowMass P a (L.cutoff s a - (j : ℝ) * a) ≤ (r.cap : ℝ) := by
  simp only [LowerWedgeNonWord.check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hcheck
  obtain ⟨⟨hcoeff, hrat⟩, hk⟩ := hcheck
  let c := L.effective
  let t := L.cutoff s a
  let m (j : ℕ) := windowMass P a (t - (j : ℝ) * a)
  have ha₀ : 0 < a := by linarith
  have ha₁ : a ≤ 1 / 10 := by linarith
  have hzL : (0 : ℝ) < L.zlo := by exact_mod_cast hrat.1
  have hzR : (0 : ℝ) < L.zhi := by exact_mod_cast hrat.2
  have hc : c.Contains t a := L.contains_effective hlo hhi hzlo hzhi hzL.le hzR.le ha₁
  have hz₀ : (0 : ℝ) < c.zLo := by
    cases h : L.seam <;> simp [c, LowerWedgeCell.effective, h, hzL]
  have hz₁ : (0 : ℝ) < c.zHi := by
    cases h : L.seam <;> simp [c, LowerWedgeCell.effective, h, hzR]
  have hu := high_scale_le hc hz₁.le
  have ht : 4 * a ≤ t := by
    cases h : L.seam <;> simp [t, LowerWedgeCell.cutoff, h] <;> linarith
  have hslot (i : ℕ) (hi : i < L.windows) : a ≤ t - (i : ℝ) * a := by
    have hn : (i : ℝ) + 1 ≤ L.windows := by exact_mod_cast (show i + 1 ≤ L.windows by omega)
    nlinarith only [mul_le_mul_of_nonneg_right hn ha₀.le, hslots]
  have heq : (∑ j ∈ Finset.range L.windows, (Certificates.Row3Gap.coeff r j : ℝ) * m j) =
      ∑ j ∈ Finset.range L.windows, (k.coefficient j : ℝ) * m j := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [hcoeff j (List.mem_range.mpr (Finset.mem_range.mp hj))]
  change (∑ j ∈ Finset.range L.windows, (Certificates.Row3Gap.coeff r j : ℝ) * m j) ≤ _
  rw [heq]
  cases k with
  | width i =>
      obtain ⟨hi, hcap⟩ := of_decide_eq_true hk
      simp only [LowerWedgeNonWord.coefficient, lowerWedge_sum_slot m hi]
      have hb := high_block_le_host hP ha₀.le (hslot i hi) 1
      have hw := high_span_le hc hz₀ hz₁ i
      have hm : m i ≤ min (c.scaleHi : ℝ) (c.spanBound i : ℝ) := by
        simpa [m] using hb.trans (min_le_min (by simpa using hu) hw)
      exact hm.trans (by exact_mod_cast hcap)
  | top =>
      obtain ⟨hi, hcap⟩ := of_decide_eq_true hk
      simp only [LowerWedgeNonWord.coefficient, lowerWedge_sum_slot m hi]
      have hy := leastPositive_actualPeriod hP ha₀
      have hm := (windowMassBounds U S P _ a hP.toIsProfile hy).1 hcut
      have hc' : (c.scaleHi : ℝ) / 4 ≤ r.cap := by exact_mod_cast hcap
      simpa [m, t] using (show windowMass P a (L.cutoff s a) ≤ r.cap by linarith)
  | nesting i =>
      obtain ⟨hi, hcap⟩ := of_decide_eq_true hk
      simp only [LowerWedgeNonWord.coefficient, Int.cast_sub, sub_mul, Finset.sum_sub_distrib,
        lowerWedge_sum_slot m hi, lowerWedge_sum_slot m (show i < L.windows by omega)]
      have hy := leastPositive_actualPeriod hP ha₀
      have hm : m (i + 1) ≤ m i := by
        apply (windowMassBounds U S P _ a hP.toIsProfile hy).1
        push_cast
        linarith
      have hc' : (0 : ℝ) ≤ r.cap := by exact_mod_cast hcap
      linarith
  | five =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
      simp only [LowerWedgeNonWord.coefficient, lowerWedge_sum_slot m hk.2.1]
      have hb : m 1 ≤ (firstCost c none : ℝ) := by
        simpa [m] using upper_first_le hP hdiv hc hz₀ hz₁ ha₀ ht (p := none) hk.1
      exact hb.trans (by exact_mod_cast hk.2.2)
  | seven =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
      simp only [LowerWedgeNonWord.coefficient, lowerWedge_sum_slot m hk.2.1]
      have hb : m 2 ≤ (secondCost c none : ℝ) := by
        simpa [m] using upper_second_le hP hdiv hc hz₀ hz₁ ha₀ ht (p := none) hk.1
      exact hb.trans (by exact_mod_cast hk.2.2)
  | lev i =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
      exact (lowerWedge_suffix_le hP t hk.1).trans
        (lowerWedge_lev_row hP hdiv hc ha₀ hz₀ hz₁ (hslot i hk.1) hk.2)

/-- Every accepted tag supplies its actual profile inequality on the closed cell. -/
private theorem fourth_thirteen_selection {L : LowerWedgeCell} {r : Certificates.Row3Gap.Row}
    {k : LowerWedgeSelection} (hcheck : k.check L r = true)
    (hP : StandingProfile U S P a) (hdiv : ∀ᶠ n in U, 4620 ∣ n)
    (hs : 41 / 180 ≤ s) (hs' : s ≤ 47 / 200) (ha : 1 / 40 ≤ a)
    (ha' : a ≤ 1593 / 8000 * s) (htop : windowMass P a s ≤ a / 4)
    (hlo : (L.slo : ℝ) ≤ s) (hhi : s ≤ (L.shi : ℝ))
    (hzlo : (L.zlo : ℝ) * s ≤ a) (hzhi : a ≤ (L.zhi : ℝ) * s) :
    ∑ j ∈ Finset.range L.windows, (Certificates.Row3Gap.coeff r j : ℝ) *
      windowMass P a (L.cutoff s a - (j : ℝ) * a) ≤ (r.cap : ℝ) := by
  simp only [LowerWedgeSelection.check, Bool.and_eq_true, decide_eq_true_eq] at hcheck
  obtain ⟨⟨hpos, hshape⟩, hk⟩ := hcheck
  have hzL : (0 : ℝ) < L.zlo := by exact_mod_cast hpos.1
  have hzR : (0 : ℝ) < L.zhi := by exact_mod_cast hpos.2
  have ha₀ : 0 < a := by linarith
  have hs₀ : 0 ≤ s := by linarith
  cases k with
  | row kind =>
      apply fourth_thirteen_nonword hk hP hdiv hs' ha ha' htop hlo hhi hzlo hzhi
      · cases h : L.seam with
        | false => simp [LowerWedgeCell.cutoff, h]
        | true =>
            simp [h] at hshape
            have hb : 9 * (L.zhi : ℝ) ≤ 1 := by exact_mod_cast hshape.2
            simp [LowerWedgeCell.cutoff, h]
            nlinarith only [hzhi, mul_le_mul_of_nonneg_right hb hs₀]
      · cases h : L.seam with
        | false =>
            simp [h] at hshape
            have hb : (L.windows : ℝ) * L.zhi ≤ 1 := by exact_mod_cast hshape
            simp [LowerWedgeCell.cutoff, h]
            nlinarith only [mul_le_mul_of_nonneg_left hzhi (Nat.cast_nonneg (α := ℝ) L.windows),
              mul_le_mul_of_nonneg_right hb hs₀]
        | true =>
            simp [h] at hshape
            have hK : (L.windows : ℝ) ≤ 9 := by exact_mod_cast hshape.1
            simpa only [LowerWedgeCell.cutoff, h, ite_true] using mul_le_mul_of_nonneg_right hK ha₀.le
  | power i p h =>
      simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hk
      have hc := L.contains_effective hlo hhi hzlo hzhi hzL.le hzR.le (by linarith)
      have hz₀ : (0 : ℝ) < L.effective.zLo := by
        cases hm : L.seam <;> simp [LowerWedgeCell.effective, hm, hzL]
      have hz₁ : (0 : ℝ) < L.effective.zHi := by
        cases hm : L.seam <;> simp [LowerWedgeCell.effective, hm, hzR]
      refine le_trans (Finset.sum_le_sum fun j hj => ?_)
        ((lowerWedge_group_mass_le hP ha₀ (L.cutoff s a) L.windows i p).trans
          (lowerWedge_pure_group hP hdiv ha₀ hc hz₀ hz₁ hk.2))
      rw [hk.1 j (List.mem_range.mpr (Finset.mem_range.mp hj))]

end

/-- Apply the checked sources to the cell supplied by the ratio cover. -/
private theorem fourth_thirteen_slab (D : FourthThirteenData U S P a s)
    (ha : 1 / 40 ≤ a) (hb : a ≤ 1593 / 8000 * s) (htop : windowMass P a s ≤ a / 4)
    (htail : FourthThirteenLowerTails U S) (hbound : FourthThirteenLowerBounded U S s)
    {cells : List (LowerWedgeCell × List Row)} {lo hi : ℚ} {chains : List (ℚ × List ℕ)}
    {words : List ((ℕ × ℕ) × LowerWedgeW32Recipe)} {aux : List ((ℕ × ℕ) × LowerWedgeSelection)}
    (hcover : lowerWedgeSlabCover cells (5 / 47) (1593 / 8000) lo hi chains = true)
    (hchecked : cells.all (fun cr => lowerWedgeGeometryOK cr.1 && lowerWedgeDualOK cr.1 cr.2) = true)
    (hsource : lowerWedgeSourcesOK cells words aux = true)
    (haux : aux.all (lowerWedgeSelectionAt cells) = true)
    (hwords : words.all (lowerWedgeW32At cells) = true)
    (hstrict : cells.all fourthThirteenStrict = true)
    (hlo : (lo : ℝ) ≤ s) (hhi : s ≤ (hi : ℝ)) : False := by
  have hdiv := D.hS.mono fun _ hn => hn.1
  have hspos : 0 < s := by linarith [D.hl]
  have hratio := (lowerWedge_geometry D.hl D.hr ha hb).1
  obtain ⟨⟨L, rows⟩, hmem, hsl, hsh, hzlo, hzhi⟩ :=
    lowerWedgeSlabCover_mem (z := a / s) hcover hlo hhi
      (by norm_num; exact (le_div_iff₀ hspos).2 hratio)
      (by norm_num; exact (div_le_iff₀ hspos).2 hb)
  have hz₀ := (le_div_iff₀ hspos).1 hzlo
  have hz₁ := (div_le_iff₀ hspos).1 hzhi
  have hcheck := List.all_eq_true.mp hchecked (L, rows) hmem
  simp only [Bool.and_eq_true] at hcheck
  refine fourth_thirteen_cell D ha hcheck.1 hcheck.2
    (List.all_eq_true.mp hstrict (L, rows) hmem) hsl hsh hz₀ hz₁ ?_
  intro r hr
  obtain ⟨i, j, hcell, hrow, htag⟩ := lowerWedge_sources_of_mem hsource hmem hr
  rcases htag with ⟨W, hW⟩ | ⟨k, hk⟩
  · obtain ⟨hgeom, hcoeff, horders⟩ := lowerWedgeW32At_checked hwords hW hcell hrow
    exact fourth_thirteen_word hgeom hcoeff horders D.hP hdiv D.hr ha hb htail hbound
      hsl hsh hz₀ hz₁
  · exact fourth_thirteen_selection (lowerWedgeSelectionAt_checked haux hk hcell hrow)
      D.hP hdiv D.hl D.hr ha hb htop hsl hsh hz₀ hz₁

/-- The six closed slabs cover every minimum scale in the lower wedge. -/
theorem fourth_thirteen_lower (D : FourthThirteenData U S P a s)
    (ha : 1 / 40 ≤ a) (hb : a ≤ 1593 / 8000 * s) (htop : windowMass P a s ≤ a / 4)
    (htail : FourthThirteenLowerTails U S) (hbound : FourthThirteenLowerBounded U S s) :
    False := by
  rcases le_total s ((2473 / 10800 : ℚ) : ℝ) with h₀ | h₀
  · exact fourth_thirteen_slab D ha hb htop htail hbound
      lowerWedgeSlab0_coverOK lowerWedgeSlab0_checked
      lowerWedgeSlab0Sources_checked lowerWedgeSlab0Aux_checked lowerWedgeSlab0W32_checked
      fourth_thirteen_strict0 (by
        norm_num
        linarith only [D.hl]) h₀
  rcases le_total s ((1243 / 5400 : ℚ) : ℝ) with h₁ | h₁
  · exact fourth_thirteen_slab D ha hb htop htail hbound
      lowerWedgeSlab1_coverOK lowerWedgeSlab1_checked
      lowerWedgeSlab1Sources_checked lowerWedgeSlab1Aux_checked lowerWedgeSlab1W32_checked
      fourth_thirteen_strict1 h₀ h₁
  rcases le_total s ((833 / 3600 : ℚ) : ℝ) with h₂ | h₂
  · exact fourth_thirteen_slab D ha hb htop htail hbound
      lowerWedgeSlab2_coverOK lowerWedgeSlab2_checked
      lowerWedgeSlab2Sources_checked lowerWedgeSlab2Aux_checked lowerWedgeSlab2W32_checked
      fourth_thirteen_strict2 h₁ h₂
  rcases le_total s ((157 / 675 : ℚ) : ℝ) with h₃ | h₃
  · exact fourth_thirteen_slab D ha hb htop htail hbound
      lowerWedgeSlab3_coverOK lowerWedgeSlab3_checked
      lowerWedgeSlab3Sources_checked lowerWedgeSlab3Aux_checked lowerWedgeSlab3W32_checked
      fourth_thirteen_strict3 h₂ h₃
  rcases le_total s ((101 / 432 : ℚ) : ℝ) with h₄ | h₄
  · exact fourth_thirteen_slab D ha hb htop htail hbound
      lowerWedgeSlab4_coverOK lowerWedgeSlab4_checked
      lowerWedgeSlab4Sources_checked lowerWedgeSlab4Aux_checked lowerWedgeSlab4W32_checked
      fourth_thirteen_strict4 h₃ h₄
  · exact fourth_thirteen_slab D ha hb htop htail hbound
      lowerWedgeSlab5_coverOK lowerWedgeSlab5_checked
      lowerWedgeSlab5Sources_checked lowerWedgeSlab5Aux_checked lowerWedgeSlab5W32_checked
      fourth_thirteen_strict5 h₄ (by
        norm_num
        linarith only [D.hr])

end Erdos361.Reciprocal
