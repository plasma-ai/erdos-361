module

public import Erdos361.Exact.FourthProfileThirteenBoundedData
import Erdos361.Exact.FourthProfileThirteenHighWords
import Erdos361.Exact.FourthProfileThirteenUpperChecks
import Erdos361.UpperBound.Rows.Row25.UpperRatioDirect
import all Erdos361.UpperBound.Rows.Row25.UpperShoulder
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.Row25.HighMixedRows
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Direct window comparisons at equality on the fourth-band order-thirteen ramp -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Shared Row25 Certificates.Row25High Certificates.Row25Upper

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

/-- The alternative bound for the outer pair. In the fixed-order case the shorter
window costs its rank times its host, while the longer window uses its whole period. -/
private theorem fourth_outer_le (D : FourthThirteenData U S P a s)
    (hbound : FourthThirteenBounded D) (ha : 1 / 40 ≤ a) (hsa : 4 * a ≤ s)
    (hbudget : 5 * s - 3 * a < 1 + a)
    {l u W C : ℝ} (hl : 0 ≤ l) (hla : l ≤ a) (hau : a ≤ u) (hW : 0 < W)
    (hhost : min a (s - 4 * a) ≤ W) (hc : windowMass P a (s - 3 * a) ≤ C) :
    windowMass P a s + windowMass P a (s - 3 * a) ≤
      max (u / 4 + 3 * C / 4) (67 * u / 256 + max 0 (1 - l / (4 * W)) * C) := by
  have ha₀ : 0 < a := by linarith
  let m₀ := windowMass P a s
  let m₃ := windowMass P a (s - 3 * a)
  have hnest : s - 3 * a ≤ s := by linarith
  have hslot : a ≤ s - 3 * a := by linarith
  have hm₃ : 0 ≤ m₃ := by
    have hy := leastPositive_actualPeriod D.hP ha₀
    exact ((windowMassBounds U S P _ a D.hP.toIsProfile hy).2.2 _).1
  rcases fourth_thirteen_high_mixedWord D hbound ha₀ hslot hnest (h := 4) (k := 1) (by decide) (by decide)
    (by push_cast; linarith only [hbudget]) with hg | ⟨e, r, b, R, h₀, h₃, hfloor⟩
  · have h := hg.1
    push_cast at h
    linarith only [h, hau, hc, le_max_left (u / 4 + 3 * C / 4)
      (67 * u / 256 + max 0 (1 - l / (4 * W)) * C)]
  have he₆₄ := hfloor ha (by decide)
  have heR : (0 : ℝ) < e := Nat.cast_pos.mpr R.order_pos
  have heR₆₄ : (64 : ℝ) ≤ e := by exact_mod_cast he₆₄
  have h₀' : m₀ * e ≤ (r : ℝ) * a :=
    h₀.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (Nat.cast_nonneg r))
  have h₃' : m₃ * e ≤ (b : ℝ) * W := by
    rw [show s - 3 * a - a = s - 4 * a by ring] at h₃
    exact h₃.trans (mul_le_mul_of_nonneg_left hhost (Nat.cast_nonneg b))
  have h₃'' : (l / W * m₃) * e ≤ (b : ℝ) * a := by
    have hp := mul_le_mul_of_nonneg_left h₃' (div_nonneg hl hW.le)
    have heq : l / W * ((b : ℝ) * W) = (b : ℝ) * l := by
      rw [mul_comm (b : ℝ) W, ← mul_assoc, div_mul_cancel₀ _ hW.ne', mul_comm]
    rw [heq] at hp
    exact (by calc
      l / W * m₃ * e = l / W * (m₃ * e) := by ring
      _ ≤ (b : ℝ) * l := hp
      _ ≤ (b : ℝ) * a := mul_le_mul_of_nonneg_left hla (Nat.cast_nonneg b))
  have hrank : 4 * (r : ℝ) + b ≤ e + 3 := by exact_mod_cast R.four_plus_one
  have hscale : (e + 3 : ℝ) * a ≤ (67 / 64 : ℝ) * e * u := by
    have he' : (e : ℝ) + 3 ≤ (67 / 64 : ℝ) * e := by linarith
    exact (mul_le_mul_of_nonneg_right he' ha₀.le).trans
      (mul_le_mul_of_nonneg_left hau (by positivity))
  have hsum : 4 * m₀ + l / W * m₃ ≤ (67 / 64 : ℝ) * u := by
    apply (mul_le_mul_iff_of_pos_right heR).mp
    nlinarith only [h₀', h₃'', hscale, mul_le_mul_of_nonneg_right hrank ha₀.le]
  have hfinish : (1 - l / (4 * W)) * m₃ ≤ max 0 (1 - l / (4 * W)) * C := by
    exact (mul_le_mul_of_nonneg_right (le_max_right _ _) hm₃).trans
      (mul_le_mul_of_nonneg_left hc (le_max_left _ _))
  have heq : l / (4 * W) = l / W / 4 := by ring
  apply le_trans _ (le_max_right _ _)
  change m₀ + m₃ ≤ 67 * u / 256 + max 0 (1 - l / (4 * W)) * C
  rw [heq]
  rw [heq] at hfinish
  nlinarith only [hsum, hfinish]

/-- Every direct cell has strict total cost, including both choices
of the comparison between the first and fourth windows. -/
theorem fourth_thirteen_direct (H : FourthThirteenData U S P a s)
    (hbound : FourthThirteenBounded H) (hl : 1593 / 8000 * s ≤ a) (hu : a ≤ 367 / 1600 * s) : False := by
  have hP := H.hP
  have hdiv := H.hS.mono fun _ hn => hn.1
  obtain ⟨⟨D, hcheck⟩, hp, hcost⟩ := fourth_thirteen_direct_cost H.hl H.hr hl hu
  let c := D.cell
  have hc : c.Contains s a := hp
  simp only [DirectCell.valid, Bool.and_eq_true, decide_eq_true_eq] at hcheck
  obtain ⟨⟨⟨⟨hG, hM⟩, hS⟩, hO⟩, -⟩ := hcheck
  simp only [geometryOK, decide_eq_true_eq] at hG
  obtain ⟨hslo, -, hshi, hzlo, hzlt, hzhi, hsize⟩ := hG
  have hsloR : (41 / 180 : ℝ) ≤ c.sLo := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hslo
  have hs : 41 / 180 ≤ s := hsloR.trans hc.1
  have hs' : s ≤ 47 / 200 := hc.2.1.trans (by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hshi)
  have hs₀ : 0 < s := by linarith
  have hzl : (1593 / 8000 : ℝ) ≤ c.zLo := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hzlo
  have hzh : (c.zHi : ℝ) ≤ 1 / 4 := by
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hzhi
  have hz₀ : (0 : ℝ) < c.zLo := by linarith
  have hz₁ : (0 : ℝ) < c.zHi := hz₀.trans ((Rat.cast_lt (K := ℝ)).mpr hzlt)
  have ha : 1 / 24 ≤ a := by
    linarith only [hs, hc.2.2.1, mul_le_mul_of_nonneg_right hzl hs₀.le]
  have ha₀ : 0 < a := by linarith
  have ha' := hc.2.2.2.2
  have h4 : 4 * a ≤ s := by
    linarith only [hc.2.2.2.1, mul_le_mul_of_nonneg_right hzh hs₀.le]
  have h6 : s ≤ 6 * a := by
    linarith only [hc.2.2.1, mul_le_mul_of_nonneg_right hzl hs₀.le, hs₀.le]
  have hsize' : (c.size : ℝ) * a ≤ s := by
    rcases hsize with ⟨h, _⟩ | ⟨h, h'⟩
    · change (D.cell.size : ℝ) * a ≤ s
      rw [h]
      exact h4
    · have hz5 : (c.zHi : ℝ) ≤ 1 / 5 := by
        simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
          (Rat.cast_le (K := ℝ)).mpr h'
      change (D.cell.size : ℝ) * a ≤ s
      rw [h]
      push_cast
      linarith only [hc.2.2.2.1, mul_le_mul_of_nonneg_right hz5 hs₀.le]
  have hmiddle : windowMass P a (s - a) + windowMass P a (s - 2 * a) ≤
      (middleCost c D.middle : ℝ) := by
    cases hchoice : D.middle with
    | paired =>
      have hm := upperRatio_adjacent_le hP hdiv ha ha' h4
      have hscale := high_scale_le hc hz₁.le
      have haff := Cell.le_maxAt (f := ⟨1, -1, -(1 / 6)⟩) hc hz₀ hz₁
      push_cast [Affine.val] at haff
      rw [middleCost, Rat.cast_max]
      push_cast
      exact hm.trans (max_le_max (by linarith only [hscale]) (by linarith only [haff]))
    | separate p q =>
      simp only [hchoice, middleOK, Bool.and_eq_true] at hM
      rw [middleCost, Rat.cast_add]
      exact add_le_add (upper_first_le hP hdiv hc hz₀ hz₁ ha₀ h4 hM.1)
        (upper_second_le hP hdiv hc hz₀ hz₁ ha₀ h4 hM.2)
  have hshort : windowMass P a (s - 3 * a) ≤ (D.short.cap : ℝ) := by
    simpa using high_pure_row hP hdiv ha₀ hc hz₀ hz₁ hS
  have houter : windowMass P a s + windowMass P a (s - 3 * a) ≤
      (outerCost c D.short.cap D.outer : ℝ) := by
    cases hchoice : D.outer with
    | standard ratio cap =>
        simp only [hchoice, outerOK] at hO
        have hf := fourth_thirteen_high_mixed41_row H hbound hc ha₀ hsize' hz₀ hz₁ (by linarith) hO
        push_cast at hf
        rw [outerCost]
        push_cast
        linarith only [hf, hshort]
    | packed =>
        simp only [hchoice, outerOK, Bool.and_eq_true, decide_eq_true_eq] at hO
        obtain ⟨-, -, -, -, hb⟩ := high_pair_fits hc hz₀ hz₁ hO.1
        have hhost := high_host_le hc hz₀ hz₁ 3
        have hwidth : min a (s - 4 * a) ≤ (c.hostBound 3 : ℝ) := by
          rw [show s - 4 * a = s - (3 : ℕ) * a - a by push_cast; ring]
          exact hhost
        have hlow : (c.zLo : ℝ) * (c.sLo : ℝ) ≤ a :=
          (mul_le_mul_of_nonneg_left hc.1 hz₀.le).trans hc.2.2.1
        have hsl₀ : 0 ≤ (c.sLo : ℝ) := by linarith only [hsloR]
        have hu := fourth_outer_le H hbound (by linarith) h4
          (by push_cast at hb; linarith only [hb]) (mul_nonneg hz₀.le hsl₀) hlow
          (high_scale_le hc hz₁.le) (by simpa using (Rat.cast_lt (K := ℝ)).mpr hO.2)
          hwidth hshort
        rw [outerCost, Rat.cast_max]
        push_cast
        exact hu
  have htail : windowMass P a (s - 4 * a) ≤ (tailCost c : ℝ) := by
    have hb := Cell.le_maxAt (f := ⟨1, -5, 0⟩) hc hz₀ hz₁
    have hw : s - 5 * a ≤ (tailCost c : ℝ) := by
      push_cast [Affine.val] at hb
      change s - 5 * a ≤ (c.maxAt ⟨1, -5, 0⟩ : ℝ)
      linarith only [hb]
    by_cases h5 : s ≤ 5 * a
    · have hzero := profileZeroBelowScale U S P a hP.toIsProfile hP.scale
      have hz : P (s - 4 * a) = 0 := hzero _ (by linarith only [h5])
      have hz' : P (s - 4 * a - a) = 0 := hzero _ (by linarith only [h5, ha₀])
      rw [windowMass, hz, hz', sub_zero]
      change 0 ≤ (c.maxAt ⟨1, -5, 0⟩ : ℝ)
      simpa only [Rat.cast_zero] using
        (Rat.cast_le (K := ℝ)).mpr (c.maxAt_nonneg ⟨1, -5, 0⟩)
    · have h := high_block_le_host hP ha₀.le (show a ≤ s - 4 * a by linarith) 1
      have h' : windowMass P a (s - 4 * a) ≤ min a (s - 4 * a - a) := by simpa using h
      exact h'.trans ((min_le_right _ _).trans (by linarith only [hw]))
  have hsum := windowTelescoping hP s 5 (by norm_num; linarith only [h6])
  have hsum' : P s = windowMass P a s + windowMass P a (s - a) +
      windowMass P a (s - 2 * a) + windowMass P a (s - 3 * a) + windowMass P a (s - 4 * a) := by
    simpa [Finset.sum_range_succ, one_add_one_eq_two] using hsum
  have hgoal : (c.goal : ℝ) ≤ bound s := by
    unfold Cell.goal bound
    push_cast
    linarith only [hc.1]
  change middleCost c D.middle + outerCost c D.short.cap D.outer + tailCost c < c.goal at hcost
  have hcost' := (Rat.cast_lt (K := ℝ)).mpr hcost
  push_cast at hcost'
  linarith only [H.hm, hsum', hmiddle, houter, htail, hcost', hgoal]

private theorem fourth_shoulder_cell (D : FourthThirteenData U S P a s)
    (hbound : FourthThirteenBounded D) (ha : 497 / 2000 * s ≤ a) (ha' : a ≤ s / 4)
    {c : Cell}
    (hc : c.Contains s a) (hsize : c.size = 4) (hz₀ : (0 : ℝ) < c.zLo) (hz₁ : (0 : ℝ) < c.zHi)
    {δ₁ δ₂ B₁ B₂ M W : ℚ} (hp₁ : pureOK c 1 6 δ₁ B₁ = true)
    (hp₂ : pureOK c 2 9 δ₂ B₂ = true) (hmixed : mixed41OK c 2 1 M = true)
    (hwidth : c.affineOK ⟨1, -4, -W⟩ = true) (hcost : M / 4 + B₁ + 3 * B₂ / 4 + W < c.goal) :
    P s < bound s := by
  have hP := D.hP
  have hdiv := D.hS.mono fun _ hn => hn.1
  have hs := D.hl
  have ha₀ : 0 < a := by linarith
  have ha₁ : 1 / 40 ≤ a := by linarith
  have hsa : (c.size : ℝ) * a ≤ s := by rw [hsize]; push_cast; linarith
  have hm₁ := high_pure_row hP hdiv ha₀ hc hz₀ hz₁ hp₁
  have hm₂ := high_pure_row hP hdiv ha₀ hc hz₀ hz₁ hp₂
  have hw := fourth_thirteen_high_mixed41_row D hbound hc ha₀ hsa hz₀ hz₁ ha₁ hmixed
  have hsite : windowMass P a (s - 3 * a) ≤ (W : ℝ) := by
    have hW := Cell.affine_le hwidth hc hz₀ hz₁
    push_cast [Affine.val] at hW
    have hm : windowMass P a (s - 3 * a) ≤ min a (s - 3 * a - a) := by
      simpa using high_block_le_host hP ha₀.le (show a ≤ s - 3 * a by linarith) 1
    exact hm.trans ((min_le_right _ _).trans (by linarith))
  have hsum := windowTelescoping hP s 4 (by norm_num; linarith)
  have hsum' : P s = windowMass P a s + windowMass P a (s - a) +
      windowMass P a (s - 2 * a) + windowMass P a (s - 3 * a) := by
    simpa [Finset.sum_range_succ] using hsum
  have hcostR := Rat.cast_lt (K := ℝ).mpr hcost
  have hgoal : (c.goal : ℝ) ≤ bound s := by
    unfold Cell.goal bound
    push_cast
    linarith only [hc.1]
  push_cast at hm₁ hm₂ hw hcostR
  rw [one_mul] at hm₁
  linarith only [hsum', hm₁, hm₂, hw, hsite, hcostR, hgoal]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
/-- The upper part of the four-window ratio range closes by the High
word caps and an added site-width row for the last window. -/
theorem fourth_thirteen_shoulder (D : FourthThirteenData U S P a s)
    (hbound : FourthThirteenBounded D) (ha : 497 / 2000 * s ≤ a) (ha' : a ≤ s / 4) : False := by
  have hs := D.hl
  have hs' := D.hr
  have haHi : a ≤ 1 / 10 := by linarith
  rcases le_total s (833 / 3600) with hcut | hcut
  · have hc : upperLeftCell.Contains s a := by
      simpa [Cell.Contains, upperLeftCell, div_eq_mul_inv] using
        (show 41 / 180 ≤ s ∧ s ≤ 833 / 3600 ∧ 497 / 2000 * s ≤ a ∧
          a ≤ (1 / 4) * s ∧ a ≤ 1 / 10 from ⟨hs, hcut, ha, by linarith, haHi⟩)
    exact D.hm.not_lt (fourth_shoulder_cell D hbound ha ha' hc rfl
      (by norm_num [upperLeftCell]) (by norm_num [upperLeftCell])
      (δ₁ := 0) (δ₂ := 0) (B₁ := 4031 / 388800) (B₂ := 833 / 115200)
      (M := 55811 / 921600) (W := 833 / 600000)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  · have hc : upperRightCell.Contains s a := by
      simpa [Cell.Contains, upperRightCell, div_eq_mul_inv] using
        (show 833 / 3600 ≤ s ∧ s ≤ 47 / 200 ∧ 497 / 2000 * s ≤ a ∧
          a ≤ (1 / 4) * s ∧ a ≤ 1 / 10 from ⟨hcut, hs', ha, by linarith, haHi⟩)
    exact D.hm.not_lt (fourth_shoulder_cell D hbound ha ha' hc rfl
      (by norm_num [upperRightCell]) (by norm_num [upperRightCell])
      (δ₁ := 487 / 2400000) (δ₂ := 2179 / 3600000) (B₁ := 349831 / 32400000) (B₂ := 57233 / 7200000)
      (M := 3149 / 51200) (W := 141 / 100000)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

end Erdos361.Reciprocal
