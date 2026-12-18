module

public import Erdos361.Certificates.Row25Upper.Checker
public import Erdos361.UpperBound.Rows.Row25.UpperRatioRows
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.Row25.HighMixedRows
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Soundness of the direct upper-ratio cells -/

@[expose] public section

open Filter

namespace Erdos361.Row25

open Shared Certificates.Row25High Certificates.Row25Upper

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

/-- The checked first-window cap follows from its chosen word. -/
theorem upper_first_le (hP : StandingProfile U S P a) (hdiv : ∀ᶠ n in U, 4620 ∣ n)
    {c : Cell} (hc : c.Contains s a) (hz₀ : (0 : ℝ) < c.zLo) (hz₁ : (0 : ℝ) < c.zHi)
    (ha : 0 < a) (hs : 4 * a ≤ s) {p : Option PureChoice} (h : firstOK c p = true) :
    windowMass P a (s - a) ≤ (firstCost c p : ℝ) := by
  cases p with
  | some p =>
      exact (by simpa [firstCost] using high_pure_row hP hdiv ha hc hz₀ hz₁ h)
  | none =>
      simp only [firstOK, Bool.and_eq_true] at h
      have hb := Cell.affine_le h.1 hc hz₀ hz₁
      have ho := Cell.affine_le h.2 hc hz₀ hz₁
      push_cast [Affine.val] at hb ho
      have hy := leastPositive_actualPeriod hP ha
      have ht : a ≤ s - a := by linarith
      have hf := upperRatio_fivefold hP hdiv hy ht ht (by linarith only [hb]) (by linarith only [ho])
      have hHi := high_scale_le hc hz₁.le
      change windowMass P a (s - a) ≤ ((c.scaleHi / 5 : ℚ) : ℝ)
      push_cast
      linarith only [hf, hHi]

/-- The checked second-window cap follows from its chosen word. -/
theorem upper_second_le (hP : StandingProfile U S P a) (hdiv : ∀ᶠ n in U, 4620 ∣ n)
    {c : Cell} (hc : c.Contains s a) (hz₀ : (0 : ℝ) < c.zLo) (hz₁ : (0 : ℝ) < c.zHi)
    (ha : 0 < a) (hs : 4 * a ≤ s) {p : Option PureChoice} (h : secondOK c p = true) :
    windowMass P a (s - 2 * a) ≤ (secondCost c p : ℝ) := by
  cases p with
  | some p =>
      exact (by simpa [secondCost] using high_pure_row hP hdiv ha hc hz₀ hz₁ h)
  | none =>
      simp only [secondOK, Bool.and_eq_true] at h
      obtain ⟨⟨hb, h₈⟩, h₉⟩ := h
      have hb' := Cell.affine_le hb hc hz₀ hz₁
      have h₈' := Cell.affine_le h₈ hc hz₀ hz₁
      have h₉' := Cell.affine_le h₉ hc hz₀ hz₁
      push_cast [Affine.val] at hb' h₈' h₉'
      have hy := leastPositive_actualPeriod hP ha
      have ht : a ≤ s - 2 * a := by linarith
      have hf := upperRatio_sevenfold hP hdiv hy ht ht (by linarith only [hb'])
        (by linarith only [h₈']) (by linarith only [h₉'])
      have hHi := high_scale_le hc hz₁.le
      change windowMass P a (s - 2 * a) ≤ ((5 * c.scaleHi / 32 : ℚ) : ℝ)
      push_cast
      linarith only [hf, hHi]

/-- Every accepted direct upper-ratio cell satisfies the Row 25 bound. -/
theorem upperRatio_direct_cell (hP : StandingProfile U S P a) (hdiv : ∀ᶠ n in U, 4620 ∣ n)
    {D : DirectCell} (hp : D.cell.Contains s a) (hcheck : D.valid = true) : P s ≤ bound s := by
  by_contra! hexcess
  let c := D.cell
  have hc : c.Contains s a := hp
  simp only [DirectCell.valid, Bool.and_eq_true, decide_eq_true_eq] at hcheck
  obtain ⟨⟨⟨⟨hG, hM⟩, hS⟩, hO⟩, hcost⟩ := hcheck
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
        have hf := high_mixed41_row hP hdiv hc ha₀ hsize' hz₀ hz₁ hs hs' (by linarith) hexcess hO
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
        have hu := upperRatio_outer_le hP hdiv hs hs' (by linarith) h4 hexcess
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
  change middleCost c D.middle + outerCost c D.short.cap D.outer + tailCost c ≤ c.goal at hcost
  have hcost' := (Rat.cast_le (K := ℝ)).mpr hcost
  push_cast at hcost'
  linarith only [hexcess, hsum', hmiddle, houter, htail, hcost', hgoal]

end Erdos361.Row25
