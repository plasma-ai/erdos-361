module

public import Erdos361.UpperBound.Rows.Row25.HighMixedRows
import Erdos361.UpperBound.General.Windows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The scales just below the High range

The four-plus-one mixed row and the pure rows at slots one and two also
work slightly below `a = s/4`. A fourth window appears there. Its host
width is at most `s - 4a`, which the two exact cell comparisons absorb.
-/

@[expose] public section

open Filter

namespace Erdos361.Row25

open Shared Certificates.Row25High

private def upperLeftCell : Cell := ⟨41 / 180, 833 / 3600, 497 / 2000, 1 / 4, 4, .empty⟩

private def upperRightCell : Cell := ⟨833 / 3600, 47 / 200, 497 / 2000, 1 / 4, 4, .empty⟩

private theorem upperShoulder_cell {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {s a : ℝ} (hP : StandingProfile U S P a) (hdiv : ∀ᶠ n in U, 4620 ∣ n)
    (hs : 41 / 180 ≤ s) (hs' : s ≤ 47 / 200) (ha : 497 / 2000 * s ≤ a)
    (ha' : a ≤ s / 4) (hexcess : bound s < P s) {c : Cell}
    (hc : c.Contains s a) (hsize : c.size = 4) (hz₀ : (0 : ℝ) < c.zLo) (hz₁ : (0 : ℝ) < c.zHi)
    {δ₁ δ₂ B₁ B₂ M W : ℚ} (hp₁ : pureOK c 1 6 δ₁ B₁ = true)
    (hp₂ : pureOK c 2 9 δ₂ B₂ = true) (hmixed : mixed41OK c 2 1 M = true)
    (hwidth : c.affineOK ⟨1, -4, -W⟩ = true) (hcost : M / 4 + B₁ + 3 * B₂ / 4 + W ≤ c.goal) :
    P s ≤ bound s := by
  have ha₀ : 0 < a := by linarith
  have ha₁ : 1 / 40 ≤ a := by linarith
  have hsa : (c.size : ℝ) * a ≤ s := by rw [hsize]; push_cast; linarith
  have hm₁ := high_pure_row hP hdiv ha₀ hc hz₀ hz₁ hp₁
  have hm₂ := high_pure_row hP hdiv ha₀ hc hz₀ hz₁ hp₂
  have hw := high_mixed41_row hP hdiv hc ha₀ hsa hz₀ hz₁ hs hs' ha₁ hexcess hmixed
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
  have hcostR := Rat.cast_le (K := ℝ).mpr hcost
  have hgoal : (c.goal : ℝ) ≤ bound s := by
    unfold Cell.goal bound
    push_cast
    linarith only [hc.1]
  push_cast at hm₁ hm₂ hw hcostR
  rw [one_mul] at hm₁
  linarith only [hsum', hm₁, hm₂, hw, hsite, hcostR, hgoal]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- The upper part of the four-window ratio range closes by the High
word caps and an added site-width row for the last window. -/
theorem scaled_upperShoulder {s : ℝ} (hs : 41 / 180 ≤ s) (hs' : s ≤ 47 / 200) :
    ScaledPrefixBound 4620 s (bound s) (497 / 2000 * s) (s / 4) := by
  apply scaledPrefixBound_of_profiles
  intro U S P a hP hd _ ha ha' hexcess
  have hdiv : ∀ᶠ n in U, 4620 ∣ n := hd.mono fun _ h => h.1
  have haHi : a ≤ 1 / 10 := by linarith
  rcases le_total s (833 / 3600) with hcut | hcut
  · have hc : upperLeftCell.Contains s a := by
      simpa [Cell.Contains, upperLeftCell, div_eq_mul_inv] using
        (show 41 / 180 ≤ s ∧ s ≤ 833 / 3600 ∧ 497 / 2000 * s ≤ a ∧
          a ≤ (1 / 4) * s ∧ a ≤ 1 / 10 from ⟨hs, hcut, ha, by linarith, haHi⟩)
    exact hexcess.not_ge (upperShoulder_cell hP hdiv hs hs' ha ha' hexcess hc rfl
      (by norm_num [upperLeftCell]) (by norm_num [upperLeftCell])
      (δ₁ := 0) (δ₂ := 0) (B₁ := 4031 / 388800) (B₂ := 833 / 115200)
      (M := 55811 / 921600) (W := 833 / 600000)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  · have hc : upperRightCell.Contains s a := by
      simpa [Cell.Contains, upperRightCell, div_eq_mul_inv] using
        (show 833 / 3600 ≤ s ∧ s ≤ 47 / 200 ∧ 497 / 2000 * s ≤ a ∧
          a ≤ (1 / 4) * s ∧ a ≤ 1 / 10 from ⟨hcut, hs', ha, by linarith, haHi⟩)
    exact hexcess.not_ge (upperShoulder_cell hP hdiv hs hs' ha ha' hexcess hc rfl
      (by norm_num [upperRightCell]) (by norm_num [upperRightCell])
      (δ₁ := 487 / 2400000) (δ₂ := 2179 / 3600000) (B₁ := 349831 / 32400000) (B₂ := 57233 / 7200000)
      (M := 3149 / 51200) (W := 141 / 100000)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

/-- Combine the remaining lower part of the ratio band with the checked upper part. -/
theorem scaled_upperRatio_of_remainder {s : ℝ} (hs : 41 / 180 ≤ s) (hs' : s ≤ 47 / 200)
    (hrem : ScaledPrefixBound 4620 s (bound s) (1593 / 8000 * s) (497 / 2000 * s)) :
    ScaledPrefixBound 4620 s (bound s) (1593 / 8000 * s) (s / 4) := by
  apply ScaledPrefixBound.of_cover
  intro a hlo hhi
  rcases le_total a (497 / 2000 * s) with h | h
  · exact ⟨_, _, hlo, h, hrem⟩
  · exact ⟨_, _, h, hhi, scaled_upperShoulder hs hs'⟩

end Erdos361.Row25
