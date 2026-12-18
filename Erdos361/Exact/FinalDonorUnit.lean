module

public import Erdos361.Exact.FinalDonorUnit1
public import Erdos361.Exact.FinalDonorUnit3
public import Erdos361.Exact.FinalDonorUnit5
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The first order-nine band from the unit donor -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Row6 Shared

variable {P : ℝ → ℝ} {a p w : ℝ}

/-- The parameter-one certificate on the full range left by the block constraints. -/
theorem final_unit_certificate (rows : O2UnitRows P a p w) (ha : a ≤ 16 / 147)
    (hp : 0 ≤ p) (hf : 3 / 28 - a ≤ p) (hw₁ : p ≤ w) (hw₂ : w ≤ 2 * p)
    (hW : w ≤ 37 / 84 - 4 * a) (h₉ : 9 * a + 7 * w + 2 * p ≤ 1)
    (h₁₀ : 1 ≤ 10 * a + 2 * w - 2 * p) :
    3 / 28 ≤ P (37 / 84) → a = 1 / 10 ∧ p = 1 / 90 ∧ w = p := by
  have hlo : 197 / 2000 ≤ a := by linarith only [hf, h₉, h₁₀]
  rcases le_or_gt a (199 / 2000) with h | hlo
  · exact final_unit_cell_1 rows hlo h hp hf hw₁ hw₂ hW h₉ h₁₀
  rcases le_or_gt a (1 / 10) with h | hlo
  · exact final_unit_cell_2 rows hlo.le h hp hf hw₁ hw₂ hW h₉ h₁₀
  rcases le_or_gt a (201 / 2000) with h | hlo
  · exact final_unit_cell_3 rows hlo h hp hf hw₁ hw₂ hW h₉ h₁₀
  rcases le_or_gt a (51 / 500) with h | hlo
  · exact final_unit_cell_4 rows hlo.le h hp hf hw₁ hw₂ hW h₉ h₁₀
  rcases le_or_gt a (13 / 125) with h | hlo
  · exact final_unit_cell_5 rows hlo.le h hp hf hw₁ hw₂ hW h₉ h₁₀
  rcases le_or_gt a (53 / 500) with h | hlo
  · exact final_unit_cell_6 rows hlo.le h hp hf hw₁ hw₂ hW h₉ h₁₀
  exact final_unit_cell_7 rows hlo.le ha hp hf hw₁ hw₂ hW h₉ h₁₀

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}

/-- Equality for a unit donor fills the first order-nine band. -/
theorem final_donor_unit (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n) (ha₁ : 4633 / 50000 ≤ a) (ha₂ : a ≤ 16 / 147)
    (D : O2Donor U S P a) (hd : D.d = 1) (hk : D.k = 1)
    (hp : 0 < P (37 / 84 - 3 * a)) (hm : 3 / 28 ≤ P (37 / 84)) :
    a = 1 / 10 ∧ P (1 / 9) - P (1 / 10) = 1 / 90 := by
  let p := P (37 / 84 - 3 * a)
  let w := D.b - a
  have h420 := hclass.mono fun n hn => (by norm_num : 420 ∣ 4620).trans hn
  have rows : O2UnitRows P a p w := o2_unit_rows hP h420 (by linarith) D hd hk hp
  have hp₀ : 0 ≤ p := hp.le
  have hW : w ≤ 37 / 84 - 4 * a := by dsimp [w]; linarith [D.b_le]
  have hspan₁ := D.span
  have hspan₂ := D.span_hi
  rw [hd, hk] at hspan₁ hspan₂
  norm_num at hspan₁ hspan₂
  change p ≤ w at hspan₁
  replace hspan₂ : w ≤ 2 * p := (sub_le_iff_le_add).mpr hspan₂
  have htriple := rows.three (37 / 84) (37 / 84 - a) (37 / 84 - 2 * a)
    (by linarith) (by linarith) (by linarith) (by linarith)
  have hs : windowMass P a (37 / 84) + windowMass P a (37 / 84 - a) +
      windowMass P a (37 / 84 - 2 * a) = P (37 / 84) - p := by
    simp only [windowMass, p, show (37 / 84 : ℝ) - a - a = 37 / 84 - 2 * a by ring,
      show (37 / 84 : ℝ) - 2 * a - a = 37 / 84 - 3 * a by ring]
    ring
  have hf : 3 / 28 - a ≤ p := by linarith
  have hd' : D.toPrefixDonor.d = 1 := hd
  have hk' : D.toPrefixDonor.k = 1 := hk
  have hno {h : ℕ} (hh : 2 ≤ h) :=
    D.toPrefixDonor.no_straddle_of_dvd hP (h := h)
      (by simpa only [hk', mul_one] using hh)
      (by rw [hd']; exact one_dvd _)
      (Filter.Eventually.of_forall fun n => by rw [hd']; exact one_dvd n)
  have hleft : D.toPrefixDonor.left 9 < 1 := by
    norm_num [A10.PrefixDonor.left, hd', hk']
    change 9 * a + 2 * w - 2 * p < 1
    linarith
  have hright : 1 < D.toPrefixDonor.right 10 := by
    norm_num [A10.PrefixDonor.right, hd', hk']
    change 1 < 10 * a + 8 * w + 2 * p
    linarith
  have h₉block := le_of_not_gt fun h => hno (h := 9) (by norm_num) ⟨hleft, h⟩
  have h₁₀block := le_of_not_gt fun h => hno (h := 10) (by norm_num) ⟨h, hright⟩
  norm_num [A10.PrefixDonor.left, A10.PrefixDonor.right, hd', hk'] at h₉block h₁₀block
  change 9 * a + 7 * w + 2 * p ≤ 1 at h₉block
  change 1 ≤ 10 * a + 2 * w - 2 * p at h₁₀block
  obtain ⟨ha, hp', hw⟩ :=
    final_unit_certificate rows ha₂ hp₀ hf hspan₁ hspan₂ hW h₉block h₁₀block hm
  have hb : D.b = 1 / 9 := by dsimp [w] at hw; linarith
  have hz := profileZeroBelowScale U S P a hP.toIsProfile hP.scale a le_rfl
  have hmass : P D.b = p := D.mass_eq.symm
  rw [ha] at hz
  rw [hb] at hmass
  exact ⟨ha, by linarith⟩


end Erdos361.Reciprocal
