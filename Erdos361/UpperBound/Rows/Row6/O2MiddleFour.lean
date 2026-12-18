module

public import Erdos361.UpperBound.Rows.Row6.O2DonorData
import Erdos361.UpperBound.Rows.Row6.O2MiddleCertificates.Cell01
import Erdos361.UpperBound.Rows.Row6.O2MiddleCertificates.Cell02
import Erdos361.UpperBound.Rows.Row6.O2MiddleCertificates.Cell03
import Erdos361.UpperBound.Rows.Row6.O2MiddleCertificates.Cell04
import Erdos361.UpperBound.Rows.Row6.O2MiddleCertificates.Cell05
import Erdos361.UpperBound.Rows.Row6.O2MiddleCertificates.Cell06
import Erdos361.UpperBound.Rows.Row6.O2MiddleCertificates.Cell07
import Erdos361.UpperBound.Rows.Row6.O2TripleFloor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The lower middle parameter-four donor at threshold eight -/

@[expose] public section

open Filter

namespace Erdos361.Row6

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- The X22 cells cover the lower middle parameter-four range. -/
theorem profile_le_o2_middle_four (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n in U, 4620 ∣ n) (hlo : 2 / 21 ≤ a) (hhi : a ≤ 8 / 81)
    (D : O2Donor U S P a) (hd : D.d = 1) (hk : D.k = 4)
    (h₈ : D.toPrefixDonor.right 8 ≤ 1) (h₉ : 1 ≤ D.toPrefixDonor.left 9)
    (hKR : P (37 / 84) ≤ 37 / 168 - 13 * a / 12 - (D.b - a) / 6 +
      max 0 (3 * (37 / 84) - 3 * a - (D.b - a) - 1) / 6) : P (37 / 84) ≤ 3 / 28 := by
  refine le_of_not_gt fun hexcess => ?_
  let p := P (37 / 84 - 3 * a)
  let w := D.b - a
  have hfloor := o2_profile_le_donor_add_scale_of_excess hP hclass hlo (by linarith only [hhi]) hexcess
  have hp : 3 / 28 - a ≤ p := by dsimp [p]; linarith only [hfloor, hexcess]
  have hspanLo := D.span
  have hspanHi := D.span_hi
  norm_num [hd, hk] at hspanLo hspanHi
  have hd' : D.toPrefixDonor.d = 1 := hd
  have hk' : D.toPrefixDonor.k = 4 := hk
  norm_num [A10.PrefixDonor.right, hd', hk'] at h₈
  norm_num [A10.PrefixDonor.left, hd', hk'] at h₉
  have htrim : 3 * (37 / 84) - 3 * a - (D.b - a) - 1 ≤ 0 := by
    change 4 * p ≤ w at hspanLo
    change 3 * (37 / 84) - 3 * a - w - 1 ≤ 0
    linarith only [hspanLo, hp, hhi]
  rw [max_eq_left htrim] at hKR
  have gates : O2MiddleGates a p w := by
    refine ⟨hp, hspanLo, ?_, ?_, h₈, h₉, ?_⟩
    · change D.b - a ≤ 5 * P (37 / 84 - 3 * a)
      linarith only [hspanHi]
    · change D.b - a ≤ 37 / 84 - 4 * a
      linarith only [D.b_le]
    · change D.b - a ≤ 19 / 28 - 13 * a / 2
      linarith only [hKR, hexcess]
  have rows : O2MiddleRows P a p w :=
    o2_middle_rows hP hclass hlo (by linarith only [hhi]) D hd hk hexcess
  have hsplit (L : ℝ) := T7.slopeUpTo_or_denseBelow hP.toIsProfile (by norm_num : (0 : ℝ) ≤ 3 / 8) L
  rcases le_or_gt a (12 / 125) with h₁ | h₁
  · exact hexcess.not_ge (o2_middle_cell_1 rows gates hlo h₁ hsplit)
  rcases le_or_gt a (193 / 2000) with h₂ | h₂
  · exact hexcess.not_ge (o2_middle_cell_2 rows gates h₁.le h₂ hsplit)
  rcases le_or_gt a (97 / 1000) with h₃ | h₃
  · exact hexcess.not_ge (o2_middle_cell_3 rows gates h₂.le h₃ hsplit)
  rcases le_or_gt a (391 / 4000) with h₄ | h₄
  · exact hexcess.not_ge (o2_middle_cell_4 rows gates h₃.le h₄ hsplit)
  rcases le_or_gt a (49 / 500) with h₅ | h₅
  · exact hexcess.not_ge (o2_middle_cell_5 rows gates h₄.le h₅ hsplit)
  rcases le_or_gt a (393 / 4000) with h₆ | h₆
  · exact hexcess.not_ge (o2_middle_cell_6 rows gates h₅.le h₆ hsplit)
  exact hexcess.not_ge (o2_middle_cell_7 rows gates h₆.le hhi hsplit)

end Erdos361.Row6
