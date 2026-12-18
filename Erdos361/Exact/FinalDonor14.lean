module

public import Erdos361.Exact.FinalDonor14Reduction
import Erdos361.Exact.FinalDonor14Cell01
import Erdos361.Exact.FinalDonor14Cell02
import Erdos361.Exact.FinalDonor14Cell03
import Erdos361.Exact.FinalDonor14Cell04
import Erdos361.Exact.FinalDonor14Cell05
import Erdos361.Exact.FinalDonor14Cell06
import Erdos361.Exact.FinalDonor14Cell07
import Mathlib.Tactic.NormNum

/-! # Strict bound for the O2 parameter-four donor -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Row6 Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

private theorem middle_four (hP : StandingProfile U S P a)
    {p w : ℝ} (rows : O2MiddleRows P a p w) (gates : O2MiddleGates a p w)
    (hlo : 2 / 21 ≤ a) (hhi : a ≤ 8 / 81) : P (37 / 84) < 3 / 28 := by
  have hsplit (L : ℝ) := T7.slopeUpTo_or_denseBelow hP.toIsProfile (by norm_num : (0 : ℝ) ≤ 3 / 8) L
  rcases le_or_gt a (12 / 125) with h₁ | h₁
  · exact o2_middle_cell_1 rows gates hlo h₁ hsplit
  rcases le_or_gt a (193 / 2000) with h₂ | h₂
  · exact o2_middle_cell_2 rows gates h₁.le h₂ hsplit
  rcases le_or_gt a (97 / 1000) with h₃ | h₃
  · exact o2_middle_cell_3 rows gates h₂.le h₃ hsplit
  rcases le_or_gt a (391 / 4000) with h₄ | h₄
  · exact o2_middle_cell_4 rows gates h₃.le h₄ hsplit
  rcases le_or_gt a (49 / 500) with h₅ | h₅
  · exact o2_middle_cell_5 rows gates h₄.le h₅ hsplit
  rcases le_or_gt a (393 / 4000) with h₆ | h₆
  · exact o2_middle_cell_6 rows gates h₅.le h₆ hsplit
  exact o2_middle_cell_7 rows gates h₆.le hhi hsplit

theorem final_donor_14 (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n) (ha₁ : 2 / 21 < a) (ha₂ : a < 5 / 48)
    (D : O2Donor U S P a) (hd : D.d = 1) (hk : D.k = 4)
    (hp : 3 / 28 - a ≤ P (37 / 84 - 3 * a)) (hcap : WindowPairCap P a)
    (hm : 3 / 28 ≤ P (37 / 84)) : False :=
  FinalDonor14.reduction hP hclass ha₁.le ha₂ D hd (.inl hk) hp hcap hm
    (fun heq => (ha₁.ne heq.symm).elim) (middle_four hP)

end Erdos361.Reciprocal
