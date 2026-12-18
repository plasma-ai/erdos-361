module

public import Erdos361.Exact.FinalLeftPhase
import Erdos361.Exact.FinalDonor14Reduction
import Erdos361.Exact.FinalDonor14Cell01
import Erdos361.Exact.FinalLeftFour1
import Erdos361.Exact.FinalLeftFour2
import Erdos361.Exact.FinalLeftFour3
import Erdos361.Exact.FinalLeftFour4
import Erdos361.Exact.FinalLeftFour5
import Erdos361.Exact.FinalLeftFour6
import Erdos361.Exact.FinalLeftFive1
import Erdos361.Exact.FinalLeftFive2
import Erdos361.Exact.FinalLeftFive3
import Erdos361.Exact.FinalLeftFive4
import Mathlib.Tactic.NormNum

/-! # Excluding the left O2 interval at the second switch -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- Neither the saturated cells nor the parameter-four boundary permits equality. -/
theorem final_left (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n) (ha₁ : 4633 / 50000 ≤ a) (ha₂ : a ≤ 2 / 21)
    (hm : P (37 / 84) = 3 / 28) : False := by
  have hs (L : ℝ) := T7.slopeUpTo_or_denseBelow hP.toIsProfile (by norm_num : (0 : ℝ) ≤ 3 / 8) L
  refine final_left_reduction hP hclass ha₁ ha₂ hm ?_ ?_ ?_
  · intro he D hd hk hp hcap hw
    refine FinalDonor14.reduction hP hclass he.ge (by rw [he]; norm_num) D hd
      (hk.imp_right fun h => ⟨h.1, h.2, he⟩) hp hcap hm.ge (fun _ => hw) ?_
    intro p w rows gates lo _
    exact o2_middle_cell_1 rows gates lo (by rw [he]; norm_num) hs
  · intro p w rows gates hi
    rcases le_or_gt a (93 / 1000) with h₁ | h₁
    · exact o2_left_four_cell_1 rows gates ha₁ h₁ hs
    rcases le_or_gt a (1867 / 20000) with h₂ | h₂
    · exact o2_left_four_cell_2 rows gates h₁.le h₂ hs
    rcases le_or_gt a (1877 / 20000) with h₃ | h₃
    · exact o2_left_four_cell_3 rows gates h₂.le h₃ hs
    rcases le_or_gt a (47 / 500) with h₄ | h₄
    · exact o2_left_four_cell_4 rows gates h₃.le h₄ hs
    rcases le_or_gt a (189 / 2000) with h₅ | h₅
    · exact o2_left_four_cell_5 rows gates h₄.le h₅ hs
    exact o2_left_four_cell_6 rows gates h₅.le hi hs
  · intro p w rows gates hi
    have ht (L : ℝ) :=
      T7.slopeUpTo_or_denseBelow hP.toIsProfile (by norm_num : (0 : ℝ) ≤ 5 / 18) L
    rcases le_or_gt a (93 / 1000) with h₁ | h₁
    · exact o2_left_five_cell_1 rows gates ha₁ h₁ hs ht
    rcases le_or_gt a (187 / 2000) with h₂ | h₂
    · exact o2_left_five_cell_2 rows gates h₁.le h₂ hs ht
    rcases le_or_gt a (47 / 500) with h₃ | h₃
    · exact o2_left_five_cell_3 rows gates h₂.le h₃ hs ht
    exact o2_left_five_cell_4 rows gates h₃.le hi hs ht

end Erdos361.Reciprocal
