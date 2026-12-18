module

public import Erdos361.UpperBound.Rows.Row6.O2LeftPhase
import Erdos361.UpperBound.Rows.Row6.O2LeftFiveCertificates.Cell01
import Erdos361.UpperBound.Rows.Row6.O2LeftFiveCertificates.Cell02
import Erdos361.UpperBound.Rows.Row6.O2LeftFiveCertificates.Cell03
import Erdos361.UpperBound.Rows.Row6.O2LeftFiveCertificates.Cell04
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The saturated parameter-five donor on the left O2 band -/

@[expose] public section

open Filter

namespace Erdos361.Row6

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- The four saturated cells cover parameter five to its upper purity threshold. -/
theorem profile_le_o2_left_five (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n in U, 4620 ∣ n) (hlo : 4633 / 50000 ≤ a) (D : O2Donor U S P a)
    (hd : D.d = 1) (hk : D.k = 5) (hS : O2LeftSaturated D)
    (hMass : (37 / 84 - 4 * a) / 8 ≤ P (37 / 84 - 3 * a))
    (hHinge : 1 + 4 * a - 3 * (37 / 84) < D.b - a)
    (hKR : D.b - a ≤ 19 / 28 - 13 * a / 2) (h₁₀ : 1 ≤ D.toPrefixDonor.left 10) :
    P (37 / 84) ≤ 3 / 28 := by
  refine le_of_not_gt fun hexcess => ?_
  let p := P (37 / 84 - 3 * a)
  let w := D.b - a
  have hhi := hS.scale_five hk
  have hp : 0 < p := by dsimp [p]; linarith only [hMass, hhi]
  have hblock : 1 ≤ D.toPrefixDonor.left (2 * D.k) := by simpa [hk] using h₁₀
  have gates : O2LeftGates 5 a p w := by
    simpa only [hk, Nat.cast_ofNat] using o2_left_gates D hd hS hexcess hMass hHinge hKR hblock
  have rows : O2LeftRows P a p w := o2_left_rows hP hclass hlo D hd hp
    (by linarith only [gates.spanLo, hp]) hS hexcess
  have hsplit (L : ℝ) := T7.slopeUpTo_or_denseBelow hP.toIsProfile (by norm_num : (0 : ℝ) ≤ 3 / 8) L
  have hsplit4 (L : ℝ) := T7.slopeUpTo_or_denseBelow hP.toIsProfile (by norm_num : (0 : ℝ) ≤ 5 / 18) L
  rcases le_or_gt a (93 / 1000) with h₁ | h₁
  · exact hexcess.not_ge (o2_left_five_cell_1 rows gates hlo h₁ hsplit hsplit4)
  rcases le_or_gt a (187 / 2000) with h₂ | h₂
  · exact hexcess.not_ge (o2_left_five_cell_2 rows gates h₁.le h₂ hsplit hsplit4)
  rcases le_or_gt a (47 / 500) with h₃ | h₃
  · exact hexcess.not_ge (o2_left_five_cell_3 rows gates h₂.le h₃ hsplit hsplit4)
  exact hexcess.not_ge (o2_left_five_cell_4 rows gates h₃.le hhi.le hsplit hsplit4)

end Erdos361.Row6
