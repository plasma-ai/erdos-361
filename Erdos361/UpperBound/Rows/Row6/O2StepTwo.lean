module

public import Erdos361.UpperBound.Rows.Row6.O2DonorData
import Erdos361.UpperBound.Rows.Row6.O2StepTwoCertificate
import Erdos361.UpperBound.Rows.Row6.O2TripleFloor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The middle O2 step-two donor

The eighth and tenth filled blocks bracket the target. If the donor's lattice
class is zero, the ninth block is compatible and also has to lie below the
target. The four interval recipes cover both cases.
-/

@[expose] public section

open Filter

namespace Erdos361.Row6

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- The interval certificates close the remaining middle step-two donor. -/
theorem profile_le_o2_of_two_one (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n in U, 4620 ∣ n) (ha₁ : 13 / 133 ≤ a) (ha₂ : a ≤ 5 / 48)
    (D : O2Donor U S P a) (hd : D.d = 2) (hk : D.k = 1)
    (h₈ : D.toPrefixDonor.right 8 ≤ 1) (h₁₀ : 1 ≤ D.toPrefixDonor.left 10) :
    P (37 / 84) ≤ 3 / 28 := by
  refine le_of_not_gt fun hexcess => ?_
  have hfloor := o2_profile_le_donor_add_scale_of_excess hP hclass (by linarith only [ha₁])
    (by linarith only [ha₂]) hexcess
  let p := P (37 / 84 - 3 * a)
  let w := D.b - a
  have hf : 3 / 28 - a ≤ p := by dsimp [p]; linarith only [hexcess, hfloor]
  have hp : 0 < p := by linarith only [hf, ha₂]
  have rows : O2StepTwoRows P a p w := o2_step_two_rows hP hclass ha₁ D hd hk hp hexcess
  have hspan := D.span
  have hspanHi := D.span_hi
  norm_num [hd, hk] at hspan hspanHi
  have hw₁ : 2 * p ≤ w := hspan
  have hw₂ : w ≤ 4 * p := sub_le_iff_le_add.mpr hspanHi
  have hW : w ≤ 37 / 84 - 4 * a := by dsimp [w]; linarith only [D.b_le]
  have hd' : D.toPrefixDonor.d = 2 := hd
  have hk' : D.toPrefixDonor.k = 1 := hk
  norm_num [A10.PrefixDonor.right, hd', hk'] at h₈
  norm_num [A10.PrefixDonor.left, hd', hk'] at h₁₀
  change 8 * a + 6 * w + 4 * p ≤ 1 at h₈
  change 1 ≤ 10 * a + 2 * w - 4 * p at h₁₀
  by_cases hr : D.toPrefixDonor.r = 0
  · have hclass₉ : ∀ᶠ n : ℕ in U, (n : ZMod D.toPrefixDonor.d) =
        ((9 : ℕ) : ZMod D.toPrefixDonor.d) * D.toPrefixDonor.r :=
      hclass.mono fun n hn => by
        rw [hr, mul_zero]
        apply (ZMod.natCast_eq_zero_iff n D.toPrefixDonor.d).2
        rw [hd']
        exact (by norm_num : 2 ∣ 4620).trans hn
    have hno := D.toPrefixDonor.no_straddle hP (h := 9) (by rw [hk']; norm_num) hclass₉
    have hleft : D.toPrefixDonor.left 9 < 1 := by
      norm_num [A10.PrefixDonor.left, hd', hk']
      change 9 * a + 2 * w - 4 * p < 1
      linarith only [hw₂, hW, ha₂]
    have h₉ := le_of_not_gt fun h => hno ⟨hleft, h⟩
    norm_num [A10.PrefixDonor.right, hd', hk'] at h₉
    change 9 * a + 7 * w + 4 * p ≤ 1 at h₉
    exact hexcess.not_ge (step_two_cell_5 rows ha₁ ha₂ hf hw₁ hw₂ hW h₈ h₁₀ h₉)
  rcases le_or_gt a (101 / 1000) with h | h
  · exact hexcess.not_ge (step_two_cell_1 rows ha₁ h hf hw₁ hw₂ hW h₈ h₁₀)
  rcases le_or_gt a (51 / 500) with h' | h'
  · exact hexcess.not_ge (step_two_cell_2 rows h.le h' hf hw₁ hw₂ hW h₈ h₁₀)
  rcases le_or_gt a (103 / 1000) with h'' | h''
  · exact hexcess.not_ge (step_two_cell_3 rows h'.le h'' hf hw₁ hw₂ hW h₈ h₁₀)
  exact hexcess.not_ge (step_two_cell_4 rows h''.le ha₂ hf hw₁ hw₂ hW h₈ h₁₀)

end Erdos361.Row6
