module

public import Erdos361.Exact.FourthProfileLiteral
public import Erdos361.Exact.FourthProfileZeroConductorSmall
import Erdos361.UpperBound.Rows.Row19.Strips
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Reduction of the five composite conductor cases to order nine -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

theorem fourth_profile_zero_conductor_composite {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U S P a)
    (hdiv : ∀ᶠ n : ℕ in U, 60060 ∣ n) (hm : P (7 / 30) = 1 / 30)
    {e : ℕ} {c : ℚ} (hc : Certificates.SmallScale.conductor e = some c)
    (ht : LabelTail U S e 0 (c : ℝ)) (he : e = 16 ∨ e = 18 ∨ e = 24 ∨ e = 25 ∨ e = 27) :
    (∀ᶠ n in U, ¬ 9 ∣ n) ∧ ∃ μ lam : ZMod 9 → ℝ, LabelProfile U S (7 / 30) 9 μ lam ∧
      μ 0 = 7 / 30 ∧ ∃ r : ZMod 9, IsUnit r ∧ (∀ᶠ n : ℕ in U, (n : ZMod 9) = 6 * r) ∧
        μ r = 7 / 30 - 1 / 6 ∧ lam r = 1 / 6 := by
  have he' : e ∈ Row25.literalOrders := by
    rcases he with rfl | rfl | rfl | rfl | rfl <;> decide
  have hceil : (c : ℝ) = Anchors.literalCeiling e := by
    rcases he with rfl | rfl | rfl | rfl | rfl
    all_goals
      first
        | rw [show c = 7 / 30 from Option.some.inj hc.symm]
        | rw [show c = 1 / 8 from Option.some.inj hc.symm]
      norm_num [Anchors.literalCeiling, Certificates.LiteralConductor.literalCeilingQ]
  rw [hceil] at ht
  have ha : 0 ≤ a := ge_of_tendsto' hP.scale fun _ => by positivity
  have hd := hdiv.mono fun _ h => (by decide : 420 ∣ 60060).trans h
  have h9 := (fourth_literal_equality hP hd ha he' ht hm.ge).2
  exact fourth_profile_zero_conductor_small hP hdiv hm (e := 9) (c := 7 / 25)
    rfl (Row19.labelTail_mono h9 (by norm_num)) (Or.inr rfl)

end Erdos361.Reciprocal
