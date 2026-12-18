module

public import Erdos361.Certificates.SmallScale.Rows
public import Erdos361.UpperBound.General.Labels
import Erdos361.Exact.FourthProfileZeroConductorComposite
import Erdos361.Exact.FourthProfileZeroConductorSmall
import Erdos361.Exact.FourthProfileZeroConductorTable

/-! # Classification at the fourth join under a conductor tail -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- Every entry of the conductor table forces the same order-nine
equality profile, with a unit label starting at one sixth. -/
theorem fourth_profile_zero_conductor (hP : StandingProfile U S P a)
    (hdiv : ∀ᶠ n : ℕ in U, 60060 ∣ n) (hm : P (7 / 30) = 1 / 30)
    {e : ℕ} {c : ℚ} (hc : Certificates.SmallScale.conductor e = some c)
    (ht : LabelTail U S e 0 (c : ℝ)) :
    P (7 / 30) = 1 / 30 ∧ (∀ᶠ n in U, ¬ 9 ∣ n) ∧
      ∃ μ lam : ZMod 9 → ℝ, LabelProfile U S (7 / 30) 9 μ lam ∧ μ 0 = 7 / 30 ∧
        ∃ r : ZMod 9, IsUnit r ∧ (∀ᶠ n : ℕ in U, (n : ZMod 9) = 6 * r) ∧
          μ r = 7 / 30 - 1 / 6 ∧ lam r = 1 / 6 := by
  refine ⟨hm, ?_⟩
  rcases fourth_zero_conductor_table hc with he | he | he
  · exact fourth_profile_zero_conductor_small hP hdiv hm hc ht he
  · exact fourth_profile_zero_conductor_composite hP hdiv hm hc ht he
  · exact (fourth_profile_zero_conductor_prime hP hm he ht).elim

end Erdos361.Reciprocal
