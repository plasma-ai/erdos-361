module

public import Erdos361.Exact.FinalDonorReduction
import Erdos361.Exact.FinalDonorUnit
import Erdos361.Exact.FinalDonor14
import Mathlib.Tactic.Linarith

/-! # The large donor at the second switch -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Row6 Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- The unit donor is forced in the large-donor case. -/
theorem final_donor_right_large (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n) (hm : 3 / 28 ≤ P (37 / 84))
    (ha₁ : 2 / 21 < a) (ha₂ : a ≤ 16 / 147) (hcap : WindowPairCap P a)
    (hlarge : 37 / 84 - 4 * a < 8 * P (37 / 84 - 3 * a)) :
    a = 1 / 10 ∧ P (1 / 9) - P (1 / 10) = 1 / 90 := by
  have hp : 0 < P (37 / 84 - 3 * a) := by linarith
  obtain ⟨D⟩ := exists_o2Donor hP (by linarith) hp
  obtain ⟨hd, hk | ⟨ha, hk⟩⟩ := final_donor_parameters hP hclass ha₁ ha₂ D hlarge hcap hm
  · exact final_donor_unit hP hclass (by linarith) ha₂ D hd hk hp hm
  have hf := final_donor_floor hP hclass ha₁.le ha₂ hm
  exact (final_donor_14 hP hclass ha₁ ha D hd hk hf hcap hm).elim

/-- Below the upper range, the donor floor already guarantees a large donor. -/
theorem final_donor_middle (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n) (hm : 3 / 28 ≤ P (37 / 84))
    (ha₁ : 2 / 21 < a) (ha₂ : a < 5 / 48) (hcap : WindowPairCap P a) :
    a = 1 / 10 ∧ P (1 / 9) - P (1 / 10) = 1 / 90 := by
  refine final_donor_right_large hP hclass hm ha₁ (by linarith) hcap ?_
  exact lt_of_not_ge fun h => ha₂.not_ge
    (final_small_donor_scale hP hclass ha₁ (by linarith) hm h)


end Erdos361.Reciprocal
