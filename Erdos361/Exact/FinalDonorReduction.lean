module

public import Erdos361.Exact.FinalDonorTypes
import Erdos361.Exact.FinalDonor13
import Erdos361.Exact.FinalDonor21
import Erdos361.Exact.FinalDonor22
import Mathlib.Tactic.Linarith

/-! # The possible parameters in the large-donor case -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Row6 Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- A large donor has step one, and parameter four can only occur below the upper range. -/
theorem final_donor_parameters (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n) (ha₁ : 2 / 21 < a) (ha₂ : a ≤ 16 / 147)
    (D : O2Donor U S P a) (hlarge : 37 / 84 - 4 * a < 8 * P (37 / 84 - 3 * a))
    (hcap : WindowPairCap P a) (hm : 3 / 28 ≤ P (37 / 84)) :
    D.d = 1 ∧ (D.k = 1 ∨ a < 5 / 48 ∧ D.k = 4) := by
  have hp := final_donor_floor hP hclass ha₁.le ha₂ hm
  rcases final_donor_types hP hclass ha₁ ha₂ D hlarge hcap hm with
    ⟨hd, hk⟩ | ⟨ha, ⟨hd, hk⟩ | ⟨hd, hk⟩ | ⟨hd, hk⟩ | ⟨hd, hk⟩⟩
  · exact ⟨hd, Or.inl hk⟩
  · exact (final_donor_13 hP hclass ha₁ ha D hd hk hp hcap hm).elim
  · exact ⟨hd, Or.inr ⟨ha, hk⟩⟩
  · exact (final_donor_21 hP hclass ha₁ ha D hd hk hp hcap hm).elim
  · exact (final_donor_22 hP hclass ha₁ ha D hd hk hp hcap hm).elim

/-- At the switch a small donor requires the upper range. -/
theorem final_small_donor_scale (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n) (ha₁ : 2 / 21 < a) (ha₂ : a ≤ 16 / 147)
    (hm : 3 / 28 ≤ P (37 / 84)) (hs : 8 * P (37 / 84 - 3 * a) ≤ 37 / 84 - 4 * a) :
    5 / 48 ≤ a := by
  linarith [final_donor_floor hP hclass ha₁.le ha₂ hm]


end Erdos361.Reciprocal
