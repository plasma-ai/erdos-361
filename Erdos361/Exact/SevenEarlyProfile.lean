module

public import Erdos361.Exact.SevenProfile
import Erdos361.Exact.SevenEarlyData
import Erdos361.Exact.SevenEarlyRanks
import Erdos361.Exact.SevenEarlyReduction
import Erdos361.UpperBound.Rows.Row16.Main
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Scaled
import Mathlib.Tactic.Linarith

/-! # Stability on the order-seven ramp below eight twenty-sevenths -/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

/-- Missing a positive proportion of the multiples of seven would
force a saturated quotient, whose ranks give a strict upper bound. -/
theorem seven_early_profile (hl : 31 / 120 < s) (hu : s < 8 / 27)
    (hP : StandingProfile U S P a) (ha : 0 ≤ a)
    (hx : ∀ᶠ n in U, 0 < leastPositive (S n)) (hd : ∀ᶠ n in U, 60 ∣ n)
    (hm : (2 * s - 1 / 6) / 7 ≤ P s) :
    P s ≤ (2 * s - 1 / 6) / 7 ∧
      ∃ μ lam : ZMod 7 → ℝ, LabelProfile U S s 7 μ lam ∧ μ 0 = s := by
  have has : a ≤ s := by
    by_contra! h
    linarith [Shared.profileZeroBelowScale U S P a hP.toIsProfile hP.scale s h.le]
  have hbound := (Row16.scaled_all hl.le (by linarith)).profile_le hP (hd.and hx) ha has
  refine ⟨hbound, ?_⟩
  by_contra h
  have D : SevenEarlyData U S P a s := by
    refine ⟨hP, hx, hd, hl, hu, ha, le_antisymm hbound hm, ?_⟩
    intro μ lam hL
    have hzero := labelMass_le_width (by decide : 0 < 7) hP (by linarith) hL 0
    exact lt_of_le_of_ne (hzero.trans (max_le (by linarith) (by linarith)))
      (fun heq => h ⟨μ, lam, hL, heq⟩)
  obtain ⟨ha', hs, e, b, A, B, he, H⟩ := seven_early_reduction D
  exact seven_early_ranks D H he ha' rfl hs

/-- Transfer the profile classification to a finite hole budget. -/
theorem seven_early_stability {M : ℕ → ℕ} (hl : 31 / 120 < s) (hu : s < 8 / 27)
    (hlim : Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 s)) :
    ∀ᶠ n in atTop, 60 ∣ n → ¬ 7 ∣ n → ∀ A ⊆ Finset.Icc 1 (M n), Avoids A n →
      M n / 7 + ((M n + n) / 7 - n / 6) ≤ A.card →
      1000000 * ((multiplesInInterval (M n) 7 \ A).card + 100) ≤ n := by
  apply seven_stability_of_profile (by linarith) (by linarith) hlim
  intro U S P a
  exact seven_early_profile hl hu

end Erdos361.Reciprocal
