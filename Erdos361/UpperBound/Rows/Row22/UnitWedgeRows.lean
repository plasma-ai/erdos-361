module

public import Erdos361.UpperBound.Rows.Row22.Assembly
public import Erdos361.UpperBound.General.TypedRows
public import Erdos361.UpperBound.Shared.Triples
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Profile inequalities for the final unit donor wedge -/

@[expose] public section

open Filter

namespace Erdos361.Row22

open Shared

/-- The part of a window within the plotted bins is bounded by the whole window. -/
theorem wedge_clip_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    (hP : IsProfile U S P) {b t u Y : ℝ} (hbot : u - Y ≤ b) (htop : t ≤ u) :
    P t - P b ≤ windowMass P Y u := by
  exact sub_le_sub (profile_monotone hP htop) (profile_monotone hP hbot)

/-- Moving a lower bin by a multiple of the actual period injects into its covering interval. -/
theorem wedge_translate_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    (hP : IsProfile U S P) {y : ℕ → ℕ} {a : ℝ} (hy : IsActualPeriod U S y a)
    (m : ℕ) {bot top b t : ℝ} (hbot : 0 ≤ bot) (hbt : bot ≤ top)
    (hL : b ≤ bot + m * a) (hR : top + m * a ≤ t) : P top - P bot ≤ P t - P b := by
  have h := growthLimit hP hy (h := 1) le_rfl m hbot hbt
  simp only [Nat.cast_one, one_mul] at h
  exact h.trans (sub_le_sub (profile_monotone hP hR) (profile_monotone hP hL))

/-- The repeated-slot triple with its chosen width term. -/
theorem wedge_repeated_le {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a Y u v W : ℝ} {y : ℕ → ℕ} {j : ℕ}
    (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n) (hy : IsActualPeriod U S y Y)
    (hj : j = 1 ∨ j = 2) (hu : a ≤ u) (hu₁ : u ≤ 1) (hv : 0 ≤ v)
    (hbud : (j : ℝ) * u + (3 - (j : ℝ)) * v ≤ 1 + Y)
    (hbud₂ : j = 2 → 2 * v ≤ 1 + Y) (hW : min Y (u - a) = W) :
    (j : ℝ) * windowMass P Y u + (3 - (j : ℝ)) * windowMass P Y v ≤
      Y + max 0 (((1 - 2 * (j : ℝ)) * Y + (j : ℝ) * W +
        (j : ℝ) * (u - (1 - (j : ℝ) * u - (3 - (j : ℝ)) * v + 2 * Y))) / ((j : ℝ) + 1)) / 8 := by
  have hbud' : j * u + (3 - j) * v ≤ 1 + Y := by
    rcases hj with rfl | rfl <;> norm_num at hbud ⊢ <;> linarith only [hbud]
  have h := repeatedSlotTriple U S P a y Y u v j hP h420 hy hj hu hu₁ hv hbud' hbud₂
  rw [hW] at h
  rcases hj with rfl | rfl <;> norm_num at h ⊢ <;> linarith only [h]

end Erdos361.Row22
