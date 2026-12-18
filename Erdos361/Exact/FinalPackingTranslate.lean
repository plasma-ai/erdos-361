module

public import Erdos361.UpperBound.Rows.Row24.PackingPrefix
import Erdos361.UpperBound.General.TypedRows
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith

/-! # Translation at the exceptional packing equalities -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Row24 Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a t L H : ℝ}

/-- A gap one minimum above a prefix interval forces a gap below. -/
theorem final_packing_translate (hP : StandingProfile U S P a) (ha : 0 < a)
    (hL : 0 ≤ L) (hH : L ≤ H) (he : P (2 * a + L) = P (2 * a + H)) :
    P (a + L) = P (a + H) := by
  have h := growthLimit hP.toIsProfile (leastPositive_actualPeriod hP ha) (h := 1) le_rfl 1
    (show 0 ≤ a + L by linarith) (show a + L ≤ a + H by linarith)
  simp only [Nat.cast_one, one_mul] at h
  rw [show a + H + a = 2 * a + H by ring, show a + L + a = 2 * a + L by ring, he] at h
  exact le_antisymm (profile_monotone hP.toIsProfile (by linarith)) (by linarith)

/-- The unit equality would leave too few sites below the top
of the donor to account for its mass. -/
theorem final_packing_unit_growth (hP : StandingProfile U S P a) (ha : 0 < a)
    (D : PackingPrefix U S P a t) (hp : 0 < P t) (hw : P t < D.b - a) :
    P (2 * a) < P (2 * a + 2 * (D.b - a - P t)) := by
  let H := 2 * (D.b - a - P t)
  have hH : 0 < H := by dsimp [H]; linarith
  have h₀ := profileZeroBelowScale U S P a hP.toIsProfile hP.scale a le_rfl
  refine lt_of_le_of_ne (profile_monotone hP.toIsProfile (by linarith)) fun he => ?_
  have hgap := final_packing_translate hP ha le_rfl hH.le (by simpa [H] using he)
  rw [add_zero, h₀] at hgap
  rcases le_total D.b (a + H) with h | h
  · linarith [profile_monotone hP.toIsProfile h, D.mass_eq]
  · have hsub := profile_sub_le hP.toIsProfile h
    rw [← hgap, ← D.mass_eq] at hsub
    dsimp [H] at hsub
    linarith

end Erdos361.Reciprocal
