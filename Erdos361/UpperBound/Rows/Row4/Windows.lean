module

public import Erdos361.Certificates.T7Windows.Rows
public import Erdos361.UpperBound.Shared.Statements
import Erdos361.Certificates.T7Windows.Cover
import Erdos361.UpperBound.Anchors.A2.Windows
import Erdos361.UpperBound.Rows.Row4.HalfWord
import Erdos361.UpperBound.Rows.Row4.LevPrefix
import Erdos361.UpperBound.Shared.Scaled
import Erdos361.UpperBound.General.Windows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The small-scale window cells of row 4

The physical masses satisfy the checked rows on `[1/285, 1/24]`. These comparisons use the
truncated half-period cap for the eight checked tail heights. The Lev and full-budget
half-word rows follow from the physical prefix on multiples of `4620`.
-/

@[expose] public section

open Filter

namespace Erdos361.Row4

open Certificates.T7Windows

/-- The truncated pair cap at the eight classes, including the block periods. -/
def TruncatedCap : Prop :=
  ∀ (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a : ℝ),
    StandingProfile U S P a → (∀ᶠ n in U, 4620 ∣ n) → 1 / 12 < P (23 / 60) →
    ∀ (y : ℕ → ℕ) (Y : ℝ), IsActualPeriod U S y Y → ∀ (j : ℕ) (u v : ℝ),
      0 ≤ u → 0 ≤ v → 2 * (u + v) ≤ 1 + Y → j < 8 → capScale j ≤ a →
      u + v ≤ capCeiling j + 3 * Y / 2 → windowMass P Y u + windowMass P Y v ≤ Y / 2

/-- The 93 checked window cells give the small-scale range of Row 4 from the truncated cap. -/
theorem small_of_truncatedCap (hcap : TruncatedCap) :
    ScaledPrefixBound 4620 (23 / 60) (1 / 12) (1 / 285) (1 / 24) := by
  refine Shared.scaledPrefixBound_of_profiles fun U S P a hP hc _ ha ha' hH => ?_
  have h4620 : ∀ᶠ n in U, 4620 ∣ n := hc.mono fun _ hn => hn.1
  have ha₀ : 0 < a := by linarith
  have hy := leastPositive_actualPeriod hP ha₀
  refine hH.not_ge (small_bound (by linarith) ha' fun c => ⟨A2.cellMasses P a c, ?_⟩)
  refine A2.admissible_cellMasses_of_bounds hP ha₀ (fun _ ht => levPrefix_le hP h4620 hH ht)
    ?_ (hcap U S P a hP h4620 hH) c
  intro u v hu hv hb
  have hm := halfWord_le hP h4620 hH hy (by linarith) hu hv hb
  linarith

end Erdos361.Row4
