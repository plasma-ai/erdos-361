module

public import Erdos361.UpperBound.Shared.Scaled
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.Row6.PairCap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Row 6 at the scale `2/21`

At `a = 2/21` the overlapping-window bound with `K = 3` and `j = 2`
clips the top cutoff at `τ = 31/84 ≤ 4a`, and its bound `3a/4 + max(c - τ, s - c)` with
`c = 17/42` is exactly `3/28`. Strict excess is therefore excluded. -/

@[expose] public section

namespace Erdos361.Row6

/-- **Row 6 at `2/21`.** On multiples of `4620` with least scale `2/21`, `P(37/84) ≤ 3/28`. -/
theorem profile_le_twoTwentyFirsts {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a : ℝ} (hP : StandingProfile U S P a) (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n)
    (ha : a = 2 / 21) : P (37 / 84) ≤ 3 / 28 := by
  refine le_of_not_gt fun hexcess => ?_
  subst ha
  have hcap := leastWindowPairCap hP hclass hexcess (by norm_num)
  have hτ : min (37 / 84 : ℝ) ((1 + (2 * ((3 : ℕ) : ℝ) - 1) * (2 / 21)) / 4) = 31 / 84 := by
    rw [min_eq_right (by norm_num)]
    norm_num
  obtain ⟨-, -, hj⟩ := overlappingWindows hP (by norm_num) hcap (37 / 84) 3 (by norm_num)
    (by norm_num) (by norm_num) (by rw [hτ]; norm_num)
  have h := hj 2
  dsimp only at h
  rw [hτ] at h
  norm_num at h
  linarith

/-- **Row 6 at `2/21`** as a prefix bound on multiples of `4620`. -/
theorem range_twoTwentyFirsts :
    ScaledPrefixBound 4620 (37 / 84) (3 / 28) (2 / 21) (2 / 21) := by
  apply Shared.scaledPrefixBound_of_profiles
  intro U S P a hP hS _ ha ha' hex
  have h := profile_le_twoTwentyFirsts hP (hS.mono fun _ hn => hn.1) (le_antisymm ha' ha)
  linarith

end Erdos361.Row6
