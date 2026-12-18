module

public import Erdos361.UpperBound.Shared.Scaled
import Erdos361.UpperBound.Rows.Row1.TwoWindows
import Erdos361.UpperBound.Shared.Hits
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Row 1, range 8: excluded generators from `22/245` to `1/10`

Put `s = 79/280`,
`B = 1/20` and `g = 4 (s - a - B)/3`, and suppose `P(s) > B` at a scale `a ∈ [22/245, 1/10]`.

- No actual period has a scale `t ∈ [g, 1/5]`: the two-window bound at two slots `s` gives
  `Z_t(s) ≤ t/4`, and packing below the window gives `P(s) ≤ max (t/4) (s - a - 3t/4) ≤ B`.
- For `a ≥ 13/140` the period `2x` has scale `2a ∈ [g, 1/5]`.
- For `a ≤ 13/140` the members `2z` and `x + z` exclude every prefix height in `(g/2, 1/5 - a)`.
  The two-window bound at the period `2x` gives `P(s) - P(s - 2a) ≤ a/2`, and the exclusion
  leaves `P(s - 2a) ≤ P(g/2) ≤ (g/2 - a)₊ ≤ B - a/2`.

Zero margins: `g ≤ 2a` at `a = 13/140`, `2a ≤ 1/5` and `0 ≤ B - a/2` at `a = 1/10`, and
`g - a ≤ 1/10` and `g/2 - a ≤ B - a/2` at `a = 22/245`. Every gate is a closed affine
inequality in `a`, and the contradiction comes from the strict excess `P(s) > B`. -/

@[expose] public section

open Filter Topology

namespace Erdos361.Row1

open Shared

/-- **Row 1, range 8.** On multiples of 420, scales in `[22/245, 1/10]` give
`P(79/280) ≤ 1/20`. -/
theorem scaled_large : ScaledPrefixBound 420 (79 / 280) (1 / 20) (22 / 245) (1 / 10) := by
  refine scaledPrefixBound_of_profiles fun U S P a hP hS _ haLo haHi hex => ?_
  have h420 : ∀ᶠ n in U, 420 ∣ n := hS.mono fun _ h => h.1
  have hx : ∀ᶠ n in U, leastPositive (S n) ∈ S n := Eventually.of_forall fun n =>
    leastPositive_mem (S n)
  set g := 4 * (79 / 280 - a - 1 / 20) / 3 with hg
  -- No actual period has scale in `[g, 1/5]`.
  have hnone (y : ℕ → ℕ) (t : ℝ) (hy : IsActualPeriod U S y t) (hgt : g ≤ t)
      (ht : t ≤ 1 / 5) : False :=
    absurd hgt (not_le.mpr (period_lt hP h420 hex (by linarith) hy ht))
  have hy₂ := isActualPeriod_two_mul hx hP.scale (by linarith)
  rcases le_total (13 / 140) a with hbig | hsmall
  · -- The period `2x` has scale in `[g, 1/5]`; zero margins at `13/140` and `1/10`.
    exact hnone _ _ hy₂ (by linarith) (by linarith)
  -- The members `2z` and `x + z` exclude the heights in `(g/2, 1/5 - a)`.
  have hhit (z : ℕ → ℕ) (ζ : ℝ) (hlo : g / 2 < ζ) (hhi : ζ < 1 / 5 - a)
      (hz : ∀ᶠ n in U, z n ∈ S n) (hzt : Tendsto (fun n => (z n : ℝ) / n) U (𝓝 ζ)) :
      ∀ᶠ n in U, n ∈ S n := by
    exfalso
    rcases le_total ζ (1 / 10) with hζ | hζ
    · exact hnone _ _ (isActualPeriod_two_mul hz hzt (by linarith)) (by linarith) (by linarith)
    · -- Zero margin in `g - a ≤ 1/10` at `22/245`.
      exact hnone _ _ (isActualPeriod_add hx hz hP.scale hzt (by linarith)) (by linarith)
        (by linarith)
  obtain ⟨-, hconst⟩ := exclusion U S P (g / 2) (1 / 5 - a) hP.toIsProfile hP.omits hhit
  -- The top pair of the period `2x` costs at most `a/2`.
  have hw := windowMass_pair_le_half (u := 79 / 280) (v := 79 / 280) hP h420 hex
    (by linarith) (by norm_num) (by linarith) hy₂ (by norm_num) le_rfl (by linarith)
    (by linarith)
  unfold windowMass at hw
  -- The donor below the pair has no members above `g/2`.
  have hmid : P (79 / 280 - 2 * a) ≤ P (g / 2) := by
    rcases le_total (79 / 280 - 2 * a) (g / 2) with h | h
    · exact profile_monotone hP.toIsProfile h
    rcases h.lt_or_eq with h | h
    · refine le_of_forall_pos_le_add fun ε hε => ?_
      have hm := lt_min hε (sub_pos.mpr h)
      have hm₁ := min_le_left ε (79 / 280 - 2 * a - g / 2)
      have hm₂ := min_le_right ε (79 / 280 - 2 * a - g / 2)
      set w := g / 2 + min ε (79 / 280 - 2 * a - g / 2) / 2 with hw
      have hgw : g / 2 < w := by linarith
      rw [hconst (79 / 280 - 2 * a) w h (by linarith) hgw (by linarith)]
      linarith [profile_sub_le hP.toIsProfile hgw.le]
    · rw [h]
  -- Zero margin in `(g/2 - a)₊ ≤ B - a/2` at `22/245` and at `1/10`.
  have hgate : max 0 (g / 2 - a) ≤ 1 / 20 - a / 2 := max_le (by linarith) (by linarith)
  linarith [profile_le_width hP (g / 2)]

end Erdos361.Row1
