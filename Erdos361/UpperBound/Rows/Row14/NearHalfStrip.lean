module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.Rows.Row14.DonorLight
import Erdos361.UpperBound.Rows.Row14.Lev
import Erdos361.UpperBound.Rows.Row14.NearHalf
import Erdos361.UpperBound.Rows.Row14.Reversed
import Erdos361.UpperBound.Rows.T3.Truncate
import Mathlib.Tactic.Linarith

/-! # Row 14 near one half

On multiples of 30 with `s ∈ [4/9, 11/24]`, every scale `a > 0` has `P(s) ≤ (3s - 1/2)/7`: the
small-scale bound up to `1/16`, the reversed-window cover up to `1/9`, the pure triple at
period `3x` up to `5/42`, the donor shell at `13/29` up to `1/7`, the pure triple at period
`2x` up to `1/6`, and Lev types from `1/6` on. -/

@[expose] public section

open Filter Topology

namespace Erdos361.Row14

open Shared

/-- **Row 14 near one half.** On multiples of 30 with `s ∈ [4/9, 11/24]`, a standing profile of
scale `a > 0` has `P(s) ≤ (3s - 1/2)/7`. -/
theorem profile_le_nearHalf {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}
    (hP : StandingProfile U S P a) (h30 : ∀ᶠ n in U, 30 ∣ n) (hlo : 4 / 9 ≤ s)
    (hhi : s ≤ 11 / 24) (ha : 0 < a) : P s ≤ (3 * s - 1 / 2) / 7 := by
  rcases le_total a (1 / 16) with h₁ | h₁
  · exact profile_le_ticket hP h30 (by linarith) hhi ha h₁
  rcases le_total a (1 / 9) with h₂ | h₂
  · exact profile_le_intermediate hP h30 hlo hhi h₁ h₂
  rcases le_total a (5 / 42) with h₃ | h₃
  · exact profile_le_thirdPeriod hP h30 hhi h₂ (by linarith)
  rcases le_total a (1 / 7) with h₄ | h₄
  · exact profile_le_donor hP h30 hlo hhi h₃ h₄
  rcases le_total a (1 / 6) with h₅ | h₅
  · exact profile_le_doublePeriod hP h30 hhi h₄ (by linarith)
  · exact profile_le_lev hP h30 (by linarith) hhi (by linarith)

/-- **Row 14 near one half** as a prefix bound on multiples of 30 for `0 ≤ a ≤ s`. -/
theorem scaledPrefixBound_nearHalf {s : ℝ} (hlo : 4 / 9 ≤ s) (hhi : s ≤ 11 / 24) :
    ScaledPrefixBound 30 s ((3 * s - 1 / 2) / 7) 0 s :=
  T3.scaledPrefixBound_of_pos (by linarith) fun _ _ _ _ hP hS ha _ hbad =>
    hbad.not_ge (profile_le_nearHalf hP (hS.mono fun _ hn => hn.1) hlo hhi ha)

end Erdos361.Row14
