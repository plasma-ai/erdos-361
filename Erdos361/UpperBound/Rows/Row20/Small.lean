module

public import Erdos361.UpperBound.Rows.Row20.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The first minimum-scale interval -/

@[expose] public section

open Filter

namespace Erdos361.Row20

/-- The conditional sparse-prefix score in the G22 conductor comparison. -/
noncomputable def sparseScore (t : ℝ) : ℝ := t ^ 2 / (1 + t - t ^ 2 / 4)

/-- The sparse bound under a strict excess at the specified counting cutoff. -/
def SparsePrefixAt (s : ℝ) : Prop :=
  ∀ (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a : ℝ),
    StandingProfile U S P a → (∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n)) →
      ramp s < P s → ∀ t : ℝ, 1 / 30 ≤ t → t ≤ s →
      P t ≤ sparseScore t

/-- The sparse bound for every cutoff of the ramp. -/
def SparsePrefix : Prop := ∀ s, left ≤ s → s ≤ right → SparsePrefixAt s

/-- The reverse-window remainder at the join with the bound `13/34`
on paired windows. This is the small-scale result of the graph-cell tests and the two
reverse-window arrangements, with limiting minimum scale including zero. -/
def TinyReverseRemainderAt (s : ℝ) : Prop :=
  ∀ (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a : ℝ),
    StandingProfile U S P a → (∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n)) →
      ramp s < P s → benchmark < P anchor →
      0 ≤ a → a ≤ 1 / 135 →
      P anchor - P (1 / 3 - anchor) ≤
        (13 / 34) * (2 * anchor - 1 / 3 + (5 / 3 - 13 / 34) / 135) / 2

/-- The tiny-scale reverse-window remainder for every cutoff of the ramp. -/
def TinyReverseRemainder : Prop := ∀ s, left ≤ s → s ≤ right → TinyReverseRemainderAt s

/-- The physical reverse-window comparison on the second small-minimum interval.
The sparse input is needed only through the counting cutoff. -/
def SmallReverseWindowsAt (s : ℝ) : Prop :=
  ∀ (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (P : ℝ → ℝ) (a : ℝ),
    StandingProfile U S P a → (∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n)) →
      1 / 135 ≤ a → a ≤ shortStart → ramp s < P s → benchmark < P anchor →
      (∀ t, 1 / 30 ≤ t → t ≤ s → P t ≤ sparseScore t) → P anchor ≤ benchmark

/-- The second small-minimum phase for every cutoff of the ramp. -/
def SmallReverseWindows : Prop := ∀ s, left ≤ s → s ≤ right → SmallReverseWindowsAt s

/-- The sparse prefix and reverse-window remainder fit strictly below the benchmark. -/
theorem tiny_score_lt :
    sparseScore (1 / 3 - anchor) +
      (13 / 34) * (2 * anchor - 1 / 3 + (5 / 3 - 13 / 34) / 135) / 2 < benchmark := by
  norm_num [sparseScore, anchor, benchmark]

/-- The small-scale reverse-window remainder and sparse bound exclude an excess
through the first scale interval. -/
theorem scaled_tiny {s : ℝ} (hsparse : SparsePrefixAt s) (htiny : TinyReverseRemainderAt s)
    (hs₀ : left ≤ s) (hs₁ : s ≤ right) : ScaledPrefixBound 420 s (ramp s) 0 (1 / 135) := by
  apply Shared.scaledPrefixBound_of_profiles
  intro U S P a hP hS ha₀ _ ha₁ hex
  have hexA := anchor_excess_of_ramp_excess hP.toIsProfile hs₀ hs₁ hex
  have hprefix := hsparse U S P a hP hS hex (1 / 3 - anchor)
    (by norm_num [anchor]) ((show 1 / 3 - anchor ≤ left by norm_num [anchor, left]).trans hs₀)
  have hrem := htiny U S P a hP hS hex hexA ha₀ ha₁
  linarith [tiny_score_lt]

end Erdos361.Row20
