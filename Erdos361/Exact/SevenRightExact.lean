module

public import Erdos361.Exact.SevenRightExactOfProfile
import Erdos361.Exact.SevenRightProfile

/-! # The order-seven counts from thirteen thirty-sixths to two fifths -/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

/-- The two columns compare the same progression and interval
counts when the cutoff moves across the join. -/
theorem seven_right_moving {s : ℝ} {M : ℕ → ℕ} (hl : 13 / 36 ≤ s) (hu : s < 2 / 5)
    (hM : Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 s)) :
    ∀ᶠ n in atTop, 60 ∣ n → ¬ 7 ∣ n →
      intervalMaximumSize (M n) n = sevenRightCount (M n) n + 2 ∧
      intervalMaximumSize (n - M n - 1) n = n / 2 - M n + sevenRightCount (M n) n + 1 := by
  filter_upwards [seven_right_moving_of_profile seven_right_profile hl hu hM] with n h
  intro hd h7
  obtain ⟨h₁, h₂, -⟩ := h hd h7
  exact ⟨h₁, h₂⟩

/-- At the two fixed floor cutoffs the interval wins strictly. -/
theorem seven_right_join :
    ∀ᶠ n : ℕ in atTop, 60 ∣ n → ¬ 7 ∣ n →
      maximumSizeReal (13 / 36) n = n / 12 + 3 ∧
      maximumSizeReal (23 / 36) n = n / 2 - (n - ⌊(23 / 36 : ℝ) * n⌋₊ - 1) + n / 12 + 2 :=
  seven_right_join_of_profile seven_right_profile

/-- In the open interval the order-seven count gives each column. -/
theorem seven_right_real {s : ℝ} (hl : 13 / 36 < s) (hu : s < 2 / 5) :
    ∀ᶠ n : ℕ in atTop, 60 ∣ n → ¬ 7 ∣ n →
      maximumSizeReal s n = sevenMoreCount ⌊s * n⌋₊ n + 2 ∧
      let N := n - ⌊(1 - s) * n⌋₊ - 1
      maximumSizeReal (1 - s) n = n / 2 - N + sevenMoreCount N n + 1 := by
  filter_upwards [seven_right_counts_of_profile seven_right_profile hl.le hu] with n h
  intro hd h7
  obtain ⟨h₁, h₂, he⟩ := h hd h7
  rw [(he hl).1] at h₁
  rw [(he hl).2] at h₂
  exact ⟨h₁, h₂⟩

theorem square_root_seven_right {s : ℝ} (hl : 13 / 36 ≤ s) (hu : s < 2 / 5) :
    SquareRootBound s (fun n => 60 ∣ n ∧ ¬ 7 ∣ n) ∧
      SquareRootBound (1 - s) (fun n => 60 ∣ n ∧ ¬ 7 ∣ n) :=
  square_root_seven_right_of_profile seven_right_profile hl hu

end Erdos361.Reciprocal
