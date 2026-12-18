module

public import Erdos361.Exact.FourMaximizers
public import Erdos361.Exact.MiddleTable
public import Erdos361.Exact.NinthsAll
import Erdos361.Exact.FourCorrection
import all Erdos361.Exact.MiddleCorrection
import Erdos361.Exact.OrderFiveAll
import Erdos361.Exact.QuarterBridgeExact
import Erdos361.Exact.SevenRampExact
import Mathlib.Tactic.Linarith

/-! # Exact counts for all targets from three sevenths to four sevenths -/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

/-- At three sevenths the two columns use the tie rules. At four
ninths the interval formula includes the triangular correction. -/
theorem middle_all {s : ℝ} (hl : 3 / 7 ≤ s) (hu : s ≤ 1 / 2) :
    ∀ᶠ n : ℕ in atTop,
      (maximumSizeReal s n, maximumSizeReal (1 - s) n) = middleCounts s n :=
  middle_table_of_profiles hl hu (quarter_bridge_control (by linarith)) (fun _ _ => ninths_profile)

theorem square_root_middle_all {s : ℝ} (hl : 3 / 7 ≤ s) (hu : s ≤ 1 / 2) :
    SquareRootBound s (fun _ => True) ∧ SquareRootBound (1 - s) (fun _ => True) :=
  square_root_middle_of_profiles hl hu (quarter_bridge_control (by linarith))
    (fun _ _ => ninths_profile)

/-- The order-four description of every maximizing set holds below
four ninths, except for the tie at three sevenths. -/
theorem four_maximizers_extended {M : ℕ → ℕ} {s : ℝ} (hl : 2 / 5 < s) (hu : s < 4 / 9)
    (hne : s ≠ 3 / 7) (hM : Tendsto (fun n => (M n : ℝ) / n) atTop (𝓝 s)) :
    ∀ᶠ n in atTop, 210 ∣ n → ¬ 4 ∣ n → FourMaximizers (M n) n := by
  rcases lt_or_ge s (5 / 12) with h | h
  · exact four_maximizers_right hl h hM
  exact four_maximizers_of_control (by decide) (by linarith) (by linarith)
    (quarter_bridge_regular h hu (quarter_bridge_control h hu) hne) hM

/-- The same table works down to two fifths off the multiples of 420. -/
theorem middle_off_420 {s : ℝ} (hl : 2 / 5 < s) (hu : s ≤ 1 / 2) :
    ∀ᶠ n : ℕ in atTop, ¬ 420 ∣ n →
      (maximumSizeReal s n, maximumSizeReal (1 - s) n) = middleCounts s n := by
  rcases lt_or_ge s (3 / 7) with h | h
  · have h₄ : s < 4 / 9 := by linarith
    have h₇ : s < 11 / 24 := by linarith
    have hf : ∀ᶠ n : ℕ in atTop, 210 ∣ n → ¬ 4 ∣ n →
        maximumSizeReal s n = ⌊s * n⌋₊ / 4 + 2 ∧
        let N := n - ⌊(1 - s) * n⌋₊ - 1
        maximumSizeReal (1 - s) n = n / 2 - N + N / 4 := by
      rcases lt_or_ge s (5 / 12) with hb | hb
      · exact four_real_right hl hb
      simpa only [ite_eq_right h.ne, add_zero] using quarter_bridge_real hb h₄
    filter_upwards [order_five_all (by linarith : 0 < s) hu,
      seven_ramp_real hl h₇, hf] with n ho hr hf hn
    by_cases hd : 210 ∣ n
    · have h4 : ¬ 4 ∣ n := by omega
      rw [middleCounts, ite_eq_left ⟨h₄, hd⟩, ite_eq_right h4]
      simpa only [ite_eq_right h.ne, add_zero] using Prod.ext (hf hd h4).1 (hf hd h4).2
    rw [middleCounts, ite_eq_right (fun h => hd h.2), centralCounts]
    by_cases h30 : 30 ∣ n
    · have h7 : ¬ 7 ∣ n := by omega
      rw [ite_eq_right (not_not.mpr h30), ite_eq_left ⟨h₇, h7⟩]
      exact Prod.ext (hr h30 h7).1 (hr h30 h7).2
    rw [ite_eq_left h30]
    exact ho h30
  exact (middle_all h hu).mono fun _ he _ => he

theorem square_root_middle_off_420 {s : ℝ} (hl : 2 / 5 < s) (hu : s ≤ 1 / 2) :
    SquareRootBound s (fun n => ¬ 420 ∣ n) ∧ SquareRootBound (1 - s) (fun n => ¬ 420 ∣ n) := by
  rcases lt_or_ge s (3 / 7) with h | h
  · have hf : SquareRootBound s (fun n => 210 ∣ n ∧ ¬ 4 ∣ n) ∧
        SquareRootBound (1 - s) (fun n => 210 ∣ n ∧ ¬ 4 ∣ n) := by
      rcases lt_or_ge s (5 / 12) with hb | hb
      · exact square_root_four_right hl hb
      exact square_root_quarter_bridge_real hb (by linarith)
    exact middle_merge_both (square_root_off_210 hl (by linarith)) hf (by intro n hn; omega)
  obtain ⟨⟨C, hc⟩, D, hd⟩ := square_root_middle_all h hu
  exact ⟨⟨C, hc.mono fun _ he _ => he trivial⟩, D, hd.mono fun _ he _ => he trivial⟩

end Erdos361.Reciprocal
