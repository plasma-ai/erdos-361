module

public import Erdos361.Exact.QuarterBridgeCorrection
import Erdos361.Exact.QuarterBridgeFour
import Erdos361.Exact.QuarterBridgeLow
import Erdos361.Exact.QuarterBridgeTypes

/-! # Exact counts from five twelfths up to four ninths on multiples of 210 -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

theorem quarter_bridge_control {s : ℝ} (hl : 5 / 12 ≤ s) (hu : s < 4 / 9) :
    QuarterBridgeControl s := by
  intro U S P a hP hS _ ha hm
  rcases lt_or_ge a (s / 4) with h | h
  · obtain ⟨hlo, hsa, ha', -⟩ := quarter_bridge_low hP hS ha hl hu h hm
    exact (quarter_bridge_four hP hS hlo hu hsa h ha' hm).elim
  exact quarter_bridge_types hP hS hl hu h hm

theorem quarter_bridge_real {s : ℝ} (hl : 5 / 12 ≤ s) (hu : s < 4 / 9) :
    ∀ᶠ n : ℕ in atTop, 210 ∣ n → ¬ 4 ∣ n →
      maximumSizeReal s n = ⌊s * n⌋₊ / 4 + 2 + (if s = 3 / 7 then 1 else 0) ∧
      let N := n - ⌊(1 - s) * n⌋₊ - 1
      maximumSizeReal (1 - s) n = n / 2 - N + N / 4 + (if s = 3 / 7 then 1 else 0) :=
  quarter_bridge_counts hl hu (quarter_bridge_control hl hu)

theorem square_root_quarter_bridge_real {s : ℝ} (hl : 5 / 12 ≤ s) (hu : s < 4 / 9) :
    SquareRootBound s (fun n => 210 ∣ n ∧ ¬ 4 ∣ n) ∧
      SquareRootBound (1 - s) (fun n => 210 ∣ n ∧ ¬ 4 ∣ n) :=
  square_root_quarter_bridge hl hu (quarter_bridge_control hl hu)

end Erdos361.Reciprocal
