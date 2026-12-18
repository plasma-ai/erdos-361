module

public import Erdos361.Exact.NinthsProfile
public import Erdos361.Exact.NinthsTable
public import Erdos361.Exact.SquareRootHalf
import all Erdos361.Exact.CentralCorrection
import Mathlib.Tactic.Linarith

/-! # Both exact counts and the correction from four ninths to five ninths -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- The threshold in the moving table is uniform over these integer cutoffs. -/
theorem ninths_interval :
    ∀ᶠ n : ℕ in atTop, 210 ∣ n → ∀ N : ℕ, n - 5 * n / 9 - 1 ≤ N → 2 * N + 6 ≤ n →
      intervalMaximumSize N n = N - n / 3 + 1 + triangularInverse (n - 2 * N) ∧
      intervalMaximumSize (n - N - 1) n = n / 6 + 1 :=
  ninths_interval_of_profile ninths_profile

/-- The two floor conventions at and above the endpoint. -/
theorem ninths_counts {s : ℝ} (hl : 4 / 9 ≤ s) (hu : s ≤ 11 / 24) :
    ∀ᶠ n : ℕ in atTop, 210 ∣ n →
      maximumSizeReal s n = ⌊s * n⌋₊ - n / 3 + 1 + triangularInverse (n - 2 * ⌊s * n⌋₊) ∧
      maximumSizeReal (1 - s) n = n / 6 + 1 :=
  ninths_real_of_profile ninths_profile hl hu

/-- The central table holds on every target class. -/
theorem ninths_all {s : ℝ} (hl : 4 / 9 ≤ s) (hu : s ≤ 1 / 2) :
    ∀ᶠ n : ℕ in atTop,
      (maximumSizeReal s n, maximumSizeReal (1 - s) n) = centralCounts s n :=
  ninths_central_of_profile ninths_profile hl hu

theorem square_root_ninths_all {s : ℝ} (hl : 4 / 9 ≤ s) (hu : s ≤ 1 / 2) :
    SquareRootBound s (fun _ => True) ∧ SquareRootBound (1 - s) (fun _ => True) :=
  square_root_of_central (by linarith) hu (ninths_all hl hu)

end Erdos361.Reciprocal
