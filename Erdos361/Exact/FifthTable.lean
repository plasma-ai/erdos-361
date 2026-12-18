module

public import Erdos361.Exact.FifthExact
public import Erdos361.Exact.FifthSeven
public import Erdos361.Exact.FifthEstimate
import Erdos361.Exact.FifthSevenCorrection
import all Erdos361.Exact.MiddleCorrection

/-! # Both real cutoffs throughout the open fifth band -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- The order-seven progression starts as soon as the prefix exceeds one sixth. -/
noncomputable def fifthCounts (s : ℝ) (n : ℕ) : ℕ × ℕ :=
  let M := ⌊s * n⌋₊
  let N := n - ⌊(1 - s) * n⌋₊ - 1
  if 420 ∣ n then (fifthLow M n, fifthHigh N n)
  else if 60 ∣ n then (sevenCount M n + 3, n / 2 - N + sevenCount N n + 1)
  else (outerValue s n, outerValue (1 - s) n)

theorem fifth_table {s : ℝ} (hl : 1 / 6 < s) (hu : s < 1 / 5) :
    ∀ᶠ n in atTop, (maximumSizeReal s n, maximumSizeReal (1 - s) n) = fifthCounts s n := by
  filter_upwards [fifth_exact hl hu, fifth_seven_real hl hu,
    fifth_outer_exact hl hu] with n h h₇ ho
  by_cases hd : 420 ∣ n
  · rw [fifthCounts, ite_eq_left hd, Prod.mk.injEq]
    exact h hd
  rw [fifthCounts, ite_eq_right hd]
  by_cases h60 : 60 ∣ n
  · rw [ite_eq_left h60, Prod.mk.injEq]
    exact h₇ h60 (by omega)
  rw [ite_eq_right h60, Prod.mk.injEq]
  exact ho h60

theorem square_root_fifth_table {s : ℝ} (hl : 1 / 6 < s) (hu : s < 1 / 5) :
    SquareRootBound s (fun _ => True) ∧ SquareRootBound (1 - s) (fun _ => True) := by
  have hd : SquareRootBound s (fun n => 60 ∣ n) ∧
      SquareRootBound (1 - s) (fun n => 60 ∣ n) :=
    middle_merge_both (square_root_fifth_of_exact hl hu (fifth_exact hl hu))
      (square_root_fifth_seven hl hu) (by intro n hn; omega)
  exact middle_merge_both hd (square_root_fifth_outer hl hu) (fun _ _ => em _)

end Erdos361.Reciprocal
