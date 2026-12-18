module

public import Erdos361.Exact.QuarterBridgeCounts
public import Erdos361.Exact.SquareRootBound
import Mathlib.Tactic.Linarith

/-! # The square-root correction at the order-seven tie and its neighbors -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- The quarter prefix and its reflection have bounded errors from
their respective slopes, including the extra site at three sevenths. -/
theorem square_root_quarter_bridge {s : ℝ}
    (hl : 5 / 12 ≤ s) (hu : s < 4 / 9) (hc : QuarterBridgeControl s) :
    SquareRootBound s (fun n => 210 ∣ n ∧ ¬ 4 ∣ n) ∧
      SquareRootBound (1 - s) (fun n => 210 ∣ n ∧ ¬ 4 ∣ n) := by
  constructor <;> apply square_root_of_linear (by linarith)
  · refine ⟨{s / 4}, 4, ?_⟩
    filter_upwards [quarter_bridge_counts hl hu hc] with n h
    rintro ⟨hdn, h4⟩
    refine ⟨s / 4, by simp, ?_⟩
    rw [(h hdn h4).1]
    let M := ⌊s * n⌋₊
    let L := M / 4 + 2 + (if s = 3 / 7 then 1 else 0)
    have hb : (M : ℝ) ≤ 4 * L ∧ 4 * (L : ℝ) ≤ M + 12 := by
      exact_mod_cast (show M ≤ 4 * L ∧ 4 * L ≤ M + 12 by unfold L; split <;> omega)
    have hM : |(M : ℝ) - s * n| ≤ 2 := Shared.abs_floor_sub_le (by linarith) n
    exact abs_le.mpr ⟨by linarith only [hb.1, (abs_le.mp hM).1],
      by linarith only [hb.2, (abs_le.mp hM).2]⟩
  · refine ⟨{1 / 2 - 3 * s / 4}, 4, ?_⟩
    filter_upwards [quarter_bridge_counts hl hu hc] with n h
    rintro ⟨hdn, h4⟩
    refine ⟨1 / 2 - 3 * s / 4, by simp, ?_⟩
    rw [(h hdn h4).2]
    let M := ⌊(1 - s) * n⌋₊
    let N := n - M - 1
    let H := n / 2 - N + N / 4 + (if s = 3 / 7 then 1 else 0)
    have hm : n < 2 * M + 2 := by
      have hlo := mul_le_mul_of_nonneg_right hu.le (Nat.cast_nonneg (α := ℝ) n)
      have hhi : (1 - s) * n < (M : ℝ) + 1 := Nat.lt_floor_add_one _
      exact_mod_cast (show (n : ℝ) < 2 * M + 2 by linarith [Nat.cast_nonneg (α := ℝ) n])
    have h6 := (by decide : 6 ∣ 210).trans hdn
    have hb : 2 * (n : ℝ) ≤ 4 * H + 3 * N + 3 ∧ 4 * (H : ℝ) + 3 * N ≤ 2 * n + 4 := by
      exact_mod_cast (show 2 * n ≤ 4 * H + 3 * N + 3 ∧ 4 * H + 3 * N ≤ 2 * n + 4 by
        unfold H N
        split <;> omega)
    have hN : |(N : ℝ) - s * n| ≤ 2 := by
      simpa only [N, M, sub_sub_cancel] using
        Shared.abs_reflectedCutoff_sub_le (by linarith : 0 ≤ 1 - s) (by linarith) n
    exact abs_le.mpr ⟨by linarith only [hb.1, (abs_le.mp hN).2],
      by linarith only [hb.2, (abs_le.mp hN).1]⟩

end Erdos361.Reciprocal
