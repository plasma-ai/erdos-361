module

public import Erdos361.Exact.ThirdComplete
public import Erdos361.Exact.ThirdCompleteCorrection
public import Erdos361.Exact.SevenRangeExact
public import Erdos361.Exact.TenthsAll
import all Erdos361.Exact.MiddleCorrection
import Erdos361.Exact.SevenRangeExactCorrection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The two columns from eight twenty-sevenths up to thirteen thirty-sixths -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- The extra row at three tenths is available even on multiples of 420. -/
def ThirdCovered (s : ℝ) (n : ℕ) : Prop :=
  19 / 60 ≤ s ∨ ¬ 420 ∣ n ∨ s = 3 / 10

noncomputable def thirdTable (s : ℝ) (n : ℕ) : ℕ × ℕ :=
  if 19 / 60 ≤ s then thirdCounts s n
  else if s = 3 / 10 then tenthsValues n
  else if 60 ∣ n then
    let N := n - ⌊(1 - s) * n⌋₊ - 1
    (sevenCount ⌊s * n⌋₊ n + 3, n / 2 - N + sevenCount N n + 1)
  else (thirdOuterValue s n, thirdOuterValue (1 - s) n)

theorem third_table {s : ℝ} (hl : 8 / 27 ≤ s) (hu : s < 13 / 36) :
    ∀ᶠ n : ℕ in atTop, ThirdCovered s n →
      (maximumSizeReal s n, maximumSizeReal (1 - s) n) = thirdTable s n := by
  rcases le_or_gt (19 / 60) s with h | h
  · filter_upwards [third_complete h hu] with n he _
    simpa only [thirdTable, ite_eq_left h] using he
  by_cases he : s = 3 / 10
  · subst s
    filter_upwards [tenths_all] with n ht _
    simpa only [thirdTable, ite_eq_right h.not_ge, ite_true,
      show (1 : ℝ) - 3 / 10 = 7 / 10 by norm_num] using ht
  filter_upwards [seven_range_real hl h, third_outer_exact (show 1 / 4 < s by linarith)
    (by linarith)] with n h7 ho hn
  simp only [thirdTable, ite_eq_right h.not_ge, ite_eq_right he]
  by_cases hd : 60 ∣ n
  · have h420 := (hn.resolve_left h.not_ge).resolve_right he
    rw [ite_eq_left hd]
    exact Prod.ext (h7 hd (by omega)).1 (h7 hd (by omega)).2
  rw [ite_eq_right hd]
  exact Prod.ext (ho hd).1 (ho hd).2

/-- On multiples of 420 the rounding errors in the two counts
at three tenths are bounded by six and two respectively. -/
private theorem third_table_tenths :
    SquareRootBound (3 / 10) (fun n => 420 ∣ n) ∧
      SquareRootBound (1 - 3 / 10) (fun n => 420 ∣ n) := by
  rw [show (1 : ℝ) - 3 / 10 = 7 / 10 by norm_num]
  constructor <;> apply square_root_of_linear (by norm_num)
  · refine ⟨{3 / 55}, 6, ?_⟩
    filter_upwards [tenths_all] with n h
    intro hd
    refine ⟨_, Finset.mem_singleton_self _, ?_⟩
    have he := congrArg Prod.fst h
    simp only [tenthsValues, ite_eq_left hd] at he
    rw [he, abs_le]
    have hl : 3 * (n : ℝ) ≤ 55 * (((3 * n + 280) / 55 : ℕ) : ℝ) := by
      exact_mod_cast (show 3 * n ≤ 55 * ((3 * n + 280) / 55) by omega)
    have hu : 55 * (((3 * n + 280) / 55 : ℕ) : ℝ) ≤ 3 * n + 280 := by
      exact_mod_cast Nat.mul_div_le (3 * n + 280) 55
    constructor <;> linarith
  · refine ⟨{14 / 55}, 2, ?_⟩
    filter_upwards [tenths_all] with n h
    intro hd
    refine ⟨_, Finset.mem_singleton_self _, ?_⟩
    have he := congrArg Prod.snd h
    simp only [tenthsValues, ite_eq_left hd] at he
    rw [he, abs_le]
    have hl : 14 * (n : ℝ) ≤ 55 * (((14 * n + 85) / 55 : ℕ) : ℝ) := by
      exact_mod_cast (show 14 * n ≤ 55 * ((14 * n + 85) / 55) by omega)
    have hu : 55 * (((14 * n + 85) / 55 : ℕ) : ℝ) ≤ 14 * n + 85 := by
      exact_mod_cast Nat.mul_div_le (14 * n + 85) 55
    constructor <;> linarith

theorem square_root_third_table {s : ℝ} (hl : 8 / 27 ≤ s) (hu : s < 13 / 36) :
    SquareRootBound s (ThirdCovered s) ∧ SquareRootBound (1 - s) (ThirdCovered s) := by
  rcases le_or_gt (19 / 60) s with h | h
  · rw [show ThirdCovered s = fun _ => True by funext n; simp [ThirdCovered, h]]
    exact square_root_third_complete h hu
  have hm : SquareRootBound s (fun n => ¬ 420 ∣ n) ∧
      SquareRootBound (1 - s) (fun n => ¬ 420 ∣ n) :=
    middle_merge_both (square_root_third_outer (by linarith) (by linarith))
      (square_root_seven_range hl h) (by intro n hn; omega)
  by_cases he : s = 3 / 10
  · subst s
    exact middle_merge_both hm third_table_tenths (by intro n _; omega)
  rw [show ThirdCovered s = fun n => ¬ 420 ∣ n by funext n; simp [ThirdCovered, h.not_ge, he]]
  exact hm

end Erdos361.Reciprocal
