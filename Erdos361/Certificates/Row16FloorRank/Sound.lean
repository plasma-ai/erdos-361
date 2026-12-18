module

public import Erdos361.Certificates.Row16FloorRank.Data
public import Erdos361.Certificates.Row16G15Shifted.Sound
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Coverage and exact budget interpretation for the frozen floor rank cells -/

@[expose] public section

namespace Erdos361.Certificates.Row16FloorRank

open Row16G15Shifted (Cell)

/-- The floor cutoff grid in real coordinates. -/
theorem sKnot_val (i : ℕ) : ((sKnot i).val : ℝ) = 8 / 27 + (i : ℝ) * (13 / 7425) := by
  norm_num [sKnot, NQ.val_add, NQ.val_nsmul, NQ.val_ofFrac]

/-- The floor minimum grid in real coordinates. -/
theorem aKnot_val (j : ℕ) : ((aKnot j).val : ℝ) = (j : ℝ) * (17 / 2400) := by
  norm_num [aKnot, NQ.val_nsmul, NQ.val_ofFrac]

/-- The nonnegative arithmetic records the same two upper bounds on loss. -/
theorem loss_val (i j : ℕ) : ((loss i j).val : ℝ) =
    min ((1 / 2) * ((aKnot (j + 1)).val : ℝ))
      (max (max (4 * ((sKnot (i + 1)).val : ℝ) - 1) 0 - (5 / 2) * ((aKnot j).val : ℝ)) 0) := by
  norm_num [loss, NQ.val_min, NQ.val_mul, NQ.val_nsmul, NQ.val_tsub, NQ.val_ofNat, NQ.val_ofFrac,
    Rat.cast_min, Rat.cast_max, Rat.cast_sub, Rat.cast_mul]

/-- The shifted cell encodes the frozen floor budget, with no extra error. -/
theorem budget_val {i j : ℕ} (hg : (cell i j).gate = true) :
    (((cell i j).budget.val : ℝ)) = 2 * (sKnot i).val - (loss i j).val := by
  have h := (Cell.bounds hg).2.1
  change (((cell i j).budget.val : ℝ)) =
    2 * (sKnot i).val - (4 / 5) * (((NQ.ofFrac 5 4).mul (loss i j)).val : ℝ) at h
  norm_num [NQ.val_mul, NQ.val_ofFrac] at h
  linarith only [h]

private theorem exists_grid_cell {l d s : ℝ} (K : ℕ) (hK : 0 < K) (hd : 0 < d)
    (hlo : l ≤ s) (hhi : s ≤ l + (K : ℝ) * d) :
    ∃ i : ℕ, i < K ∧ l + (i : ℝ) * d ≤ s ∧ s ≤ l + (i + 1 : ℕ) * d := by
  let q := (s - l) / d
  have hq₀ : 0 ≤ q := div_nonneg (sub_nonneg.mpr hlo) hd.le
  have hq₁ : q ≤ K := (div_le_iff₀ hd).mpr (by linarith only [hhi])
  have hFloor := Nat.floor_le hq₀
  have hCeil := Nat.lt_floor_add_one q
  obtain ⟨i, hi, hqi₀, hqi₁⟩ : ∃ i : ℕ, i < K ∧ (i : ℝ) ≤ q ∧ q ≤ (i + 1 : ℕ) := by
    by_cases h : ⌊q⌋₊ < K
    · exact ⟨⌊q⌋₊, h, hFloor, by simpa only [Nat.cast_add, Nat.cast_one] using hCeil.le⟩
    · have hK₁ : K - 1 + 1 = K := by omega
      exact ⟨K - 1, by omega, (Nat.cast_le.mpr (by omega)).trans hFloor, by simpa only [hK₁] using hq₁⟩
  have hiLo := (le_div_iff₀ hd).mp hqi₀
  have hiHi := (div_le_iff₀ hd).mp hqi₁
  exact ⟨i, hi, by linarith only [hiLo], by linarith only [hiHi]⟩

/-- The two uniform grids cover the entire floor rectangle, including its boundary. -/
theorem cells_cover {s a : ℝ} (hs₀ : 8 / 27 ≤ s) (hs₁ : s ≤ 256 / 825)
    (ha₀ : 0 ≤ a) (ha₁ : a ≤ 17 / 200) :
    ∃ i < 8, ∃ j < 12, (sKnot i).val ≤ s ∧ s ≤ (sKnot (i + 1)).val ∧
      (aKnot j).val ≤ a ∧ a ≤ (aKnot (j + 1)).val := by
  obtain ⟨i, hi, hsi₀, hsi₁⟩ := exists_grid_cell (d := 13 / 7425) 8 (by decide) (by norm_num) hs₀
    (by norm_num; exact hs₁)
  obtain ⟨j, hj, haj₀, haj₁⟩ := exists_grid_cell (d := 17 / 2400) 12 (by decide) (by norm_num) ha₀
    (by norm_num; exact ha₁)
  exact ⟨i, hi, j, hj, by rw [sKnot_val]; exact hsi₀, by rw [sKnot_val]; exact hsi₁,
    by rw [aKnot_val]; simpa only [zero_add] using haj₀, by rw [aKnot_val]; simpa only [zero_add] using haj₁⟩

/-- The checked score and gate apply at each of the 96 ordered pairs of grid cells. -/
theorem cell_checks {i j e : ℕ} (hi : i < 8) (hj : j < 12) (he : e ∈ orders) :
    (cell i j).gate = true ∧
      ((cell i j).score e).val < (e : ℝ) * ((2 * (cell i j).lower.val - 1 / 6) / 7) := by
  have hblock : blockOK i = true := by
    interval_cases i
    · exact floor_block_zero_ok
    · exact floor_block_one_ok
    · exact floor_block_two_ok
    · exact floor_block_three_ok
    · exact floor_block_four_ok
    · exact floor_block_five_ok
    · exact floor_block_six_ok
    · exact floor_block_seven_ok
  have h := List.all_eq_true.mp hblock j (List.mem_range.mpr hj)
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1, Cell.score_of_checked h.1 (List.all_eq_true.mp h.2 e he)⟩

end Erdos361.Certificates.Row16FloorRank
