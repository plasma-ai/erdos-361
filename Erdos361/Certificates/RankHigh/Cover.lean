module

public import Mathlib.Basic.Real.Basic
import Erdos361.Certificates.RankHigh.Data
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The two high-minimum cells of the upper cutoff band -/

@[expose] public section

namespace Erdos361.Certificates.RankHigh

/-- The order-five benchmark for the upper cutoff band. -/
noncomputable def benchmark (c : ℝ) : ℝ := (2 * c - 1 / 4) / 5

/-- The high-minimum gates below `7/16`. -/
def LowerGates (c : ℝ) : Prop :=
  let r := benchmark c
  let H := (4 * c - 1) / 6
  1 / 12 ≤ r ∧ H ≤ r ∧ c ≤ 4 * r ∧ 3 * c - 3 * r ≤ 1 ∧ 4 * c - 8 * r ≤ 1

/-- The gates for the reflected slab above `7/16`. -/
def UpperGates (c : ℝ) : Prop :=
  let r := benchmark c
  let L := 2 * c - 6 * r
  1 / 12 ≤ r ∧ 3 * r ≤ c ∧ 4 * c - 8 * r ≤ 1 ∧ 3 * c - 3 * r ≤ 1 ∧ c ≤ 4 * r ∧
    1 ≤ 4 * L + 6 * r ∧ 1 / 2 - 3 * r ≤ L ∧ 0 ≤ 1 - 3 * c + 4 * r ∧ c ≤ 1 / 2 ∧
    1 ≤ L + 6 * r + 3 * (1 - 2 * c) ∧ 1 ≤ 8 * r + 4 * (1 - 2 * c) ∧
    0 ≤ 16 * r + 4 - 13 * c ∧ 4 * r ≤ 2 / 3

/-- All five affine gates hold on the lower closed cutoff cell. -/
theorem lowerGates_of_mem {c : ℝ} (hl : 9 / 22 ≤ c) (hh : c ≤ 7 / 16) : LowerGates c := by
  have h := checkList_sound lowerData_ok (c := c)
    (by norm_num [NQ.val, NQ.den]; exact hl) (by norm_num [NQ.val, NQ.den]; exact hh)
  norm_num [lowerData, Gate.Holds, NQ.val, NQ.den] at h
  rcases h with ⟨h0, h1, h2, h3, h4⟩
  unfold LowerGates benchmark
  exact ⟨by linarith only [h0], by linarith only [h1], by linarith only [h2],
    by linarith only [h3], by linarith only [h4]⟩

/-- All thirteen affine gates hold on the upper closed cutoff cell. -/
theorem upperGates_of_mem {c : ℝ} (hl : 7 / 16 ≤ c) (hh : c ≤ 17 / 36) : UpperGates c := by
  have h := checkList_sound upperData_ok (c := c)
    (by norm_num [NQ.val, NQ.den]; exact hl) (by norm_num [NQ.val, NQ.den]; exact hh)
  norm_num [upperData, Gate.Holds, NQ.val, NQ.den] at h
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  unfold UpperGates benchmark
  exact ⟨by linarith only [h0], by linarith only [h1], by linarith only [h2],
    by linarith only [h3], by linarith only [h4], by linarith only [h5], by linarith only [h6],
    by linarith only [h7], by linarith only [h8], by linarith only [h9], by linarith only [h10],
    by linarith only [h11], by linarith only [h12]⟩

end Erdos361.Certificates.RankHigh
