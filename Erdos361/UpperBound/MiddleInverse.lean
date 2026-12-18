module

public import Erdos361.UpperBound.MiddleThreshold
public import Erdos361.Reciprocal.Upper
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The four linear inverse rows of the middle cutoff table -/

@[expose] public section

namespace Erdos361

/-- If every positive integer below q divides d, the linear inverse bound applies to all
multiples of d whenever the cutoff times q-1 is at most one. -/
theorem middleThreshold_inverse {d q : ℕ} (hq : 2 ≤ q)
    (hd : ∀ j : ℕ, 0 < j → j < q → j ∣ d) {s : ℝ} (hs : 0 ≤ s)
    (hrange : ((q - 1 : ℕ) : ℝ) * s ≤ 1) : MiddleThreshold d s (s / q) := by
  intro ε hε
  obtain ⟨η, hηpos, hη⟩ := exists_rat_btwn hε
  obtain ⟨N, hN, hbound⟩ :=
    Reciprocal.linear_inverse_bound q η hq (by exact_mod_cast hηpos)
  refine ⟨N, fun n hn hdn => ?_⟩
  have hn' := hN.trans_le hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn'
  let E := ⌊s * n⌋₊
  have hE : (E : ℝ) ≤ s * n := Nat.floor_le (mul_nonneg hs hnR.le)
  have hEn : (q - 1) * E ≤ n := by
    exact_mod_cast calc
      ((q - 1 : ℕ) : ℝ) * (E : ℝ) ≤ ((q - 1 : ℕ) : ℝ) * (s * n) :=
        mul_le_mul_of_nonneg_left hE (Nat.cast_nonneg _)
      _ = (((q - 1 : ℕ) : ℝ) * s) * n := (mul_assoc ..).symm
      _ ≤ n := by simpa using mul_le_mul_of_nonneg_right hrange hnR.le
  obtain ⟨A, hA, havoid, hcard⟩ := Reciprocal.exists_intervalMaximumSize_avoider E n hn'
  have hAcard : (A.card : ℝ) ≤ (E : ℝ) / q + (η : ℝ) * n := by
    have hh := hbound n hn E hEn (fun j hj hlt => (hd j hj hlt).trans hdn) A hA havoid
    have hhR := (Rat.cast_le (K := ℝ)).mpr hh
    simpa only [Rat.cast_natCast, Rat.cast_add, Rat.cast_div, Rat.cast_mul] using hhR
  change A.card = maximumSizeReal s n at hcard
  rw [← hcard]
  apply (div_le_iff₀ hnR).mpr
  calc
    _ ≤ (E : ℝ) / q + (η : ℝ) * n := hAcard
    _ ≤ (s * n) / q + ε * n := add_le_add (div_le_div_of_nonneg_right hE (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_right hη.le hnR.le)
    _ = (s / q + ε) * n := by ring

/-- The linear row for all targets. -/
theorem middleThreshold_one_half {s : ℝ} (hl : 1 / 5 ≤ s) (hu : s ≤ 1 / 2) :
    MiddleThreshold 1 s (s / 2) := by
  apply middleThreshold_inverse (q := 2) (by decide) (fun j hj hlt => by
    have : j = 1 := by omega
    simp [this])
    (by linarith)
  norm_num
  linarith

/-- The linear row for targets divisible by two. -/
theorem middleThreshold_two_third {s : ℝ} (hl : 1 / 5 ≤ s) (hu : s ≤ 1 / 2) :
    MiddleThreshold 2 s (s / 3) := by
  apply middleThreshold_inverse (q := 3) (by decide) (fun j hj hlt => by interval_cases j <;> decide)
    (by linarith)
  norm_num
  linarith

/-- The linear row for targets divisible by six. -/
theorem middleThreshold_six_fourth {s : ℝ} (hl : 1 / 5 ≤ s) (hu : s ≤ 1 / 3) :
    MiddleThreshold 6 s (s / 4) := by
  apply middleThreshold_inverse (q := 4) (by decide) (fun j hj hlt => by interval_cases j <;> decide)
    (by linarith)
  norm_num
  linarith

/-- The linear row for targets divisible by twelve. -/
theorem middleThreshold_twelve_fifth {s : ℝ} (hl : 1 / 5 ≤ s) (hu : s ≤ 1 / 4) :
    MiddleThreshold 12 s (s / 5) := by
  apply middleThreshold_inverse (q := 5) (by decide) (fun j hj hlt => by interval_cases j <;> decide)
    (by linarith)
  norm_num
  linarith

end Erdos361
