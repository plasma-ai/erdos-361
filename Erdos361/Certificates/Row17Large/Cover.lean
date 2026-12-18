module

public import Erdos361.Certificates.Row17Large.Data
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Scalar comparisons for the large-minimum Row 17 interval -/

@[expose] public section

namespace Erdos361.Certificates.Row17Large

open RankHigh

/-- The affine score on the order-seven row above one third. -/
noncomputable def ramp (s : ℝ) : ℝ := (3 * s - 1 / 2) / 7

/-- The reciprocal, Lev and projection comparisons used in the large-minimum proof. -/
structure Gates (s : ℝ) : Prop where
  reciprocal : 1 / 12 ≤ ramp s
  span : s - 1 / 8 ≤ 3 * ramp s
  levFourLeft : 4 * s - 6 * ramp s ≤ 1
  levFourRight : 1 ≤ 1 / 2 + 6 * ramp s
  levEvenLeft : 4 * s - 8 * ramp s ≤ 1
  levThreeLeft : 3 * s - 3 * ramp s ≤ 1
  injective : s / 2 ≤ 1 / 2 - s + ramp s
  tripleBudget : 3 * s - 1 ≤ 1 / 2 - s + ramp s
  bounded : (2 * s - 1 / 2) / 3 ≤ ramp s

/-- All nine comparisons hold throughout the closed Row 17 cutoff interval. -/
theorem gates_of_mem {s : ℝ} (hlo : 13 / 36 ≤ s) (hhi : s ≤ 2 / 5) : Gates s := by
  have hg (i : Fin 9) : (data i).Holds s := by
    have hm : data i ∈ List.ofFn data := List.mem_ofFn.mpr ⟨i, rfl⟩
    exact Gate.check_sound (List.all_eq_true.mp data_ok _ hm)
      (by simpa [NQ.val, NQ.den] using hlo) (by simpa [NQ.val, NQ.den] using hhi)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := hg 0
    norm_num [data, Gate.Holds, NQ.val, NQ.den] at h
    unfold ramp
    linarith only [h]
  · have h := hg 1
    norm_num [data, Gate.Holds, NQ.val, NQ.den] at h
    unfold ramp
    linarith only [h]
  · have h := hg 2
    norm_num [data, Gate.Holds, NQ.val, NQ.den] at h
    unfold ramp
    linarith only [h]
  · have h := hg 3
    norm_num [data, Gate.Holds, NQ.val, NQ.den] at h
    unfold ramp
    linarith only [h]
  · have h := hg 4
    norm_num [data, Gate.Holds, NQ.val, NQ.den] at h
    unfold ramp
    linarith only [h]
  · have h := hg 5
    norm_num [data, Gate.Holds, NQ.val, NQ.den] at h
    unfold ramp
    linarith only [h]
  · have h := hg 6
    norm_num [data, Gate.Holds, NQ.val, NQ.den] at h
    unfold ramp
    linarith only [h]
  · have h := hg 7
    norm_num [data, Gate.Holds, NQ.val, NQ.den] at h
    unfold ramp
    linarith only [h]
  · have h := hg 8
    norm_num [data, Gate.Holds, NQ.val, NQ.den] at h
    unfold ramp
    linarith only [h]

end Erdos361.Certificates.Row17Large
