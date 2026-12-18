module

public import Mathlib.Basic.Real.Basic
import Erdos361.Certificates.SmallMinimum.Data
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The small-minimum saving on upper cutoffs -/

@[expose] public section

namespace Erdos361.Certificates.SmallMinimum

/-- The reverse-window estimate saves at least `4 / 5775` throughout the cutoff cell. -/
theorem saving_of_mem {c : ℝ} (hl : 9 / 22 ≤ c) (hh : c ≤ 17 / 36) :
    3*c/11 + (2/77)*((c-1/3)/2+1/100) + 1/7700 + 4/5775 ≤ (2*c-1/4)/5 := by
  have h := RankHigh.Gate.check_sound savingGate_ok (c := c)
    (by norm_num [NQ.val, NQ.den]; exact hl) (by norm_num [NQ.val, NQ.den]; exact hh)
  norm_num [savingGate, RankHigh.Gate.Holds, NQ.val, NQ.den] at h
  linarith only [h]

end Erdos361.Certificates.SmallMinimum
