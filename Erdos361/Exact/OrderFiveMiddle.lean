module

public import Erdos361.Exact.RampMore
import all Erdos361.Exact.OrderFiveRank
import Erdos361.Exact.OrderFiveBigGap
import Erdos361.Exact.OrderFiveMiddleLarge
import Erdos361.Exact.OrderFiveSmallGap
import Mathlib.Tactic.Linarith

/-!
# The order-five conductor on (9/22, 7/16]

The ordinary strips cover a ≤ 2/25 when c ≤ 1/2 - a.
The rank bound covers a > 2/25 when c ≥ 1/2 - a.
The two gaps use separate estimates.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- Equality with the order-five ramp forces the conductor at the cutoff. -/
theorem order_five_middle {c : ℝ} (hl : 9 / 22 < c) (hu : c ≤ 7 / 16) :
    OrderFivePositive c := by
  intro U S P a hP hS _ hm
  rcases le_or_gt a (2 / 25) with h | h
  · rcases le_or_gt a (1 / 2 - c) with hg | hg
    · exact order_five_ordinary hP hS hl (by linarith) h (fun _ => hg) hm.ge
    · exact order_five_small_gap hP hS hu h hg hm
  rcases lt_or_ge a (1 / 2 - c) with hg | hg
  · exact order_five_big_gap hP hS hl.le hu h hg hm
  have hd := hS.mono fun _ h => h.1
  have ha := (order_five_middle_large hP hd hl hu hm).trans_eq hm
  by_contra h5
  have hc := order_five_pair_cap hP hd hl.le (by linarith) h ha.le hm.ge (by linarith) h5
  exact hm.not_lt (order_five_strict hP hl.le (by linarith) h.le ha
    (fun u v hu _ hv _ => hc u v hu hv))

end Erdos361.Reciprocal
