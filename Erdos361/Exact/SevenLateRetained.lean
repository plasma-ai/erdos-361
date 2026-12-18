module

public import Erdos361.Exact.ThirdJoinData
import Erdos361.Exact.SevenRangeRetainedOrders
import Erdos361.Exact.SevenRangeRetainedSeven
import Erdos361.UpperBound.Rows.Row16.FloorRetainedConductor
import Mathlib.Tactic.Linarith

/-! # The retained-prefix bound on the final order-seven interval -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Row16

/-- Even at the left endpoint of the cutoff range the retained mass
needed to pay the quarter charge exceeds both conductor allowances. -/
private theorem seven_late_retained_gap {A s : ℝ}
    (hs : 256 / 825 ≤ s) (hl : 69 / 1000 ≤ A) (hu : A ≤ 1 / 5) :
    max (g15PrefixCap A) (A / 16) < (2 * s - 1 / 6) / 7 - (s - A) / 4 := by
  have hden : 1 + 19 / 20 * A ≤ 1 + A - A ^ 2 / 4 := by
    nlinarith only [mul_nonneg (show 0 ≤ A by linarith) (sub_nonneg.mpr hu)]
  let z := (2 * (256 / 825) - 1 / 6) / 7 - (256 / 825 - A) / 4
  have hz : 0 ≤ z := by unfold z; linarith
  have hpoly : A ^ 2 < z * (1 + 19 / 20 * A) := by
    unfold z
    nlinarith only [hl, mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]
  apply max_lt _ (by linarith)
  refine lt_of_lt_of_le (b := z) ?_ (by unfold z; linarith)
  exact (div_lt_iff₀ (by linarith : 0 < 1 + A - A ^ 2 / 4)).mpr
    (hpoly.trans_le (mul_le_mul_of_nonneg_left hden hz))

/-- An excessive retained prefix forces a conductor of order seven
through fourteen. Each order would lower the total mass strictly
below the order-seven value. -/
theorem seven_late_retained {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s A : ℝ} (D : SevenLateData U S P a s)
    (hl : 69 / 1000 ≤ A) (hu : A ≤ 1 / 5) :
    P A < (2 * s - 1 / 6) / 7 - (s - A) / 4 := by
  by_contra! h
  have h60 := D.hS.mono fun _ hn => hn.1
  have hs : 8 / 27 ≤ s := by linarith [D.hl]
  obtain ⟨d, hd, ht⟩ := floor_retained_conductor D.hP h60 (by linarith) hu
    ((seven_late_retained_gap D.hl hl hu).trans_le h)
  apply D.hm.not_lt
  by_cases hd7 : d = 7
  · subst d
    exact seven_range_retained_seven D.hP D.ha hs D.hu D.h7
      (by simpa [floorRetainedHeight] using ht)
  rw [floorRetainedHeight, ite_eq_right hd7] at ht
  rcases seven_range_retained_orders D.hP h60 hs D.hu (hd.resolve_left hd7) ht with
    hlt | ⟨_, ht7⟩
  · exact hlt
  exact seven_range_retained_seven D.hP D.ha hs D.hu D.h7 ht7

end Erdos361.Reciprocal
