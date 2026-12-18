module

public import Erdos361.Exact.TenSideSmallData
public import Erdos361.UpperBound.Rows.Row26.TripledRated
public import Erdos361.UpperBound.Rows.Row26.TripledEight
import all Erdos361.Exact.ThirteenJoinEight
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith

/-!
# Order eight on the order-thirteen ramp

Below eleven thirty-sixths the ordinary order-eight comparison
is strict. For the lower rates the zero-tail argument bounds the
mass even at the upper endpoint by less than three fifty-fifths.
-/

@[expose] public section

namespace Erdos361.Reciprocal

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s t u rate : ℝ}

theorem ten_side_small_eight_actual (D : TenSideSmallData U S P a s)
    (Q : Row20.ActualOrderEightPair U S u) (hb : a ≤ 1 / 25) (hu : u ≤ s) : False := by
  have h420 := D.hD.mono fun _ h => (by decide : 420 ∣ 4620).trans h
  have h := Row26.profile_le_of_orderEight Q D.hP h420 (D.hS.mono fun _ h => h.2) hb
    (by linarith only [D.hl]) (by linarith only [D.hu]) hu
  linarith only [h, D.hu, D.hm]

theorem ten_side_small_eight_rated (D : TenSideSmallData U S P a s)
    (Q : Row26.RatedTripledPair U S P a t u rate 8)
    (hrate : 71 / 200 ≤ rate) (ha : 0 < a) (hb : a ≤ 1 / 25) (hu : u ≤ s) : False := by
  have h420 := D.hD.mono fun _ h => (by decide : 420 ∣ 4620).trans h
  obtain ⟨ht, hX, hcard, hodd, hcomp⟩ := Q.eight_labels D.hP ha hrate h420
  have h := thirteen_eight_support D.hP (D.hS.mono fun _ h => h.2) hb rfl (hu.trans D.hu.le)
    Q.smaller Q.larger Q.rightLabels Q.right_zero hcard hodd hcomp Q.larger_limit
    (Q.labels.mono fun _ h => ⟨h.1, h.2.1.trans ht, h.2.2.1.trans hX, h.2.2.2⟩)
    Q.budget (Q.finite_excess.mono fun _ h =>
      (mul_le_mul_of_nonneg_right hrate (Nat.cast_nonneg _)).trans_lt h)
  linarith only [h, D.hl, D.hm, Shared.profile_monotone D.hP.toIsProfile D.hu.le]

end Erdos361.Reciprocal
