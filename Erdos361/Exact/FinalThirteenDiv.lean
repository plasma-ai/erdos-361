module

public import Erdos361.UpperBound.General.Labels
import Erdos361.UpperBound.Rows.T7.DenseZero
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # The order-thirteen alternative excludes multiples of thirteen -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Shared

/-- A full zero class gives a tail below the target, which the submonoid omits. -/
theorem final_thirteen_not_dvd {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (hP : StandingProfile U S P a) {μ lam : ZMod 13 → ℝ}
    (hL : LabelProfile U S (37 / 84) 13 μ lam) (he : μ 0 = 37 / 84) :
    ∀ᶠ n in U, ¬ 13 ∣ n := by
  have ha : 0 ≤ a := ge_of_tendsto' hP.scale fun _ => by positivity
  have hp := labelPacking (by decide) hP (by norm_num) hL (show 0 < μ 0 by linarith)
  have ht : LabelTail U S 13 0 (1 / 2) := by
    by_contra h
    have hb := T7.labelMass_zero_le hP (by decide) (by norm_num)
      (by linarith [hp.1, hp.2]) hL h
    exact (hb.trans_lt (max_lt (by linarith) (by linarith))).false
  filter_upwards [hP.omits, ht (1 / 2) (by norm_num)] with n hn htail
  intro hd
  exact hn (htail n ((ZMod.natCast_eq_zero_iff _ _).mpr hd) (by norm_num))

end Erdos361.Reciprocal
