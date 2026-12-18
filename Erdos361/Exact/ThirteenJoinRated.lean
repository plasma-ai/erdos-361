module

public import Erdos361.UpperBound.Rows.Row26.TripledRated
public import Erdos361.Exact.ThirteenJoinData
import Erdos361.Exact.ThirteenJoinEight
import all Erdos361.Exact.TenSideSmallRated
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Rated window bounds at eleven thirty-sixths -/

@[expose] public section

namespace Erdos361.Reciprocal

open Row26

/-- A strict violation of any of the four rates would leave the total
profile strictly below its prescribed mass at the endpoint. -/
theorem thirteen_join_rated {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {a t u : ℝ} {g : TripledStrength} (D : ThirteenJoinData U S P a)
    (ha : 7 / 250 ≤ a) (hb : a ≤ 1 / 25) (ht : 0 ≤ t) (htu : t ≤ u)
    (hus : u ≤ 11 / 36) (hbud : 3 * (t + u) ≤ 1 + a)
    (hshort : g = .full ∨ t ≤ (1 + (g.width : ℝ)) * a) :
    windowMass P a t + windowMass P a u ≤ (g.rate : ℝ) * a := by
  have hmass : P (11 / 36) = bound (11 / 36) := by rw [D.hm]; norm_num [bound]
  refine rated_pair_le D.hP D.hS (by norm_num) le_rfl hmass ha hb ht htu hbud hshort ?_
  intro Q hrate hpos
  linarith only [D.hm, thirteen_join_eight_rated Q D.hP D.hS hrate hpos hb hus]

end Erdos361.Reciprocal
