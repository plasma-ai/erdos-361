module

public import Erdos361.Exact.ThirteenJoinData
import Erdos361.Exact.ThirteenJoinDual
import Erdos361.Exact.ThirteenJoinRated
import Erdos361.Exact.ThirteenJoinRectanglesPower
import Erdos361.Exact.ThirteenJoinRectanglesRows
import Erdos361.Exact.ThirteenJoinTripled
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Closing both rectangle bands at eleven thirty-sixths -/

@[expose] public section

namespace Erdos361.Reciprocal

theorem thirteen_join_rectangles {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (D : ThirteenJoinData U S P a)
    (ha : 133 / 5720 ≤ a) (hb : a ≤ 1 / 25) (hp : WindowPairCapUpTo P a (11 / 36)) :
    False := by
  rcases le_total a (7 / 250) with h | h
  · have ht (u v : ℝ) (hu : 0 ≤ u) (hus : u ≤ 11 / 36) (hv : 0 ≤ v) (hvs : v ≤ 11 / 36)
        (hbudget : 3 * (u + v) ≤ 1 + a) : windowMass P a u + windowMass P a v ≤ 48 / 133 * a :=
      thirteen_join_tripled_shifted D (by linarith) h hu hus hv hvs hbudget
    refine thirteen_join_rectangle_lower D ha h
      (Row26.shiftedAllocation_of_gate D.hP (by norm_num) D.ha (by linarith) ht) ?_
    intro B kind r hsl hsr hal har hreach hok
    exact Row26.rectangle_base_row_of_gates D.hP D.hS (by norm_num) le_rfl ha hp ht
      (fun _ ha₀ => thirteen_rectangle_eight D.hP D.hS ha₀ hb D.hR')
      hsl hsr hal har hreach hok
  · have hg : ThirteenRatedGate P a (11 / 36) := by
      intro g t u
      exact thirteen_join_rated (g := g) D h hb
    refine thirteen_join_rectangle_upper D h hb
      (thirteen_rectangle_shifted D.hP (by norm_num) le_rfl h hb hg) ?_
    intro B kind r hsl hsr hal har hreach hok
    exact thirteen_rectangle_row D.hP D.hS (by norm_num) le_rfl h hb hp hg D.hR'
      hsl hsr hal har hreach hok

end Erdos361.Reciprocal
