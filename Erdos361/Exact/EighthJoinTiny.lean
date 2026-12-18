module

public import Erdos361.Exact.EighthJoinData
import Erdos361.Exact.EighthJoinLev
import Erdos361.Exact.EighthJoinTinyCells
import Erdos361.Exact.EighthJoinTinyEnds
import Erdos361.Exact.EighthJoinTinyPair
import Erdos361.UpperBound.Anchors.A2.Windows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The minimum is at least one twenty-fourth outside the three zero-class tails -/

@[expose] public section

namespace Erdos361.Reciprocal

open Certificates Certificates.T7Windows

/-- Adjacent periods cover scale zero and its neighborhood. The checked
window cells and the fifteenfold projection cover the rest. -/
theorem eighth_join_tiny {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} (D : EighthJoinData U S P a) (ha : a < 1 / 24)
    (hf : EighthJoinFree U S) : False := by
  rcases le_total a (1 / 285) with hlo | hlo
  · exact eighth_join_tiny_zero D hf hlo fun y Y u v hy =>
      eighth_join_tiny_adjacent D hf y Y hy u v
  have ha₀ : 0 < a := by linarith
  have hy := leastPositive_actualPeriod D.hP ha₀
  have heq : a = 19 / 480 := by
    refine eighth_join_tiny_cells (by linarith) ha.le fun c => ⟨A2.cellMasses P a c, ?_⟩
    rw [← D.hm]
    refine A2.admissible_cellMasses_of_bounds D.hP ha₀ (fun _ ht => eighth_join_lev D hf ht)
      ?_ (eighth_join_tiny_pair D hf) c
    intro u v hu hv hb
    have h := eighth_join_tiny_half_word D hf _ a hy (by linarith) u v hu hv hb
    linarith
  subst a
  refine eighth_join_tiny_exception D fun u v hu hv huv => ?_
  apply eighth_join_tiny_pair D hf _ _ hy 7 u v hu hv (by linarith) (by decide)
  · norm_num [capScale, T7Windows.Kernel.capCell, NQ.val, NQ.den]
  · norm_num [capCeiling, T7Windows.Kernel.capCell, NQ.val, NQ.den]
    linarith

end Erdos361.Reciprocal
