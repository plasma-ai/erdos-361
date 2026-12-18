module

public import Erdos361.Certificates.Row4Ranks.Classes
public import Erdos361.Certificates.Row4Ranks.LargeSound
import Erdos361.Certificates.Row4Ranks.LargeData
import Mathlib.Tactic.NormNum

/-! # The large-order rank envelope for all Row 4 classes -/

@[expose] public section

open MeasureTheory

namespace Erdos361.Certificates.Row4Ranks

private theorem rankClass_bounds {lo C : NQ} (hlC : (lo, C) ∈ rankClasses) :
    (lo.val : ℝ) ≤ 23 / 60 ∧ (C.val : ℝ) ≤ 1 ∧ (1 - (C.val : ℝ)) / 2 ≤ 23 / 60 := by
  simp only [rankClasses, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hlC
  rcases hlC with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals norm_num [NQ.val, NQ.den]

/-- Every rank class satisfies the large-order integral bound on the whole rank interval. -/
theorem largeEnvelope {lo C : NQ} (hlC : (lo, C) ∈ rankClasses) {z : ℝ}
    (hz : 0 ≤ z) (hz' : z ≤ 5 / 18) :
    (23 / 60 - (lo.val : ℝ)) / 1001 +
      (∫ t in (0 : ℝ)..z, (23 / 60 - classRankStep 1155 1001 1001 40 lo.val (1 - (C.val : ℝ)) t)) +
      (5 / 9 - 2 * z) * (23 / 60 - (1 - (C.val : ℝ)) / 2) ≤ 1 / 12 := by
  obtain ⟨hlo, hC, hp⟩ := rankClass_bounds hlC
  exact bandsOK_sound (rankBands_ok hlC) hlo hC hp hz hz'

end Erdos361.Certificates.Row4Ranks
