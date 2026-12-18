module

public import Erdos361.Certificates.T6Dense.Batch
import Erdos361.Certificates.T6Dense.Deep23_1Data0
import Erdos361.Certificates.T6Dense.Deep23_1Data1
import Erdos361.Certificates.T6Dense.Deep23_1Data2
import Mathlib.Tactic.NormNum

/-!
# The complete dense width bound of order 23 and target 1

Generated certificate data.
-/

@[expose] public section

namespace Erdos361.Certificates.T6Dense

open Dense

private def deep23_1_blocks : List SeedBlock := [
  deep23_1_0_block,
  deep23_1_1_block,
  deep23_1_2_block]

/-- Every admissible support of order 23 and target 1 pays the join objective. -/
theorem deep23_1_width {E : Finset ℕ} (hE : E ⊆ Finset.Ioo 0 23)
    (hadm : Admissible 23 1 E) {w : ℕ → ℝ} (hw : WidthsHold 23 1 E w) :
    ((E.card : ℝ) + 1) * (anchor : ℝ) ≤ 23 * (benchmark : ℝ) + ∑ r ∈ E, w r := by
  refine anchor_width_of_blocks (height := NQ.ofFrac 87 89)
    (by norm_num [conductor, NQ.val_ofFrac]) deep23_1_blocks
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    hE hadm (by simp [Exceptional]) hw
  intro c hc
  simp only [deep23_1_blocks, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact ⟨deep23_1_0_records, deep23_1_0_ok⟩
  · exact ⟨deep23_1_1_records, deep23_1_1_ok⟩
  · exact ⟨deep23_1_2_records, deep23_1_2_ok⟩

end Erdos361.Certificates.T6Dense
