module

public import Erdos361.Certificates.T6Dense.Batch
import Erdos361.Certificates.T6Dense.Deep24_12Data0
import Erdos361.Certificates.T6Dense.Deep24_12Data1
import Erdos361.Certificates.T6Dense.Deep24_12Data2
import Erdos361.Certificates.T6Dense.Deep24_12Data3
import Mathlib.Tactic.NormNum

/-!
# The complete dense width bound of order 24 and target 12

Generated certificate data.
-/

@[expose] public section

namespace Erdos361.Certificates.T6Dense

open Dense

private def deep24_12_blocks : List SeedBlock := [
  deep24_12_0_block,
  deep24_12_1_block,
  deep24_12_2_block,
  deep24_12_3_block]

/-- Every admissible support of order 24 and target 12 pays the join objective. -/
theorem deep24_12_width {E : Finset ℕ} (hE : E ⊆ Finset.Ioo 0 24)
    (hadm : Admissible 24 12 E) {w : ℕ → ℝ} (hw : WidthsHold 24 12 E w) :
    ((E.card : ℝ) + 1) * (anchor : ℝ) ≤ 24 * (benchmark : ℝ) + ∑ r ∈ E, w r := by
  refine anchor_width_of_blocks (height := NQ.ofFrac 91 93)
    (by norm_num [conductor, NQ.val_ofFrac]) deep24_12_blocks
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    hE hadm (by simp [Exceptional]) hw
  intro c hc
  simp only [deep24_12_blocks, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl
  · exact ⟨deep24_12_0_records, deep24_12_0_ok⟩
  · exact ⟨deep24_12_1_records, deep24_12_1_ok⟩
  · exact ⟨deep24_12_2_records, deep24_12_2_ok⟩
  · exact ⟨deep24_12_3_records, deep24_12_3_ok⟩

end Erdos361.Certificates.T6Dense
