module

public import Erdos361.Certificates.T6Dense.Batch
import Erdos361.Certificates.T6Dense.Deep27_3Data0
import Erdos361.Certificates.T6Dense.Deep27_3Data1
import Erdos361.Certificates.T6Dense.Deep27_3Data2
import Erdos361.Certificates.T6Dense.Deep27_3Data3
import Erdos361.Certificates.T6Dense.Deep27_3Data4
import Erdos361.Certificates.T6Dense.Deep27_3Data5
import Erdos361.Certificates.T6Dense.Deep27_3Data6
import Mathlib.Tactic.NormNum

/-!
# The complete dense width bound of order 27 and target 3

Generated certificate data.
-/

@[expose] public section

namespace Erdos361.Certificates.T6Dense

open Dense

private def deep27_3_blocks : List SeedBlock := [
  deep27_3_0_block,
  deep27_3_1_block,
  deep27_3_2_block,
  deep27_3_3_block,
  deep27_3_4_block,
  deep27_3_5_block,
  deep27_3_6_block]

/-- Every admissible support of order 27 and target 3 pays the join objective. -/
theorem deep27_3_width {E : Finset ℕ} (hE : E ⊆ Finset.Ioo 0 27)
    (hadm : Admissible 27 3 E) {w : ℕ → ℝ} (hw : WidthsHold 27 3 E w) :
    ((E.card : ℝ) + 1) * (anchor : ℝ) ≤ 27 * (benchmark : ℝ) + ∑ r ∈ E, w r := by
  refine anchor_width_of_blocks (height := NQ.ofFrac 103 105)
    (by norm_num [conductor, NQ.val_ofFrac]) deep27_3_blocks
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    hE hadm (by simp [Exceptional]) hw
  intro c hc
  simp only [deep27_3_blocks, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨deep27_3_0_records, deep27_3_0_ok⟩
  · exact ⟨deep27_3_1_records, deep27_3_1_ok⟩
  · exact ⟨deep27_3_2_records, deep27_3_2_ok⟩
  · exact ⟨deep27_3_3_records, deep27_3_3_ok⟩
  · exact ⟨deep27_3_4_records, deep27_3_4_ok⟩
  · exact ⟨deep27_3_5_records, deep27_3_5_ok⟩
  · exact ⟨deep27_3_6_records, deep27_3_6_ok⟩

end Erdos361.Certificates.T6Dense
