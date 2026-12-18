module

public import Erdos361.Certificates.T6Dense.Batch
import Erdos361.Certificates.T6Dense.Deep26_2Data0
import Erdos361.Certificates.T6Dense.Deep26_2Data1
import Erdos361.Certificates.T6Dense.Deep26_2Data2
import Erdos361.Certificates.T6Dense.Deep26_2Data3
import Erdos361.Certificates.T6Dense.Deep26_2Data4
import Erdos361.Certificates.T6Dense.Deep26_2Data5
import Erdos361.Certificates.T6Dense.Deep26_2Data6
import Erdos361.Certificates.T6Dense.Deep26_2Data7
import Erdos361.Certificates.T6Dense.Deep26_2Data8
import Mathlib.Tactic.NormNum

/-!
# The complete dense width bound of order 26 and target 2

Generated certificate data.
-/

@[expose] public section

namespace Erdos361.Certificates.T6Dense

open Dense

private def deep26_2_blocks : List SeedBlock := [
  deep26_2_0_block,
  deep26_2_1_block,
  deep26_2_2_block,
  deep26_2_3_block,
  deep26_2_4_block,
  deep26_2_5_block,
  deep26_2_6_block,
  deep26_2_7_block,
  deep26_2_8_block]

/-- Every admissible support of order 26 and target 2 pays the join objective. -/
theorem deep26_2_width {E : Finset ℕ} (hE : E ⊆ Finset.Ioo 0 26)
    (hadm : Admissible 26 2 E) {w : ℕ → ℝ} (hw : WidthsHold 26 2 E w) :
    ((E.card : ℝ) + 1) * (anchor : ℝ) ≤ 26 * (benchmark : ℝ) + ∑ r ∈ E, w r := by
  refine anchor_width_of_blocks (height := NQ.ofFrac 99 101)
    (by norm_num [conductor, NQ.val_ofFrac]) deep26_2_blocks
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    hE hadm (by simp [Exceptional]) hw
  intro c hc
  simp only [deep26_2_blocks, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨deep26_2_0_records, deep26_2_0_ok⟩
  · exact ⟨deep26_2_1_records, deep26_2_1_ok⟩
  · exact ⟨deep26_2_2_records, deep26_2_2_ok⟩
  · exact ⟨deep26_2_3_records, deep26_2_3_ok⟩
  · exact ⟨deep26_2_4_records, deep26_2_4_ok⟩
  · exact ⟨deep26_2_5_records, deep26_2_5_ok⟩
  · exact ⟨deep26_2_6_records, deep26_2_6_ok⟩
  · exact ⟨deep26_2_7_records, deep26_2_7_ok⟩
  · exact ⟨deep26_2_8_records, deep26_2_8_ok⟩

end Erdos361.Certificates.T6Dense
