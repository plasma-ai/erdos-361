module

public import Erdos361.Certificates.T6Dense.Batch
import Erdos361.Certificates.T6Dense.Deep25_5Data0
import Erdos361.Certificates.T6Dense.Deep25_5Data1
import Erdos361.Certificates.T6Dense.Deep25_5Data2
import Erdos361.Certificates.T6Dense.Deep25_5Data3
import Erdos361.Certificates.T6Dense.Deep25_5Data4
import Erdos361.Certificates.T6Dense.Deep25_5Data5
import Mathlib.Tactic.NormNum

/-!
# The complete dense width bound of order 25 and target 5

Generated certificate data.
-/

@[expose] public section

namespace Erdos361.Certificates.T6Dense

open Dense

private def deep25_5_blocks : List SeedBlock := [
  deep25_5_0_block,
  deep25_5_1_block,
  deep25_5_2_block,
  deep25_5_3_block,
  deep25_5_4_block,
  deep25_5_5_block]

/-- Every admissible support of order 25 and target 5 pays the join objective. -/
theorem deep25_5_width {E : Finset ℕ} (hE : E ⊆ Finset.Ioo 0 25)
    (hadm : Admissible 25 5 E) {w : ℕ → ℝ} (hw : WidthsHold 25 5 E w) :
    ((E.card : ℝ) + 1) * (anchor : ℝ) ≤ 25 * (benchmark : ℝ) + ∑ r ∈ E, w r := by
  refine anchor_width_of_blocks (height := NQ.ofFrac 95 97)
    (by norm_num [conductor, NQ.val_ofFrac]) deep25_5_blocks
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    hE hadm (by simp [Exceptional]) hw
  intro c hc
  simp only [deep25_5_blocks, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨deep25_5_0_records, deep25_5_0_ok⟩
  · exact ⟨deep25_5_1_records, deep25_5_1_ok⟩
  · exact ⟨deep25_5_2_records, deep25_5_2_ok⟩
  · exact ⟨deep25_5_3_records, deep25_5_3_ok⟩
  · exact ⟨deep25_5_4_records, deep25_5_4_ok⟩
  · exact ⟨deep25_5_5_records, deep25_5_5_ok⟩

end Erdos361.Certificates.T6Dense
