module

public import Erdos361.Certificates.T6Dense.Batch
import Erdos361.Certificates.T6Dense.Deep29_1Data0
import Erdos361.Certificates.T6Dense.Deep29_1Data1
import Erdos361.Certificates.T6Dense.Deep29_1Data2
import Erdos361.Certificates.T6Dense.Deep29_1Data3
import Erdos361.Certificates.T6Dense.Deep29_1Data4
import Erdos361.Certificates.T6Dense.Deep29_1Data5
import Erdos361.Certificates.T6Dense.Deep29_1Data6
import Erdos361.Certificates.T6Dense.Deep29_1Data7
import Erdos361.Certificates.T6Dense.Deep29_1Data8
import Erdos361.Certificates.T6Dense.Deep29_1Data9
import Erdos361.Certificates.T6Dense.Deep29_1Data10
import Erdos361.Certificates.T6Dense.Deep29_1Data11
import Erdos361.Certificates.T6Dense.Deep29_1Data12
import Erdos361.Certificates.T6Dense.Deep29_1Data13
import Erdos361.Certificates.T6Dense.Deep29_1Data14
import Erdos361.Certificates.T6Dense.Deep29_1Data15
import Erdos361.Certificates.T6Dense.Deep29_1Data16
import Erdos361.Certificates.T6Dense.Deep29_1Data17
import Erdos361.Certificates.T6Dense.Deep29_1Data18
import Erdos361.Certificates.T6Dense.Deep29_1Data19
import Erdos361.Certificates.T6Dense.Deep29_1Data20
import Erdos361.Certificates.T6Dense.Deep29_1Data21
import Erdos361.Certificates.T6Dense.Deep29_1Data22
import Erdos361.Certificates.T6Dense.Deep29_1Data23
import Erdos361.Certificates.T6Dense.Deep29_1Data24
import Erdos361.Certificates.T6Dense.Deep29_1Data25
import Erdos361.Certificates.T6Dense.Deep29_1Data26
import Erdos361.Certificates.T6Dense.Deep29_1Data27
import Mathlib.Tactic.NormNum

/-!
# The complete dense width bound of order 29 and target 1

Generated certificate data.
-/

@[expose] public section

namespace Erdos361.Certificates.T6Dense

open Dense

private def deep29_1_blocks : List SeedBlock := [
  deep29_1_0_block,
  deep29_1_1_block,
  deep29_1_2_block,
  deep29_1_3_block,
  deep29_1_4_block,
  deep29_1_5_block,
  deep29_1_6_block,
  deep29_1_7_block,
  deep29_1_8_block,
  deep29_1_9_block,
  deep29_1_10_block,
  deep29_1_11_block,
  deep29_1_12_block,
  deep29_1_13_block,
  deep29_1_14_block,
  deep29_1_15_block,
  deep29_1_16_block,
  deep29_1_17_block,
  deep29_1_18_block,
  deep29_1_19_block,
  deep29_1_20_block,
  deep29_1_21_block,
  deep29_1_22_block,
  deep29_1_23_block,
  deep29_1_24_block,
  deep29_1_25_block,
  deep29_1_26_block,
  deep29_1_27_block]

/-- Every admissible support of order 29 and target 1 pays the join objective. -/
theorem deep29_1_width {E : Finset ℕ} (hE : E ⊆ Finset.Ioo 0 29)
    (hadm : Admissible 29 1 E) {w : ℕ → ℝ} (hw : WidthsHold 29 1 E w) :
    ((E.card : ℝ) + 1) * (anchor : ℝ) ≤ 29 * (benchmark : ℝ) + ∑ r ∈ E, w r := by
  refine anchor_width_of_blocks (height := NQ.ofFrac 111 113)
    (by norm_num [conductor, NQ.val_ofFrac]) deep29_1_blocks
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
    hE hadm (by simp [Exceptional]) hw
  intro c hc
  simp only [deep29_1_blocks, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨deep29_1_0_records, deep29_1_0_ok⟩
  · exact ⟨deep29_1_1_records, deep29_1_1_ok⟩
  · exact ⟨deep29_1_2_records, deep29_1_2_ok⟩
  · exact ⟨deep29_1_3_records, deep29_1_3_ok⟩
  · exact ⟨deep29_1_4_records, deep29_1_4_ok⟩
  · exact ⟨deep29_1_5_records, deep29_1_5_ok⟩
  · exact ⟨deep29_1_6_records, deep29_1_6_ok⟩
  · exact ⟨deep29_1_7_records, deep29_1_7_ok⟩
  · exact ⟨deep29_1_8_records, deep29_1_8_ok⟩
  · exact ⟨deep29_1_9_records, deep29_1_9_ok⟩
  · exact ⟨deep29_1_10_records, deep29_1_10_ok⟩
  · exact ⟨deep29_1_11_records, deep29_1_11_ok⟩
  · exact ⟨deep29_1_12_records, deep29_1_12_ok⟩
  · exact ⟨deep29_1_13_records, deep29_1_13_ok⟩
  · exact ⟨deep29_1_14_records, deep29_1_14_ok⟩
  · exact ⟨deep29_1_15_records, deep29_1_15_ok⟩
  · exact ⟨deep29_1_16_records, deep29_1_16_ok⟩
  · exact ⟨deep29_1_17_records, deep29_1_17_ok⟩
  · exact ⟨deep29_1_18_records, deep29_1_18_ok⟩
  · exact ⟨deep29_1_19_records, deep29_1_19_ok⟩
  · exact ⟨deep29_1_20_records, deep29_1_20_ok⟩
  · exact ⟨deep29_1_21_records, deep29_1_21_ok⟩
  · exact ⟨deep29_1_22_records, deep29_1_22_ok⟩
  · exact ⟨deep29_1_23_records, deep29_1_23_ok⟩
  · exact ⟨deep29_1_24_records, deep29_1_24_ok⟩
  · exact ⟨deep29_1_25_records, deep29_1_25_ok⟩
  · exact ⟨deep29_1_26_records, deep29_1_26_ok⟩
  · exact ⟨deep29_1_27_records, deep29_1_27_ok⟩

end Erdos361.Certificates.T6Dense
