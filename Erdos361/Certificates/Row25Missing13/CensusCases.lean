module

public import Erdos361.Certificates.Row25Missing13.WidthCases
import Erdos361.Certificates.Row25Missing13.Census8_4
import Erdos361.Certificates.Row25Missing13.Census9_3
import Erdos361.Certificates.Row25Missing13.Census13_1
import Erdos361.Certificates.Row25Missing13.Census16_4
import Erdos361.Certificates.Row25Missing13.Census16_8
import Erdos361.Certificates.Row25Missing13.Census17_1
import Erdos361.Certificates.Row25Missing13.Census18_6
import Erdos361.Certificates.Row25Missing13.Census19_1
import Erdos361.Certificates.Row25Missing13.Census23_1
import Erdos361.Certificates.Row25Missing13.Census24_12
import Erdos361.Certificates.Row25Missing13.Census25_5
import Erdos361.Certificates.Row25Missing13.Census26_2
import Erdos361.Certificates.Row25Missing13.Census27_3
import Erdos361.Certificates.Row25Missing13.Census27_9
import Erdos361.Certificates.Row25Missing13.Census29_1
import Erdos361.Certificates.Row25Missing13.Census31_1
import Erdos361.Certificates.Row25Missing13.Census32_4
import Erdos361.Certificates.Row25Missing13.Census32_8
import Erdos361.Certificates.Row25Missing13.Census32_16
import Erdos361.Certificates.Row25Missing13.Census34_2
import Erdos361.Certificates.Row25Missing13.Census36_12
import Erdos361.Certificates.Row25Missing13.Census37_1
import Erdos361.Certificates.Row25Missing13.Census38_2
import Erdos361.Certificates.Row25Missing13.Census39_3
import Erdos361.Certificates.Row25Missing13.Census40_20
import Erdos361.Certificates.Row25Missing13.Census41_1
import Erdos361.Certificates.Row25Missing13.Census43_1
import Erdos361.Certificates.Row25Missing13.Census45_15
import Erdos361.Certificates.Row25Missing13.Census46_2
import Erdos361.Certificates.Row25Missing13.Census47_1
import Erdos361.Certificates.Row25Missing13.Census48_12
import Erdos361.Certificates.Row25Missing13.Census48_24
import Erdos361.Certificates.Row25Missing13.Census49_7
import Erdos361.Certificates.Row25Missing13.Census50_10
import Erdos361.Certificates.Row25Missing13.Census51_3
import Erdos361.Certificates.Row25Missing13.Census52_4
import Erdos361.Certificates.Row25Missing13.Census53_1
import Erdos361.Certificates.Row25Missing13.Census54_6
import Erdos361.Certificates.Row25Missing13.Census54_18
import Erdos361.Certificates.Row25Missing13.Census56_28
import Erdos361.Certificates.Row25Missing13.Census57_3
import Erdos361.Certificates.Row25Missing13.Census58_2
import Erdos361.Certificates.Row25Missing13.Census59_1
import Erdos361.Certificates.Row25Missing13.Census61_1
import Erdos361.Certificates.Row25Missing13.Census62_2
import Erdos361.Certificates.Row25Missing13.Census63_21

/-! # The normalized row-25 missing-thirteen census cases

Generated certificate data. -/

@[expose] public section

namespace Erdos361.Certificates.Row25Missing13

/-- The checked normalized pairs. -/
private theorem pairs_eq : CensusKernel.pairs = [
  (8, 4), (9, 3), (13, 1), (16, 4), (16, 8), (17, 1),
  (18, 6), (19, 1), (23, 1), (24, 12), (25, 5), (26, 2),
  (27, 3), (27, 9), (29, 1), (31, 1), (32, 4), (32, 8),
  (32, 16), (34, 2), (36, 12), (37, 1), (38, 2), (39, 3),
  (40, 20), (41, 1), (43, 1), (45, 15), (46, 2), (47, 1),
  (48, 12), (48, 24), (49, 7), (50, 10), (51, 3), (52, 4),
  (53, 1), (54, 6), (54, 18), (56, 28), (57, 3), (58, 2),
  (59, 1), (61, 1), (62, 2), (63, 21) ] := by
  decide +kernel

/-- Each admissible pair has a checked census with all of its width masks. -/
theorem censusCases_sound {e b : ℕ} (h : (e, b) ∈ CensusKernel.pairs) :
    ∃ levels : List (List Action), CensusKernel.check e b (widthMasks e b) levels = true := by
  rw [pairs_eq] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    | ⟨rfl, rfl⟩
  · exact ⟨census8_4, census8_4_ok⟩
  · exact ⟨census9_3, census9_3_ok⟩
  · exact ⟨census13_1, census13_1_ok⟩
  · exact ⟨census16_4, census16_4_ok⟩
  · exact ⟨census16_8, census16_8_ok⟩
  · exact ⟨census17_1, census17_1_ok⟩
  · exact ⟨census18_6, census18_6_ok⟩
  · exact ⟨census19_1, census19_1_ok⟩
  · exact ⟨census23_1, census23_1_ok⟩
  · exact ⟨census24_12, census24_12_ok⟩
  · exact ⟨census25_5, census25_5_ok⟩
  · exact ⟨census26_2, census26_2_ok⟩
  · exact ⟨census27_3, census27_3_ok⟩
  · exact ⟨census27_9, census27_9_ok⟩
  · exact ⟨census29_1, census29_1_ok⟩
  · exact ⟨census31_1, census31_1_ok⟩
  · exact ⟨census32_4, census32_4_ok⟩
  · exact ⟨census32_8, census32_8_ok⟩
  · exact ⟨census32_16, census32_16_ok⟩
  · exact ⟨census34_2, census34_2_ok⟩
  · exact ⟨census36_12, census36_12_ok⟩
  · exact ⟨census37_1, census37_1_ok⟩
  · exact ⟨census38_2, census38_2_ok⟩
  · exact ⟨census39_3, census39_3_ok⟩
  · exact ⟨census40_20, census40_20_ok⟩
  · exact ⟨census41_1, census41_1_ok⟩
  · exact ⟨census43_1, census43_1_ok⟩
  · exact ⟨census45_15, census45_15_ok⟩
  · exact ⟨census46_2, census46_2_ok⟩
  · exact ⟨census47_1, census47_1_ok⟩
  · exact ⟨census48_12, census48_12_ok⟩
  · exact ⟨census48_24, census48_24_ok⟩
  · exact ⟨census49_7, census49_7_ok⟩
  · exact ⟨census50_10, census50_10_ok⟩
  · exact ⟨census51_3, census51_3_ok⟩
  · exact ⟨census52_4, census52_4_ok⟩
  · exact ⟨census53_1, census53_1_ok⟩
  · exact ⟨census54_6, census54_6_ok⟩
  · exact ⟨census54_18, census54_18_ok⟩
  · exact ⟨census56_28, census56_28_ok⟩
  · exact ⟨census57_3, census57_3_ok⟩
  · exact ⟨census58_2, census58_2_ok⟩
  · exact ⟨census59_1, census59_1_ok⟩
  · exact ⟨census61_1, census61_1_ok⟩
  · exact ⟨census62_2, census62_2_ok⟩
  · exact ⟨census63_21, census63_21_ok⟩

end Erdos361.Certificates.Row25Missing13
