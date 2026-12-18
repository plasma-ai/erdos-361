module

public import Erdos361.Certificates.Row17Dense.Sound
import Erdos361.Certificates.Row17Dense.Data7_1_0
import Erdos361.Certificates.Row17Dense.Data8_4_0
import Erdos361.Certificates.Row17Dense.Data9_3_0
import Erdos361.Certificates.Row17Dense.Data11_1_0
import Erdos361.Certificates.Row17Dense.Data13_1_0
import Erdos361.Certificates.Row17Dense.Data14_2_0
import Erdos361.Certificates.Row17Dense.Data16_4_0
import Erdos361.Certificates.Row17Dense.Data16_8_0
import Erdos361.Certificates.Row17Dense.Data17_1_0
import Erdos361.Certificates.Row17Dense.Data17_1_1
import Erdos361.Certificates.Row17Dense.Data17_1_2
import Erdos361.Certificates.Row17Dense.Data17_1_3
import Erdos361.Certificates.Row17Dense.Data18_6_0
import Erdos361.Certificates.Row17Dense.Data18_6_1
import Erdos361.Certificates.Row17Dense.Data18_6_2
import Erdos361.Certificates.Row17Dense.Data18_6_3
import Erdos361.Certificates.Row17Dense.Data19_1_0
import Erdos361.Certificates.Row17Dense.Data19_1_1
import Erdos361.Certificates.Row17Dense.Data19_1_2
import Erdos361.Certificates.Row17Dense.Data19_1_3
import Erdos361.Certificates.Row17Dense.Data19_1_4
import Erdos361.Certificates.Row17Dense.Data19_1_5
import Mathlib.Tactic.IntervalCases

/-! # Generated exact dense-prefix certificate -/

@[expose] public section

namespace Erdos361.Certificates.Row17Dense

open Kernel

/-- Every level at order 7, target 1, has a checked cap. -/
theorem covers7_1 (k : ℕ) : Covers 7 1 (level 7 1 k) := by
  by_cases h : k ≤ 2
  · interval_cases k
    · exact cover7_1_0
    · exact cover7_1_1
    · exact cover7_1_2
  · rw [level_eq_nil_of_ge end7_1 (by omega)]
    simp [Covers]

/-- Every level at order 8, target 4, has a checked cap. -/
theorem covers8_4 (k : ℕ) : Covers 8 4 (level 8 4 k) := by
  by_cases h : k ≤ 2
  · interval_cases k
    · exact cover8_4_0
    · exact cover8_4_1
    · exact cover8_4_2
  · rw [level_eq_nil_of_ge end8_4 (by omega)]
    simp [Covers]

/-- Every level at order 9, target 3, has a checked cap. -/
theorem covers9_3 (k : ℕ) : Covers 9 3 (level 9 3 k) := by
  by_cases h : k ≤ 3
  · interval_cases k
    · exact cover9_3_0
    · exact cover9_3_1
    · exact cover9_3_2
    · exact cover9_3_3
  · rw [level_eq_nil_of_ge end9_3 (by omega)]
    simp [Covers]

/-- Every level at order 11, target 1, has a checked cap. -/
theorem covers11_1 (k : ℕ) : Covers 11 1 (level 11 1 k) := by
  by_cases h : k ≤ 4
  · interval_cases k
    · exact cover11_1_0
    · exact cover11_1_1
    · exact cover11_1_2
    · exact cover11_1_3
    · exact cover11_1_4
  · rw [level_eq_nil_of_ge end11_1 (by omega)]
    simp [Covers]

/-- Every level at order 13, target 1, has a checked cap. -/
theorem covers13_1 (k : ℕ) : Covers 13 1 (level 13 1 k) := by
  by_cases h : k ≤ 5
  · interval_cases k
    · exact cover13_1_0
    · exact cover13_1_1
    · exact cover13_1_2
    · exact cover13_1_3
    · exact cover13_1_4
    · exact cover13_1_5
  · rw [level_eq_nil_of_ge end13_1 (by omega)]
    simp [Covers]

/-- Every level at order 14, target 2, has a checked cap. -/
theorem covers14_2 (k : ℕ) : Covers 14 2 (level 14 2 k) := by
  by_cases h : k ≤ 5
  · interval_cases k
    · exact cover14_2_0
    · exact cover14_2_1
    · exact cover14_2_2
    · exact cover14_2_3
    · exact cover14_2_4
    · exact cover14_2_5
  · rw [level_eq_nil_of_ge end14_2 (by omega)]
    simp [Covers]

/-- Every level at order 16, target 4, has a checked cap. -/
theorem covers16_4 (k : ℕ) : Covers 16 4 (level 16 4 k) := by
  by_cases h : k ≤ 6
  · interval_cases k
    · exact cover16_4_0
    · exact cover16_4_1
    · exact cover16_4_2
    · exact cover16_4_3
    · exact cover16_4_4
    · exact cover16_4_5
    · exact cover16_4_6
  · rw [level_eq_nil_of_ge end16_4 (by omega)]
    simp [Covers]

/-- Every level at order 16, target 8, has a checked cap. -/
theorem covers16_8 (k : ℕ) : Covers 16 8 (level 16 8 k) := by
  by_cases h : k ≤ 6
  · interval_cases k
    · exact cover16_8_0
    · exact cover16_8_1
    · exact cover16_8_2
    · exact cover16_8_3
    · exact cover16_8_4
    · exact cover16_8_5
    · exact cover16_8_6
  · rw [level_eq_nil_of_ge end16_8 (by omega)]
    simp [Covers]

/-- Every level at order 17, target 1, has a checked cap. -/
theorem covers17_1 (k : ℕ) : Covers 17 1 (level 17 1 k) := by
  by_cases h : k ≤ 7
  · interval_cases k
    · exact cover17_1_0
    · exact cover17_1_1
    · exact cover17_1_2
    · exact cover17_1_3
    · exact cover17_1_4
    · exact cover17_1_5
    · exact cover17_1_6
    · exact cover17_1_7
  · rw [level_eq_nil_of_ge end17_1 (by omega)]
    simp [Covers]

/-- Every level at order 18, target 6, has a checked cap. -/
theorem covers18_6 (k : ℕ) : Covers 18 6 (level 18 6 k) := by
  by_cases h : k ≤ 7
  · interval_cases k
    · exact cover18_6_0
    · exact cover18_6_1
    · exact cover18_6_2
    · exact cover18_6_3
    · exact cover18_6_4
    · exact cover18_6_5
    · exact cover18_6_6
    · exact cover18_6_7
  · rw [level_eq_nil_of_ge end18_6 (by omega)]
    simp [Covers]

/-- Every level at order 19, target 1, has a checked cap. -/
theorem covers19_1 (k : ℕ) : Covers 19 1 (level 19 1 k) := by
  by_cases h : k ≤ 8
  · interval_cases k
    · exact cover19_1_0
    · exact cover19_1_1
    · exact cover19_1_2
    · exact cover19_1_3
    · exact cover19_1_4
    · exact cover19_1_5
    · exact cover19_1_6
    · exact cover19_1_7
    · exact cover19_1_8
  · rw [level_eq_nil_of_ge end19_1 (by omega)]
    simp [Covers]

end Erdos361.Certificates.Row17Dense
