module

public import Erdos361.Certificates.T1Conductor.Order7Part0
public import Erdos361.Certificates.T1Conductor.Order9Part0
public import Erdos361.Certificates.T1Conductor.Order11Part0
public import Erdos361.Certificates.T1Conductor.Order13Part0
public import Erdos361.Certificates.T1Conductor.Order13Part1
public import Erdos361.Certificates.T1Conductor.Order13Part2
public import Erdos361.Certificates.T1Conductor.Order13Part3
public import Erdos361.Certificates.T1Conductor.Order13Part4
public import Erdos361.Certificates.T1Conductor.Order13Part5
import Mathlib.Tactic.IntervalCases

/-! # Checked conductor tables by quotient and support size -/

@[expose] public section

namespace Erdos361.Certificates.T1Conductor

/-- Every support size at order 7 has a checked table. -/
theorem order7_checked (k : ℕ) (hk : k ≤ (labels 7 1).length) :
    ∃ entries, levelOK 7 1 k gates7 entries = true := by
  change k ≤ 5 at hk
  interval_cases k
  · exact ⟨order7Level0, order7Level0_ok⟩
  · exact ⟨order7Level1, order7Level1_ok⟩
  · exact ⟨order7Level2, order7Level2_ok⟩
  · exact ⟨order7Level3, order7Level3_ok⟩
  · exact ⟨order7Level4, order7Level4_ok⟩
  · exact ⟨order7Level5, order7Level5_ok⟩

/-- Every support size at order 9 has a checked table. -/
theorem order9_checked (k : ℕ) (hk : k ≤ (labels 9 3).length) :
    ∃ entries, levelOK 9 3 k gates9 entries = true := by
  change k ≤ 7 at hk
  interval_cases k
  · exact ⟨order9Level0, order9Level0_ok⟩
  · exact ⟨order9Level1, order9Level1_ok⟩
  · exact ⟨order9Level2, order9Level2_ok⟩
  · exact ⟨order9Level3, order9Level3_ok⟩
  · exact ⟨order9Level4, order9Level4_ok⟩
  · exact ⟨order9Level5, order9Level5_ok⟩
  · exact ⟨order9Level6, order9Level6_ok⟩
  · exact ⟨order9Level7, order9Level7_ok⟩

/-- Every support size at order 11 has a checked table. -/
theorem order11_checked (k : ℕ) (hk : k ≤ (labels 11 1).length) :
    ∃ entries, levelOK 11 1 k gates11 entries = true := by
  change k ≤ 9 at hk
  interval_cases k
  · exact ⟨order11Level0, order11Level0_ok⟩
  · exact ⟨order11Level1, order11Level1_ok⟩
  · exact ⟨order11Level2, order11Level2_ok⟩
  · exact ⟨order11Level3, order11Level3_ok⟩
  · exact ⟨order11Level4, order11Level4_ok⟩
  · exact ⟨order11Level5, order11Level5_ok⟩
  · exact ⟨order11Level6, order11Level6_ok⟩
  · exact ⟨order11Level7, order11Level7_ok⟩
  · exact ⟨order11Level8, order11Level8_ok⟩
  · exact ⟨order11Level9, order11Level9_ok⟩

/-- Every support size at order 13 has a checked table. -/
theorem order13_checked (k : ℕ) (hk : k ≤ (labels 13 1).length) :
    ∃ entries, levelOK 13 1 k gates13 entries = true := by
  change k ≤ 11 at hk
  interval_cases k
  · exact ⟨order13Level0, order13Level0_ok⟩
  · exact ⟨order13Level1, order13Level1_ok⟩
  · exact ⟨order13Level2, order13Level2_ok⟩
  · exact ⟨order13Level3, order13Level3_ok⟩
  · exact ⟨order13Level4, order13Level4_ok⟩
  · exact ⟨order13Level5, order13Level5_ok⟩
  · exact ⟨order13Level6, order13Level6_ok⟩
  · exact ⟨order13Level7, order13Level7_ok⟩
  · exact ⟨order13Level8, order13Level8_ok⟩
  · exact ⟨order13Level9, order13Level9_ok⟩
  · exact ⟨order13Level10, order13Level10_ok⟩
  · exact ⟨order13Level11, order13Level11_ok⟩

end Erdos361.Certificates.T1Conductor
