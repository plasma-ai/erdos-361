module

public import Erdos361.Exact.ElevenRampCost

/-!
# The gain on the ramp modulo eleven

Each inequality uses a partition of ten. The digits in its name
give the parts, including the two free summands.
-/

@[expose] public section

namespace Erdos361.Reciprocal

/-- The available partitions change at one and two boundary terms. -/
theorem eleven_gain_three {e : ℕ → ℤ} (hf : ElevenFeasible 3 e) (he : 0 ≤ e 3) :
    e 1 + e 2 + e 3 ≤ 4 := by
  by_cases h₁ : 1 ≤ e 3
  · have h12223 := hf 1 2 [2, 2, 3] (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) h₁
    simp +decide [elevenCost] at h12223
    by_cases h₂ : 2 ≤ e 3
    · have h11233 := hf 1 2 [1, 3, 3] (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) h₂
      simp +decide [elevenCost] at h11233
      omega
    · have h111223 := hf 1 2 [1, 1, 2, 3] (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) h₁
      simp +decide [elevenCost] at h111223
      omega
  · have h112222 := hf 1 2 [1, 2, 2, 2] (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) he
    have h1111222 := hf 1 2 [1, 1, 1, 2, 2] (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) he
    simp +decide [elevenCost] at h112222 h1111222
    omega

/-- When class seven is occupied, the H missing multiples allow
an extra H in the bound from the partition 3+7. -/
theorem eleven_gain_seven {e : ℕ → ℤ} {H : ℕ} (hf : ElevenFeasible 7 e)
    (he : 0 ≤ e 7) (h37 : 1 ≤ e 7 → e 3 + e 7 ≤ 1 + (H : ℤ)) :
    e 1 + e 2 + e 3 + e 4 + e 5 + e 6 + e 7 - H ≤ 4 := by
  have h235 := hf 2 3 [5] (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) he
  have h46 := hf 4 6 [] (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) he
  simp +decide [elevenCost] at h235 h46
  by_cases h₁ : 1 ≤ e 7
  · have h1135 := hf 1 3 [1, 5] (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) he
    have h55 := hf 5 5 [] (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) he
    have h127 := hf 1 2 [7] (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) h₁
    simp +decide [elevenCost] at h1135 h55 h127
    specialize h37 h₁
    omega
  · have h1333 := hf 1 3 [3, 3] (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) he
    have h145 := hf 1 4 [5] (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) he
    have h1126 := hf 1 2 [1, 6] (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) he
    simp +decide [elevenCost] at h1333 h145 h1126
    omega

end Erdos361.Reciprocal
