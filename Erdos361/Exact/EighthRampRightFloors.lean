module

public import Erdos361.Exact.FinalSwitchFloors
import all Erdos361.Exact.FinalSwitchFloors
import Mathlib.Tactic.NormNum

/-! # Rounding at the right endpoint of the order-eleven ramp -/

@[expose] public section

namespace Erdos361.Reciprocal

/-- The four lower numerators make two complementary pairs. The
seven upper numerators make three pairs and one exact multiple.
Thus the truncated second band wins below and ties above. -/
theorem eighth_ramp_right_floors {n : ℕ} (hd : 420 ∣ n) (h11 : ¬ 11 ∣ n) :
    finalRampCount 11 3 (27 * n / 70) n + 3 = 3 * n / 35 + 1 ∧
    finalRampCount 11 6 (43 * n / 70) n + 4 = n / 5 + 1 := by
  obtain ⟨w, rfl⟩ := hd
  have hw : ¬ 11 ∣ w := fun h => h11 (dvd_mul_of_dvd_right h _)
  have pair := final_floor_pair (by decide : Nat.Prime 11) hw
  rw [show 27 * (420 * w) / 70 = 162 * w by omega,
    show 43 * (420 * w) / 70 = 258 * w by omega]
  norm_num [finalRampCount, Finset.sum_range_succ, show 420 * w / 10 = 42 * w by omega,
    ← Nat.mul_assoc, ← Nat.sub_mul]
  constructor
  · have h₁ := pair 162 36 18 (by decide) (by decide)
    have h₂ := pair 120 78 18 (by decide) (by decide)
    omega
  · have h₁ := pair 258 6 24 (by decide) (by decide)
    have h₂ := pair 216 48 24 (by decide) (by decide)
    have h₃ := pair 174 90 24 (by decide) (by decide)
    omega

end Erdos361.Reciprocal
