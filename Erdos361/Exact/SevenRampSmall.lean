module

public import Erdos361.Exact.SevenRampReverse
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith

/-! # Small positive minima on the order-seven ramp -/

@[expose] public section

namespace Erdos361.Reciprocal

/-- Trim a quarter of the remainder, or more if required by the
pair budget. In the latter case the strict bound on the remainder
still gives a strict deficit. -/
theorem seven_ramp_small {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (D : SevenRampData U S P a s)
    (hc : SevenRampCap P a s) (ha : a ≤ 1 / 16) : False := by
  let k := ⌊s / a⌋₊
  have hka : (k : ℝ) * a ≤ s :=
    (le_div_iff₀ D.ha).mp (Nat.floor_le (div_nonneg (D.ha.le.trans D.has) D.ha.le))
  have hkr : s < (k + 1) * a := (div_lt_iff₀ D.ha).mp (Nat.lt_floor_add_one _)
  let t := min ((3 * s + k * a) / 4) ((1 + (2 * k - 1) * a) / 4)
  have h₁ : t ≤ (3 * s + k * a) / 4 := min_le_left _ _
  have h₂ : t ≤ (1 + (2 * k - 1) * a) / 4 := min_le_right _ _
  have ht : t ≤ s := by linarith
  have hrev := seven_ramp_reverse (k := k) D hc ht (by linarith) (by linarith) (by linarith)
  have htop := Shared.profile_sub_le D.hP.toIsProfile ht
  have he : t = (3 * s + k * a) / 4 ∨ t = (1 + (2 * k - 1) * a) / 4 := min_choice ..
  rcases he with h | h <;> linarith [D.hm, D.hl, D.hu]

end Erdos361.Reciprocal
