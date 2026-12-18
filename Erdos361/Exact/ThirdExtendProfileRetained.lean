module

public import Erdos361.Exact.ThirdExtendProfileTail
import Erdos361.UpperBound.Rows.Row16.FloorRetainedConductor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Retained prefixes below one third -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- Both retained-prefix allowances lie strictly below the affine
threshold. Excess would supply a full tail of multiples. -/
theorem third_extend_retained {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s t : ℝ} (hP : StandingProfile U S P a)
    (h60 : ∀ᶠ n in U, 60 ∣ n) (hl : 19 / 60 < s) (hu : s ≤ 1 / 3)
    (htail : P s - P (19 / 60) = s - 19 / 60) (ht : 67 / 1000 ≤ t) (ht' : t ≤ 7 / 50) :
    P t < (t - 1 / 20) / 4 := by
  by_contra! h
  have hden : 53 / 50 ≤ 1 + t - t ^ 2 / 4 := by
    nlinarith only [ht, mul_nonneg (show 0 ≤ t by linarith) (sub_nonneg.mpr ht')]
  have hcap : Row16.g15PrefixCap t < (t - 1 / 20) / 4 := by
    unfold Row16.g15PrefixCap
    apply (div_lt_iff₀ (by linarith : 0 < 1 + t - t ^ 2 / 4)).mpr
    refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left hden (by linarith))
    nlinarith only [ht, mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr ht')]
  obtain ⟨d, hd, hz⟩ := Row16.floor_retained_conductor hP h60 (by linarith : 0 ≤ t)
    (by linarith) (max_lt (hcap.trans_le h) (by linarith))
  have : NeZero d := ⟨by omega⟩
  have hheight : Row16.floorRetainedHeight d ≤ 2 / 3 := by
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [Row16.floorRetainedHeight]
  apply third_extend_tail (e := d) hP hl hu htail
  intro ε hε
  filter_upwards [hz ε hε] with n hn
  intro z hres hbound
  exact hn z hres ((mul_le_mul_of_nonneg_right (add_le_add_left hheight ε)
    (Nat.cast_nonneg n)).trans hbound)

end Erdos361.Reciprocal
