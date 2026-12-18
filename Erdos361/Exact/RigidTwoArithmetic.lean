module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Equality in the two-class packing bound

All lengths and counts are normalized by the target. The amount of the
zero class below the omitted deficit is measured by W. If the second
class has no limiting holes and the deficit stays positive, shifting
forces W to vanish.
-/

@[expose] public section

namespace Erdos361.Reciprocal

/-- The gap has the sign of the product of two consecutive integers. -/
private theorem width_gap {k d : ℕ} (hk : 2 ≤ k) (hd : k < d) :
    2 * (1 / (k : ℝ)) ≤ d * (1 / ((k : ℝ) * (k + 1))) + 1 / ((d : ℝ) - 1) ∧
    (d * (1 / ((k : ℝ) * (k + 1))) + 1 / ((d : ℝ) - 1) ≤ 2 * (1 / (k : ℝ)) →
      d = k + 1 ∨ d = k + 2) := by
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hd0 : 0 < (d : ℝ) - 1 := by
    have : 1 < (d : ℝ) := by exact_mod_cast (show 1 < d by omega)
    linarith
  have hmul : 0 < (k : ℝ) * (k + 1) * (d - 1 : ℝ) := by positivity
  have heq : ((d : ℝ) * (1 / ((k : ℝ) * (k + 1))) + 1 / ((d : ℝ) - 1) -
      2 * (1 / (k : ℝ))) * (k * (k + 1) * (d - 1 : ℝ)) =
      ((d : ℝ) - k - 1) * ((d : ℝ) - k - 2) := by
    field_simp
    ring
  constructor
  · refine sub_nonneg.mp (nonneg_of_mul_nonneg_left ?_ hmul)
    rw [heq]
    by_cases he : d = k + 1
    · subst d
      push_cast
      simp
    · have : (k : ℝ) + 2 ≤ d := by exact_mod_cast (show k + 2 ≤ d by omega)
      exact mul_nonneg (by linarith) (by linarith)
  · intro h
    by_contra! hne
    have : (k : ℝ) + 2 < d := by exact_mod_cast (show k + 2 < d by omega)
    have hle := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hmul.le
    rw [heq] at hle
    exact (not_lt_of_ge hle) (mul_pos (by linarith) (by linarith))

/-- In the two-class limit the nonzero class either disappears or starts
at the interval threshold with order k + 2 and multiplier k + 1. -/
theorem rigid_two_arithmetic {k d h : ℕ} {X H W : ℝ}
    (hk : 2 ≤ k) (hd : k < d) (hh : 1 ≤ h) (hhd : h < d)
    (hx : 1 / (k : ℝ) ≤ 2 * X) (hX : X ≤ 1 / (k : ℝ)) (hH : 0 ≤ H)
    (hpack : 2 * (d : ℝ) * (1 / ((k : ℝ) * (k + 1)) + H) + 2 * X +
      min (max 0 (1 - h * X)) (1 / (k : ℝ)) ≤ 4 * (1 / (k : ℝ)))
    (hcount : (d : ℝ) * (1 / ((k : ℝ) * (k + 1)) + H) + X +
      min (max 0 (1 - h * X)) (1 / (k : ℝ)) ≤ 2 * (1 / (k : ℝ)) + d * W)
    (hshift : X < 1 / (k : ℝ) → h * X < 1 → H = 0 → W ≤ 0) :
    (d = k + 1 ∧ 1 / (k : ℝ) ≤ X) ∨
      (d = k + 2 ∧ h = k + 1 ∧ 1 / ((k : ℝ) + 1) ≤ X) := by
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : 0 < (k : ℝ) := by linarith
  have hh0 : 0 < (h : ℝ) := by exact_mod_cast hh
  have hhd' : (h : ℝ) ≤ d - 1 := by
    have : (h : ℝ) + 1 ≤ d := by exact_mod_cast hhd
    linarith
  have hd0 : 0 < (d : ℝ) := by linarith
  have hn : 0 < 1 / (k : ℝ) := by positivity
  have hDH := mul_nonneg hd0.le hH
  have hmass : 1 / (k : ℝ) ≤ d * (1 / ((k : ℝ) * (k + 1))) := by
    have hdk : (k : ℝ) + 1 ≤ d := by exact_mod_cast hd
    field_simp
    linarith
  rcases le_or_gt (1 / (k : ℝ)) (max 0 (1 - h * X)) with hy | hy
  · -- A deficit covering the entire prefix halves the zero class.
    rw [min_eq_right hy] at hpack hcount
    have hhx : h * X < 1 := by
      rcases le_max_iff.mp hy with hle | hle <;> linarith
    have hH0 : H = 0 := (mul_eq_zero.mp (show (d : ℝ) * H = 0 by linarith)).resolve_left hd0.ne'
    have hw := hshift (by linarith) hhx hH0
    linarith [mul_nonpos_of_nonneg_of_nonpos hd0.le hw]
  rw [min_eq_left hy.le] at hpack hcount
  let Y := max 0 (1 - h * X)
  have hy0 : 0 ≤ Y := le_max_left _ _
  have hy1 : 1 - h * X ≤ Y := le_max_right _ _
  have hh2 : (2 : ℝ) ≤ h := by
    have hshort := lt_of_le_of_lt hy1 hy
    by_cases he : h = 1
    · subst h
      simp only [Nat.cast_one, one_mul] at hshort
      have : 2 * (1 / (k : ℝ)) ≤ 1 := by
        field_simp
        linarith
      linarith
    exact_mod_cast (show 2 ≤ h by omega)
  have hbound : 1 / (h : ℝ) ≤ X + Y / 2 := by
    rw [div_le_iff₀ hh0]
    linarith [mul_le_mul_of_nonneg_right hh2 hy0]
  obtain ⟨hgap, heq⟩ := width_gap hk hd
  have hmon := one_div_le_one_div_of_le hh0 hhd'
  change 2 * (d : ℝ) * (1 / ((k : ℝ) * (k + 1)) + H) + 2 * X + Y ≤ _ at hpack
  change (d : ℝ) * (1 / ((k : ℝ) * (k + 1)) + H) + X + Y ≤ _ at hcount
  have hcases := heq (by linarith)
  have he : (h : ℝ) = d - 1 := by
    by_contra hne
    linarith [one_div_lt_one_div_of_lt hh0 (lt_of_le_of_ne hhd' hne)]
  have hsucc : h + 1 = d := by exact_mod_cast (show (h : ℝ) + 1 = d by linarith)
  have hH0 : H = 0 := (mul_eq_zero.mp (show (d : ℝ) * H = 0 by linarith)).resolve_left hd0.ne'
  have hstart : 1 / (h : ℝ) ≤ X := by
    by_contra! hlt
    have hkn : (k : ℝ) ≤ h := by exact_mod_cast (show k ≤ h by omega)
    have hw := hshift (hlt.trans_le (one_div_le_one_div_of_le hk0 hkn))
      (by linarith [(lt_div_iff₀ hh0).mp hlt]) hH0
    linarith [mul_nonpos_of_nonneg_of_nonpos hd0.le hw]
  rcases hcases with hd1 | hd2
  · left
    exact ⟨hd1, by rwa [show k = h by omega]⟩
  · right
    have hh1 : h = k + 1 := by omega
    exact ⟨hd2, hh1, by simpa only [hh1, Nat.cast_add, Nat.cast_one] using hstart⟩

end Erdos361.Reciprocal
