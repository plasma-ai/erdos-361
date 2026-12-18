module

public import Erdos361.Exact.TenSideSmallData
public import Erdos361.Exact.TenSideSmallRightRectCheck
import Erdos361.UpperBound.Rows.Row26.LeftRectangleLow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Strictness of the shifted upper rectangles

Both allocations increase strictly with the rate because there
is at least one window. A successful check at the raised rate
therefore gives strictness for the actual window masses.
-/

@[expose] public section

namespace Erdos361.Reciprocal

open Row26 Certificates.Row26Left.RectangleLow

theorem ten_side_shifted {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (D : TenSideSmallData U S P a s) {B : Geometry} {θ : ℚ}
    (hθ : 0 < (θ : ℝ)) (_hθ' : (θ : ℝ) ≤ 24 / 133)
    (ha : 133 / 5720 ≤ a) (hb : a ≤ 1 / 25)
    (hsl : (B.s0.val : ℝ) ≤ s) (hsr : s ≤ B.s1.val)
    (hal : (B.a0.val : ℝ) ≤ a) (har : a ≤ B.a1.val) (hc : tenSideShiftOK B θ = true) :
    min ((⌊s / a⌋₊ + 1) * (θ : ℝ) * a)
      (⌊s / a⌋₊ * (θ : ℝ) * a + max 0 (s - 1 / 6 - (3 * ⌊s / a⌋₊ - 2) * a / 6)) < P s := by
  obtain ⟨hcap, hcheck⟩ := Bool.and_eq_true_iff.mp hc
  let θ' : ℚ := θ + 1 / 10 ^ 12
  have hr : (θ : ℝ) < θ' := by
    apply (Rat.cast_lt (K := ℝ)).mpr
    exact lt_add_of_pos_right _ (by norm_num)
  have hcap' : (θ' : ℝ) ≤ 24 / 133 := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using
      (Rat.cast_le (K := ℝ)).mpr (of_decide_eq_true hcap)
  have h := rectangle_shifted_wide (hθ.trans hr) hcap' D.hl D.hu.le ha hb
    hsl hsr hal har hcheck
  have hpos : 0 < a := by linarith
  have hk : 1 ≤ ⌊s / a⌋₊ := Nat.le_floor ((le_div_iff₀ hpos).mpr (by norm_num; linarith [D.hl]))
  have hk' : (0 : ℝ) < ⌊s / a⌋₊ := Nat.cast_pos.mpr hk
  rw [D.hm]
  apply lt_of_lt_of_le _ h
  exact lt_min
    ((min_le_left _ _).trans_lt (mul_lt_mul_of_pos_right
      (mul_lt_mul_of_pos_left hr (by linarith only [hk'])) hpos))
    ((min_le_right _ _).trans_lt (add_lt_add_left
      (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hr hk') hpos) _))

end Erdos361.Reciprocal
