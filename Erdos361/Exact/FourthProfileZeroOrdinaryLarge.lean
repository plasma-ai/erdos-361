module

public import Erdos361.UpperBound.Rows.Row0.PureWindow
import Mathlib.Tactic.Linarith

/-! # The large-order estimate for pure windows at seven thirtieths

A violation of the scaled cap forces an order below the threshold q
and fixes its rank. The extra rank allowance drops at even arity.
-/

@[expose] public section

namespace Erdos361.Reciprocal

/-- Only the first rank above the order divided by the arity needs testing. -/
theorem fourth_zero_ordinary_rank {hi h b q : ℕ} {a t z : ℝ}
    (ha : 0 ≤ a) (hu : 9000000 * a ≤ hi) (hh : 3 ≤ h) (hq : 1 ≤ q)
    (hlarge : (q + (h - 2 - if h % 2 = 0 then 1 else 0)) * hi ≤ q * h * b)
    (hz : (b : ℝ) < 9000000 * z) :
    a / h < z ∧ ∀ {e r : ℕ} {ray : ℕ → Prop},
      Row0.PureWindowBounds a t z h e r ray → e < q ∧ r = e / h + 1 := by
  let k := h - 2 - if h % 2 = 0 then 1 else 0
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hh₀ : 0 < h := by omega
  have hh' : (0 : ℝ) < h := Nat.cast_pos.mpr hh₀
  have hq' : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hbound : ((q : ℝ) + k) * hi ≤ q * (h : ℝ) * b := by exact_mod_cast hlarge
  have hstrict : ((q : ℝ) + k) * a < (q : ℝ) * h * z := by
    nlinarith only [hbound, mul_le_mul_of_nonneg_left hu (add_nonneg hq'.le hk),
      mul_lt_mul_of_pos_left hz (mul_pos hq' hh')]
  have hbase : a < z * h := by
    apply lt_of_mul_lt_mul_left _ hq'.le
    nlinarith only [hstrict, mul_nonneg hk ha]
  refine ⟨(div_lt_iff₀ hh').mpr hbase, ?_⟩
  intro e r ray H
  have he : (0 : ℝ) < e := Nat.cast_pos.mpr H.order_pos
  have hpack : (e : ℝ) * z ≤ r * a :=
    H.packing.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (Nat.cast_nonneg r))
  have hrank := H.rank_le
  constructor
  · have hmul : h * (r - 1) + h = h * r := by
      simpa only [Nat.mul_add, Nat.mul_one] using congrArg (h * ·) (Nat.sub_add_cancel H.rank_pos)
    have hcost : h * r ≤ e + k := by
      by_cases hev : h % 2 = 0
      · have hr := H.rank_even (Nat.even_iff.mpr hev)
        rw [show k = h - 2 - 1 by simp [k, hev]]
        omega
      · rw [show k = h - 2 by simp [k, hev]]
        omega
    have hcost' : (h : ℝ) * r ≤ (e : ℝ) + k := by exact_mod_cast hcost
    by_contra! hge
    have hge' : (q : ℝ) ≤ e := by exact_mod_cast hge
    nlinarith only [mul_lt_mul_of_pos_left hstrict he,
      mul_le_mul_of_nonneg_left hpack (mul_pos hq' hh').le,
      mul_le_mul_of_nonneg_right hcost' (mul_nonneg hq'.le ha),
      mul_le_mul_of_nonneg_right hge' (mul_nonneg hk ha)]
  · have hlo : r - 1 ≤ e / h :=
      (Nat.le_div_iff_mul_le hh₀).mpr (by rw [mul_comm]; omega)
    have hhi : ¬ r ≤ e / h := by
      intro hle
      have hmul : (r : ℝ) * h ≤ e := by exact_mod_cast (Nat.le_div_iff_mul_le hh₀).mp hle
      nlinarith only [mul_lt_mul_of_pos_left hbase he,
        mul_le_mul_of_nonneg_right hpack hh'.le, mul_le_mul_of_nonneg_right hmul ha]
    omega

/-- Restore the sites removed to make the pure word fit. -/
theorem fourth_zero_ordinary_trim {lo i h b b₀ : ℕ} {a : ℝ}
    (hl : (lo : ℝ) ≤ 9000000 * a) (hh : 3 ≤ h) (hb : b₀ ≤ b)
    (hcost : h * b₀ + h * 2100000 ≤ h * b + h * i * lo + 9000000 + lo) :
    let v := (7 / 30 : ℝ) - i * a
    9000000 * (v - min v ((1 + a) / h)) + b₀ ≤ (b : ℝ) := by
  intro v
  rcases le_total v ((1 + a) / h) with hv | hv
  · rw [min_eq_left hv, sub_self, mul_zero, zero_add]
    exact_mod_cast hb
  rw [min_eq_right hv]
  have hh' : (0 : ℝ) < h := Nat.cast_pos.mpr (by omega)
  have hcost' : (h : ℝ) * b₀ + (h : ℝ) * 2100000 ≤
      (h : ℝ) * b + (h : ℝ) * i * lo + 9000000 + lo := by exact_mod_cast hcost
  apply le_of_mul_le_mul_left _ hh'
  dsimp only [v]
  nlinarith only [hcost', hl, mul_le_mul_of_nonneg_left hl (mul_nonneg hh'.le (Nat.cast_nonneg i)),
    mul_div_cancel₀ (1 + a) hh'.ne']

end Erdos361.Reciprocal
