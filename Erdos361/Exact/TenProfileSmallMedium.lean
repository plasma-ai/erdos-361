module

public import Erdos361.Exact.TenProfileSmallBase
import Erdos361.Exact.TenProfileSmallEnd
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Tactic.Linarith

/-!
# Pairing three blocks of projected windows

Write k for the number of windows and split them into consecutive
blocks of lengths m, k-2m and m. Bound the first block by its largest
term and reverse each of the other two. Two copies of each middle pair
fit in the projection bound. For the last block there is room for
more copies, since the two cutoffs have smaller sum.
-/

@[expose] public section

namespace Erdos361.Reciprocal

variable {P : ℝ → ℝ} {a : ℝ} {k : ℕ}

private theorem ten_pair (h : TenScale P a) (hlo : k * a ≤ 3 / 10)
    (hhi : 3 / 10 ≤ (k + 1 : ℝ) * a) {i j d r : ℕ} (hi : i < k) (hj : j < k)
    (hr : r + i + j = 2 * k + 2) (hd : 3 * d * r ≤ 7 * k + 10) :
    (d : ℝ) * (tenZ P a i + tenZ P a j) ≤ a - tenZ P a 0 := by
  have hw : 3 / 10 + (d * (3 / 10 - (i : ℝ) * a) + d * (3 / 10 - (j : ℝ) * a)) ≤
      1 + a := by
    have hi' : 0 ≤ (i : ℝ) := Nat.cast_nonneg _
    have hj' : 0 ≤ (j : ℝ) := Nat.cast_nonneg _
    by_cases hd' : d ≤ 1
    · have h₁ : (d : ℝ) ≤ 1 := by exact_mod_cast hd'
      have h₂ : (d : ℝ) * ((i : ℝ) * a) ≥ 0 :=
        mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hi' h.pos.le)
      have h₃ : (d : ℝ) * ((j : ℝ) * a) ≥ 0 :=
        mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hj' h.pos.le)
      linarith only [h₁, h₂, h₃, h.pos]
    have h₁ : (r : ℝ) + i + j = 2 * k + 2 := by exact_mod_cast hr
    have h₂ : 3 * (d : ℝ) * r ≤ 7 * k + 10 := by exact_mod_cast hd
    have h₃ : (2 : ℝ) ≤ d := by exact_mod_cast (show 2 ≤ d by omega)
    linarith only [congrArg (fun z : ℝ => z * d * a) h₁,
      mul_le_mul_of_nonneg_right h₂ h.pos.le,
      mul_nonneg (show 0 ≤ 6 * (d : ℝ) - 7 by linarith) (sub_nonneg.mpr hhi)]
  have hword := h.word (List.replicate d i ++ List.replicate d j)
    (by simpa only [List.map_append, List.map_replicate, List.sum_append, List.sum_replicate,
      nsmul_eq_mul] using hw) (by
      intro x hx
      have hxk : x < k := by
        rcases List.mem_append.mp hx with hx | hx
        · rwa [List.eq_of_mem_replicate hx]
        · rwa [List.eq_of_mem_replicate hx]
      exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hxk.le) h.pos.le).trans hlo)
  rw [List.map_append, List.map_replicate, List.map_replicate, List.sum_append,
    List.sum_replicate, List.sum_replicate, nsmul_eq_mul, nsmul_eq_mul] at hword
  linarith only [hword]

private theorem ten_block (h : TenScale P a) (hlo : k * a ≤ 3 / 10)
    (hhi : 3 / 10 ≤ (k + 1 : ℝ) * a) {b l d r : ℕ} (hb : b + l ≤ k)
    (hr : r + 2 * b + l = 2 * k + 3) (hd : 3 * d * r ≤ 7 * k + 10) :
    2 * (d : ℝ) * (∑ i ∈ Finset.range l, tenZ P a (b + i)) ≤ l * (a - tenZ P a 0) := by
  have hp (i : ℕ) (hi : i ∈ Finset.range l) :
      (d : ℝ) * (tenZ P a (b + i) + tenZ P a (b + (l - 1 - i))) ≤ a - tenZ P a 0 := by
    have := Finset.mem_range.mp hi
    exact ten_pair h hlo hhi (by omega) (by omega) (by omega) hd
  have hsum := Finset.sum_le_sum hp
  have hrev := Finset.sum_range_reflect (fun i => tenZ P a (b + i)) l
  rw [← Finset.mul_sum, Finset.sum_add_distrib, hrev, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul] at hsum
  linarith only [hsum]

private theorem ten_blocks (h : TenScale P a) (hk : 8 ≤ k) (hlo : k * a ≤ 3 / 10)
    (hhi : 3 / 10 ≤ (k + 1 : ℝ) * a) (m d : ℕ) (hm : 2 * m ≤ k) (hd : 1 ≤ d)
    (hcost : m = 0 ∨ 3 * d * (m + 3) ≤ 7 * k + 10) :
    4 * (d : ℝ) * (3 / 55) ≤ 4 * d * m * tenZ P a 0 +
      (d * ((k : ℝ) - 2 * m) + 2 * m) * (a - tenZ P a 0) := by
  have hfirst : (∑ i ∈ Finset.range m, tenZ P a i) ≤ m * tenZ P a 0 := by
    have hle := Finset.sum_le_sum (s := Finset.range m)
      (fun i _ => h.dec (Nat.zero_le i))
    rwa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hle
  have hmid := ten_block h hlo hhi (b := m) (l := k - 2 * m) (d := 2) (r := k + 3)
    (by omega) (by omega) (by omega)
  rw [Nat.cast_sub hm, Nat.cast_mul, Nat.cast_ofNat] at hmid
  have hlast : 2 * (d : ℝ) * (∑ i ∈ Finset.range m, tenZ P a (k - m + i)) ≤
      m * (a - tenZ P a 0) := by
    rcases hcost with rfl | hc
    · simp
    exact ten_block h hlo hhi (r := m + 3) (by omega) (by omega) hc
  have hsum := h.total k hhi
  rw [show k = (m + (k - 2 * m)) + m by omega, Finset.sum_range_add, Finset.sum_range_add,
    show m + (k - 2 * m) = k - m by omega] at hsum
  have hd' : 0 ≤ (d : ℝ) := (Nat.cast_pos.mpr hd).le
  linarith only [mul_le_mul_of_nonneg_left hfirst hd', mul_le_mul_of_nonneg_left hmid hd',
    hlast, congrArg (fun x : ℝ => (d : ℝ) * x) hsum]

/-- All scales for which at least eight whole windows fit. -/
theorem ten_small_medium (h : TenScale P a) (ha : 0 < a) (hb : a ≤ 3 / 80) : False := by
  let k := ⌊(3 / 10) / a⌋₊
  have hk : 8 ≤ k := Nat.le_floor ((le_div_iff₀ ha).mpr (by norm_num; linarith))
  have hlo : (k : ℝ) * a ≤ 3 / 10 :=
    (le_div_iff₀ ha).mp (Nat.floor_le (div_nonneg (by norm_num) ha.le))
  have hhi : 3 / 10 ≤ (k + 1 : ℝ) * a :=
    ((div_lt_iff₀ ha).mp (Nat.lt_floor_add_one _)).le
  exact ten_scalar_end hk ha (by linarith : 2 * (k : ℝ) * a ≤ 11 * (3 / 55))
    (ten_blocks h hk hlo hhi)

end Erdos361.Reciprocal
