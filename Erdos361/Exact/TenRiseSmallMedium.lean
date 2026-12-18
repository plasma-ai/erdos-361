module

public import Erdos361.Exact.TenRiseSmallBase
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

private theorem ten_pair (h : TenRiseScale P a) (hlo : k * a ≤ 921 / 3080)
    (hhi : 921 / 3080 ≤ (k + 1 : ℝ) * a) {i j d r : ℕ} (hi : i < k) (hj : j < k)
    (hr : r + i + j = 2 * k + 2) (hd : 3 * d * r ≤ 7 * k + 10) :
    (d : ℝ) * (tenRiseZ P a i + tenRiseZ P a j) ≤ a - tenRiseZ P a 0 := by
  have hw : 921 / 3080 + (d * (921 / 3080 - (i : ℝ) * a) + d * (921 / 3080 - (j : ℝ) * a)) ≤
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

private theorem ten_block (h : TenRiseScale P a) (hlo : k * a ≤ 921 / 3080)
    (hhi : 921 / 3080 ≤ (k + 1 : ℝ) * a) {b l d r : ℕ} (hb : b + l ≤ k)
    (hr : r + 2 * b + l = 2 * k + 3) (hd : 3 * d * r ≤ 7 * k + 10) :
    2 * (d : ℝ) * (∑ i ∈ Finset.range l, tenRiseZ P a (b + i)) ≤ l * (a - tenRiseZ P a 0) := by
  have hp (i : ℕ) (hi : i ∈ Finset.range l) :
      (d : ℝ) * (tenRiseZ P a (b + i) + tenRiseZ P a (b + (l - 1 - i))) ≤ a - tenRiseZ P a 0 := by
    have := Finset.mem_range.mp hi
    exact ten_pair h hlo hhi (by omega) (by omega) (by omega) hd
  have hsum := Finset.sum_le_sum hp
  have hrev := Finset.sum_range_reflect (fun i => tenRiseZ P a (b + i)) l
  rw [← Finset.mul_sum, Finset.sum_add_distrib, hrev, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul] at hsum
  linarith only [hsum]

private theorem ten_blocks (h : TenRiseScale P a) (hk : 8 ≤ k) (hlo : k * a ≤ 921 / 3080)
    (hhi : 921 / 3080 ≤ (k + 1 : ℝ) * a) (m d : ℕ) (hm : 2 * m ≤ k) (hd : 1 ≤ d)
    (hcost : m = 0 ∨ 3 * d * (m + 3) ≤ 7 * k + 10) :
    4 * (d : ℝ) * (3 / 56) ≤ 4 * d * m * tenRiseZ P a 0 +
      (d * ((k : ℝ) - 2 * m) + 2 * m) * (a - tenRiseZ P a 0) := by
  have hfirst : (∑ i ∈ Finset.range m, tenRiseZ P a i) ≤ m * tenRiseZ P a 0 := by
    have hle := Finset.sum_le_sum (s := Finset.range m)
      (fun i _ => h.dec (Nat.zero_le i))
    rwa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hle
  have hmid := ten_block h hlo hhi (b := m) (l := k - 2 * m) (d := 2) (r := k + 3)
    (by omega) (by omega) (by omega)
  rw [Nat.cast_sub hm, Nat.cast_mul, Nat.cast_ofNat] at hmid
  have hlast : 2 * (d : ℝ) * (∑ i ∈ Finset.range m, tenRiseZ P a (k - m + i)) ≤
      m * (a - tenRiseZ P a 0) := by
    rcases hcost with rfl | hc
    · simp
    exact ten_block h hlo hhi (r := m + 3) (by omega) (by omega) hc
  have hsum := h.total k hhi
  rw [show k = (m + (k - 2 * m)) + m by omega, Finset.sum_range_add, Finset.sum_range_add,
    show m + (k - 2 * m) = k - m by omega] at hsum
  have hd' : 0 ≤ (d : ℝ) := (Nat.cast_pos.mpr hd).le
  linarith only [mul_le_mul_of_nonneg_left hfirst hd', mul_le_mul_of_nonneg_left hmid hd',
    hlast, congrArg (fun x : ℝ => (d : ℝ) * x) hsum]

private theorem ten_rise_scalar_end {k : ℕ} {a q M : ℝ} (hk : 10 ≤ k) (ha : 0 < a)
    (hM : 55 * (k : ℝ) * a ≤ 307 * M)
    (h : ∀ (m d : ℕ), 2 * m ≤ k → 1 ≤ d → (m = 0 ∨ 3 * d * (m + 3) ≤ 7 * k + 10) →
      4 * (d : ℝ) * M ≤ 4 * d * m * q + (d * ((k : ℝ) - 2 * m) + 2 * m) * (a - q)) :
    False := by
  have h₀ := h 0 1 (by omega) le_rfl (Or.inl rfl)
  have hq : 307 * q ≤ 87 * a := by
    have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    apply le_of_mul_le_mul_left _ hk'
    norm_num at h₀
    linarith only [h₀, hM]
  let m := (5 * k + 27) / 28
  have hd : 3 * 5 * (m + 3) ≤ 7 * k + 10 := by
    rcases show k = 10 ∨ k = 11 ∨ 12 ≤ k by omega with rfl | rfl | ht
    · unfold m; decide
    · unfold m; decide
    · unfold m
      omega
  have h₁ := h m 5 (by unfold m; omega) (by decide) (Or.inr hd)
  have hm : 0 < (m : ℝ) := Nat.cast_pos.mpr (by unfold m; omega)
  have hkm : 5 * (k : ℝ) ≤ 28 * m := by
    exact_mod_cast (show 5 * k ≤ 28 * m by unfold m; omega)
  norm_num at h₁
  linarith only [h₁, hM, mul_pos hm ha, mul_le_mul_of_nonneg_left hq (sub_nonneg.mpr hkm)]

/-- All scales for which at least ten whole windows fit. -/
theorem ten_rise_small_medium (h : TenRiseScale P a) (ha : 0 < a)
    (hb : a ≤ 921 / 30800) : False := by
  let k := ⌊(921 / 3080) / a⌋₊
  have hk : 10 ≤ k := Nat.le_floor ((le_div_iff₀ ha).mpr (by norm_num; linarith))
  have hlo : (k : ℝ) * a ≤ 921 / 3080 :=
    (le_div_iff₀ ha).mp (Nat.floor_le (div_nonneg (by norm_num) ha.le))
  have hhi : 921 / 3080 ≤ (k + 1 : ℝ) * a :=
    ((div_lt_iff₀ ha).mp (Nat.lt_floor_add_one _)).le
  exact ten_rise_scalar_end hk ha (by linarith : 55 * (k : ℝ) * a ≤ 307 * (3 / 56))
    (ten_blocks h (by omega) hlo hhi)

end Erdos361.Reciprocal
