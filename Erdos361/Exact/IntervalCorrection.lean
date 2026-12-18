module

public import Erdos361.Exact.TriangularEstimate
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # A square-root lower bound in every open reciprocal band -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- At most k terms above n / (k+1) leave room for the initial
segment. Any k+1 terms above that cutoff already exceed n. -/
private theorem interval_correction_witness {k n M z : ℕ} (hM : n / (k + 1) ≤ M)
    (hz : z ≤ n / (k + 1)) (hroom : z + k * M < n) :
    M - n / (k + 1) + triangularInverse z ≤ intervalMaximumSize M n := by
  let D := n / (k + 1)
  let L := triangularInverse z
  have htri : L * (L + 1) / 2 ≤ z := (triangularInverse_spec z).1
  have hL : L ≤ D := by
    apply le_trans _ hz
    by_cases h : L = 0
    · omega
    have := Nat.mul_le_mul_left L (show 2 ≤ L + 1 by omega)
    omega
  have hd : Disjoint (Finset.Icc 1 L) (Finset.Ioc D M) :=
    Finset.disjoint_left.mpr fun _ hx hy =>
      (Finset.mem_Ioc.mp hy).1.not_ge ((Finset.mem_Icc.mp hx).2.trans hL)
  have hsub : Finset.Icc 1 L ∪ Finset.Ioc D M ⊆ Finset.Icc 1 M := by
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · exact Finset.Icc_subset_Icc_right (hL.trans hM) h
    · have := Finset.mem_Ioc.mp h
      exact Finset.mem_Icc.mpr ⟨by omega, this.2⟩
  have havoid : Avoids (Finset.Icc 1 L ∪ Finset.Ioc D M) n := by
    intro S hS hsum
    let E := S.filter (· ≤ L)
    let H := S.filter (fun x => ¬ x ≤ L)
    have hsplit : (∑ x ∈ E, x) + (∑ x ∈ H, x) = n :=
      (Finset.sum_filter_add_sum_filter_not S (· ≤ L) (fun x => x)).trans hsum
    have hb (x : ℕ) (hx : x ∈ H) : D < x ∧ x ≤ M := by
      obtain ⟨hmem, hhigh⟩ := Finset.mem_filter.mp hx
      rcases Finset.mem_union.mp (Finset.mem_powerset.mp hS hmem) with hlo | hhi
      · exact (hhigh (Finset.mem_Icc.mp hlo).2).elim
      · exact Finset.mem_Ioc.mp hhi
    by_cases hcard : H.card ≤ k
    · have hlow : E ⊆ Finset.range (L + 1) := fun _ hx =>
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hx).2)
      have hle := Finset.sum_le_sum_of_subset (f := fun x => x) hlow
      rw [Finset.sum_range_id, Nat.add_sub_cancel, Nat.mul_comm] at hle
      have htop : ∑ x ∈ H, x ≤ H.card * M := by
        simpa only [smul_eq_mul] using Finset.sum_le_card_nsmul H (fun x => x) M
          (fun x hx => (hb x hx).2)
      exact hroom.not_ge (hsplit ▸ Nat.add_le_add (hle.trans htri)
        (htop.trans (Nat.mul_le_mul_right M hcard)))
    · have hbot : H.card * (D + 1) ≤ ∑ x ∈ H, x := by
        simpa only [smul_eq_mul] using Finset.card_nsmul_le_sum H (fun x => x) (D + 1)
          (fun x hx => (hb x hx).1)
      have hdiv := (Nat.div_lt_iff_lt_mul (Nat.succ_pos k)).mp (Nat.lt_succ_self D)
      rw [Nat.mul_comm (D + 1)] at hdiv
      have := (Nat.mul_le_mul_right (D + 1) (Nat.lt_of_not_le hcard)).trans hbot
      omega
  have h := le_intervalMaximumSize hsub havoid
  rw [Finset.card_union_of_disjoint hd, Nat.card_Icc, Nat.card_Ioc] at h
  change M - D + L ≤ intervalMaximumSize M n
  omega

/-- The initial segment contributes the full square-root correction
on every target class, without a divisibility condition on n. -/
theorem interval_correction_lower {k : ℕ} (hk : 2 ≤ k) {c : ℝ}
    (hl : 1 / ((k : ℝ) + 1) < c) (hu : c < 1 / (k : ℝ)) :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      (c - 1 / ((k : ℝ) + 1)) * n + Real.sqrt (2 * ((1 - k * c) * n)) - C ≤
        (maximumSizeReal c n : ℝ) := by
  refine ⟨3 + Real.sqrt 2, ?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hkR : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  let u := 1 / ((k : ℝ) + 1)
  let x := (1 - k * c) * n
  let M := ⌊c * n⌋₊
  have hu₀ : 0 < u := by unfold u; positivity
  have hcu : u < c := hl
  have hx : 0 < x := mul_pos (by linarith only [(lt_div_iff₀ hkR).mp hu]) hnR
  have hxu : x < u * n := by
    apply mul_lt_mul_of_pos_right _ hnR
    have he : u * (k + 1) = 1 := div_mul_cancel₀ _ (by positivity)
    linarith only [he, mul_lt_mul_of_pos_left hcu hkR]
  obtain ⟨z, hz⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ceil_pos.mpr hx).ne'
  have hlo := Nat.le_ceil x
  have hhi := Nat.ceil_lt_add_one hx.le
  rw [hz, Nat.cast_succ] at hlo hhi
  have hzx : (z : ℝ) < x := lt_of_add_lt_add_right hhi
  have hD : ⌊u * n⌋₊ = n / (k + 1) := by
    unfold u
    rw [div_mul_eq_mul_div, one_mul, ← Nat.cast_add_one, Nat.floor_div_eq_div]
  have hM : n / (k + 1) ≤ M :=
    hD ▸ Nat.floor_mono (mul_le_mul_of_nonneg_right hcu.le hnR.le)
  have hzD : z ≤ n / (k + 1) := hD ▸ Nat.le_floor (hzx.trans hxu).le
  have hfloor : (M : ℝ) ≤ c * n := Nat.floor_le (mul_pos (hu₀.trans hcu) hnR).le
  have hroom : z + k * M < n := by
    unfold x at hzx
    exact_mod_cast (show (z : ℝ) + k * M < n by
      linarith only [hzx, mul_le_mul_of_nonneg_left hfloor hkR.le])
  have hcount : ((M - n / (k + 1) + triangularInverse z : ℕ) : ℝ) ≤
      (maximumSizeReal c n : ℝ) := by
    exact_mod_cast interval_correction_witness hM hzD hroom
  rw [Nat.cast_add, Nat.cast_sub hM, ← hD] at hcount
  have herr : |(z : ℝ) - x| ≤ 1 :=
    abs_le.mpr ⟨by linarith only [hlo], by linarith only [hzx]⟩
  have happrox := triangularInverse_approx hx.le herr
  rw [mul_one] at happrox
  change (c - u) * n + Real.sqrt (2 * x) - (3 + Real.sqrt 2) ≤ (maximumSizeReal c n : ℝ)
  have hcut : c * n < M + (1 : ℝ) := Nat.lt_floor_add_one _
  linarith only [hcount, (abs_le.mp happrox).1, hcut, Nat.floor_le (mul_pos hu₀ hnR).le]

end Erdos361.Reciprocal
