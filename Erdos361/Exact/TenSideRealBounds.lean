module

public import Erdos361.Exact.TenSideTransfer
public import Erdos361.Exact.SquareRootBound
import Erdos361.Exact.ElevenExtendExact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The fixed order-ten counts and their correction

At the first tie the bands win in both columns. At the second tie
the interval wins below, while the bands add one more site above.
Only the lower interval count needs a square-root term.
-/

@[expose] public section

open Filter Finset

namespace Erdos361.Reciprocal

noncomputable def tenSideRealLow (s : ℝ) (n : ℕ) : ℕ :=
  let N := ⌊s * n⌋₊
  if 13 ∣ n then
    if s < 67 / 220 then 3 * n / 55 + 5
    else N - n / 4 + 2 + triangularInverse (n - 3 * N + 2)
  else
    if s ≤ 133 / 440 then 3 * n / 55 + 5
    else finalRampCount 13 3 N n + 4

noncomputable def tenSideRealHigh (s : ℝ) (n : ℕ) : ℕ :=
  let M := ⌊(1 - s) * n⌋₊
  let bands := n / 2 - (n - M - 1) + 3 * n / 55 + 1
  if 13 ∣ n then
    if s < 67 / 220 then bands else if s = 67 / 220 then n / 4 + 2 else n / 4 + 1
  else
    if s ≤ 133 / 440 then bands else finalRampCount 13 8 M n + 5

private theorem ramp_rounding {n M l k : ℕ} (hM : l * (n / 12) ≤ M)
    (hk : ∑ i ∈ range (l + 1), i = k) :
    let R := finalRampCount 13 l M n
    13 * R + k * (n / 12) ≤ (l + 1) * M ∧
      (l + 1) * M ≤ 13 * R + k * (n / 12) + 12 * (l + 1) := by
  subst k
  let f (i : ℕ) := 13 * ((M - i * (n / 12)) / 13) + i * (n / 12)
  have h (i : ℕ) (hi : i ∈ range (l + 1)) : f i ≤ M ∧ M ≤ f i + 12 := by
    have := (Nat.mul_le_mul_right (n / 12) (Nat.le_of_lt_succ (mem_range.mp hi))).trans hM
    unfold f
    omega
  have h₁ := sum_le_sum fun i hi => (h i hi).1
  have h₂ := sum_le_sum fun i hi => (h i hi).2
  simp only [f, sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, sum_const,
    card_range, smul_eq_mul] at h₁ h₂
  exact ⟨h₁, by rw [Nat.mul_comm 12]; exact h₂⟩

private theorem ramp_error {s : ℝ} {n l k c : ℕ} (hd : 4620 ∣ n)
    (hl : (l : ℝ) / 12 ≤ s) (hl' : l ≤ 8) (hc : c ≤ 5) (hk : ∑ i ∈ range (l + 1), i = k) :
    |((finalRampCount 13 l ⌊s * n⌋₊ n + c : ℕ) : ℝ) -
      (((l : ℝ) + 1) * s - k / 12) / 13 * n| ≤ 10 := by
  have hn := Nat.cast_nonneg (α := ℝ) n
  have hv : ((n / 12 : ℕ) : ℝ) = n / 12 := by
    rw [eq_div_iff (by norm_num : (12 : ℝ) ≠ 0)]
    exact_mod_cast (show n / 12 * 12 = n by omega)
  let M := ⌊s * n⌋₊
  let R := finalRampCount 13 l M n
  have hM : l * (n / 12) ≤ M := by
    apply Nat.le_floor
    rw [Nat.cast_mul, hv]
    linarith only [mul_le_mul_of_nonneg_right hl hn]
  obtain ⟨hu, hd'⟩ := ramp_rounding hM hk
  have hu' : 13 * (R : ℝ) + k * ((n / 12 : ℕ) : ℝ) ≤ (l + 1 : ℝ) * M := by
    exact_mod_cast hu
  have hd'' : (l + 1 : ℝ) * M ≤ 13 * (R : ℝ) + k * ((n / 12 : ℕ) : ℝ) + 12 * (l + 1) := by
    exact_mod_cast hd'
  rw [hv] at hu' hd''
  have hpos : (0 : ℝ) ≤ l + 1 := by positivity
  have hs : 0 ≤ s := le_trans (by positivity) hl
  have h₁ := mul_le_mul_of_nonneg_left (Nat.floor_le (mul_nonneg hs hn)) hpos
  have h₂ := mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one (s * n)).le hpos
  have hl'' : (l : ℝ) ≤ 8 := by exact_mod_cast hl'
  have hc' : (c : ℝ) ≤ 5 := by exact_mod_cast hc
  rw [Nat.cast_add]
  exact abs_le.mpr ⟨by linarith only [h₂, hd'', hl'', Nat.cast_nonneg (α := ℝ) c],
    by linarith only [h₁, hu', hc']⟩

private theorem bands_error {n : ℕ} {s : ℝ} (hd : 4620 ∣ n) (hn : 0 < n)
    (hl : 3 / 10 < s) (hu : s < 11 / 36) :
    let M := ⌊(1 - s) * n⌋₊
    |((n / 2 - (n - M - 1) + 3 * n / 55 + 1 : ℕ) : ℝ) - (1 / 2 - s + 3 / 55) * n| ≤ 10 := by
  let M := ⌊(1 - s) * n⌋₊
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h₁ := Nat.floor_le (mul_nonneg (by linarith : 0 ≤ 1 - s) hn'.le)
  have h₂ := Nat.lt_floor_add_one ((1 - s) * n)
  have hM : M < n := (Nat.floor_lt' hn.ne').mpr (by
    simpa using mul_lt_mul_of_pos_right (by linarith : 1 - s < 1) hn')
  have hN : n ≤ 2 * M := by
    have h : 2 * M + 2 > n := by
      exact_mod_cast (show 2 * (M : ℝ) + 2 > n by
        linarith [mul_le_mul_of_nonneg_right (by linarith : 1 / 2 ≤ 1 - s) hn'.le])
    omega
  have he : 110 * (n / 2 - (n - M - 1) + 3 * n / 55 + 1) + 49 * n = 110 * M + 220 := by
    omega
  have hr : 110 * ((n / 2 - (n - M - 1) + 3 * n / 55 + 1 : ℕ) : ℝ) + 49 * n =
      110 * M + 220 := by exact_mod_cast he
  exact abs_le.mpr ⟨by linarith only [hr, h₂], by linarith only [hr, h₁]⟩

theorem square_root_ten_side_of_real {s : ℝ} (hl : 3 / 10 < s) (hu : s < 11 / 36)
    (he : ∀ᶠ n in atTop, 4620 ∣ n → maximumSizeReal s n = tenSideRealLow s n ∧
      maximumSizeReal (1 - s) n = tenSideRealHigh s n) :
    SquareRootBound s (fun n => 4620 ∣ n) ∧ SquareRootBound (1 - s) (fun n => 4620 ∣ n) := by
  constructor
  · let I (n : ℕ) := 13 ∣ n ∧ 67 / 220 ≤ s
    have hint : SquareRootBound s (fun n => 4620 ∣ n ∧ I n) := by
      apply square_root_quarter_interval (by linarith) (by linarith) (fun n h =>
        dvd_trans (by decide : 4 ∣ 4620) h.1)
      filter_upwards [he] with n h
      rintro ⟨hd, hp, hs⟩
      rw [(h hd).1]
      simp [tenSideRealLow, hp, hs.not_gt]
    have hlin : SquareRootBound s (fun n => 4620 ∣ n ∧ ¬ I n) := by
      apply square_root_of_linear (by linarith)
      refine ⟨{3 / 55, (4 * s - 1 / 2) / 13}, 10, ?_⟩
      filter_upwards [he] with n h
      rintro ⟨hd, hi⟩
      have h₁ : |((3 * n / 55 + 5 : ℕ) : ℝ) - 3 / 55 * n| ≤ 10 := by
        have h : 55 * ((3 * n / 55 + 5 : ℕ) : ℝ) = 3 * n + 275 := by
          exact_mod_cast (show 55 * (3 * n / 55 + 5) = 3 * n + 275 by omega)
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      rw [(h hd).1, tenSideRealLow]
      by_cases hp : 13 ∣ n
      · have hs : s < 67 / 220 := lt_of_not_ge fun h => hi ⟨hp, h⟩
        simp only [ite_eq_left hp, ite_eq_left hs]
        exact ⟨3 / 55, by simp, h₁⟩
      simp only [ite_eq_right hp]
      split
      · exact ⟨3 / 55, by simp, h₁⟩
      · refine ⟨(4 * s - 1 / 2) / 13, by simp, ?_⟩
        have hr := ramp_error (s := s) (l := 3) (k := 6) (c := 4) hd
          (by norm_num; linarith) (by decide) (by decide) (by decide)
        norm_num at hr ⊢
        exact hr
    obtain ⟨A, hA⟩ := hint
    obtain ⟨B, hB⟩ := hlin
    refine ⟨max A B, ?_⟩
    filter_upwards [hA, hB] with n ha hb
    intro hd
    by_cases hi : I n
    · exact (ha ⟨hd, hi⟩).trans (le_max_left _ _)
    · exact (hb ⟨hd, hi⟩).trans (le_max_right _ _)
  · apply square_root_of_linear (by linarith)
    refine ⟨{1 / 2 - s + 3 / 55, 1 / 4, (9 * (1 - s) - 3) / 13}, 10, ?_⟩
    filter_upwards [he, eventually_gt_atTop 0] with n h hn
    intro hd
    rw [(h hd).2, tenSideRealHigh]
    have h₁ := bands_error hd hn hl hu
    have h₄ : 4 * ((n / 4 : ℕ) : ℝ) = n := by
      exact_mod_cast (show 4 * (n / 4) = n by omega)
    split_ifs
    · exact ⟨1 / 2 - s + 3 / 55, by simp, h₁⟩
    · refine ⟨1 / 4, by simp, ?_⟩
      rw [Nat.cast_add, Nat.cast_ofNat]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · refine ⟨1 / 4, by simp, ?_⟩
      rw [Nat.cast_add, Nat.cast_one]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · exact ⟨1 / 2 - s + 3 / 55, by simp, h₁⟩
    · refine ⟨(9 * (1 - s) - 3) / 13, by simp, ?_⟩
      have hr := ramp_error (s := 1 - s) (l := 8) (k := 36) (c := 5) hd
        (by norm_num; linarith) (by decide) (by decide) (by decide)
      norm_num at hr ⊢
      exact hr

end Erdos361.Reciprocal
