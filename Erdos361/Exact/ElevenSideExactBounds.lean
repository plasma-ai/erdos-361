module

public import Erdos361.Exact.FinalSwitchFloors
public import Erdos361.Exact.SquareRootBound
import all Erdos361.Exact.FinalSwitchFloors
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Rounding the order-eleven counts near three tenths

The same error estimate handles the two, three, six and seven labels
above zero. At 43/140 opposite residues give exact counts.
-/

@[expose] public section

open Filter Finset

namespace Erdos361.Reciprocal

theorem eleven_side_floors {n : ℕ} (hd : 420 ∣ n) (h11 : ¬ 11 ∣ n) :
    finalRampCount 11 3 (43 * n / 140) n + 3 = 43 * n / 140 - n / 4 + 1 ∧
      finalRampCount 11 6 (97 * n / 140) n + 4 = n / 4 + 1 := by
  obtain ⟨w, rfl⟩ := hd
  have hw : ¬ 11 ∣ w := fun h => h11 (dvd_mul_of_dvd_right h _)
  have pair := final_floor_pair (by decide : Nat.Prime 11) hw
  rw [show 43 * (420 * w) / 140 = 129 * w by omega,
    show 97 * (420 * w) / 140 = 291 * w by omega]
  norm_num [finalRampCount, Finset.sum_range_succ, show 420 * w / 10 = 42 * w by omega,
    ← Nat.mul_assoc, ← Nat.sub_mul]
  constructor
  · have h₁ := pair 129 3 12 (by decide) (by decide)
    have h₂ := pair 87 45 12 (by decide) (by decide)
    omega
  · have h₁ := pair 291 39 30 (by decide) (by decide)
    have h₂ := pair 249 81 30 (by decide) (by decide)
    have h₃ := pair 207 123 30 (by decide) (by decide)
    omega

theorem eleven_side_rounding {n M l k : ℕ} (hM : l * (n / 10) ≤ M)
    (hk : ∑ i ∈ range (l + 1), i = k) :
    let R := finalRampCount 11 l M n
    11 * R + k * (n / 10) ≤ (l + 1) * M ∧
      (l + 1) * M ≤ 11 * R + k * (n / 10) + 10 * (l + 1) := by
  subst k
  let f (i : ℕ) := 11 * ((M - i * (n / 10)) / 11) + i * (n / 10)
  have h (i : ℕ) (hi : i ∈ range (l + 1)) : f i ≤ M ∧ M ≤ f i + 10 := by
    have := (Nat.mul_le_mul_right (n / 10) (Nat.le_of_lt_succ (mem_range.mp hi))).trans hM
    unfold f
    omega
  have h₁ := sum_le_sum fun i hi => (h i hi).1
  have h₂ := sum_le_sum fun i hi => (h i hi).2
  simp only [f, sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, sum_const,
    card_range, smul_eq_mul] at h₁ h₂
  exact ⟨h₁, by rw [Nat.mul_comm 10]; exact h₂⟩

theorem square_root_eleven_side_ramp {s : ℝ} {l k c : ℕ}
    (hs : 0 < s) (hl : (l : ℝ) / 10 ≤ s) (hl' : l ≤ 7) (hc : c ≤ 4)
    (hk : ∑ i ∈ range (l + 1), i = k)
    (he : ∀ᶠ n in atTop, 420 ∣ n ∧ ¬ 11 ∣ n →
      maximumSizeReal s n = finalRampCount 11 l ⌊s * n⌋₊ n + c) :
    SquareRootBound s (fun n => 420 ∣ n ∧ ¬ 11 ∣ n) := by
  let m := (((l : ℝ) + 1) * s - k / 10) / 11
  apply square_root_of_linear hs
  refine ⟨{m}, 20, ?_⟩
  filter_upwards [he] with n h
  intro hd
  refine ⟨m, mem_singleton_self _, ?_⟩
  have hn := Nat.cast_nonneg (α := ℝ) n
  have hv : ((n / 10 : ℕ) : ℝ) = n / 10 := by
    have : 420 ∣ n := hd.1
    rw [eq_div_iff (by norm_num : (10 : ℝ) ≠ 0)]
    exact_mod_cast (show n / 10 * 10 = n by omega)
  let M := ⌊s * n⌋₊
  let R := finalRampCount 11 l M n
  have hM : l * (n / 10) ≤ M := by
    apply Nat.le_floor
    rw [Nat.cast_mul, hv]
    linarith only [mul_le_mul_of_nonneg_right hl hn]
  obtain ⟨hu, hd'⟩ := eleven_side_rounding hM hk
  have hu' : 11 * (R : ℝ) + k * ((n / 10 : ℕ) : ℝ) ≤ (l + 1 : ℝ) * M := by
    exact_mod_cast hu
  have hd'' : (l + 1 : ℝ) * M ≤ 11 * (R : ℝ) + k * ((n / 10 : ℕ) : ℝ) + 10 * (l + 1) := by
    exact_mod_cast hd'
  rw [hv] at hu' hd''
  have hpos : (0 : ℝ) ≤ l + 1 := by positivity
  have h₁ := mul_le_mul_of_nonneg_left (Nat.floor_le (mul_nonneg hs.le hn)) hpos
  have h₂ := mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one (s * n)).le hpos
  have hl'' : (l : ℝ) ≤ 7 := by exact_mod_cast hl'
  have hc' : (c : ℝ) ≤ 4 := by exact_mod_cast hc
  rw [h hd, Nat.cast_add]
  change |(R : ℝ) + c - m * n| ≤ 20
  unfold m
  exact abs_le.mpr ⟨by linarith only [h₂, hd'', hl'', Nat.cast_nonneg (α := ℝ) c],
    by linarith only [h₁, hu', hc']⟩

end Erdos361.Reciprocal
