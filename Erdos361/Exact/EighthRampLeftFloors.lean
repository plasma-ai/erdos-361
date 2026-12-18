module

public import Erdos361.Exact.FinalSwitchFloors
import all Erdos361.Exact.Prefix
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum

/-! # Comparing the rounded counts at the order-eleven tie -/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

/-- Coprimality makes the remainders distinct. Their sum after
adding one to each is at least the corresponding triangular number. -/
private theorem eighth_ramp_left_remainders {n M k : ℕ}
    (hd : 420 ∣ n) (h11 : ¬ 11 ∣ n) (hk : k ≤ 11) (hM : (k - 1) * (n / 10) ≤ M) :
    k * (k + 1) ≤ 2 * ∑ i ∈ range k, ((M - i * (n / 10)) % 11 + 1) := by
  have hc : Nat.Coprime 11 (n / 10) := by
    apply (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 11)).mpr
    intro h
    exact h11 (by rw [← show 10 * (n / 10) = n by omega]; exact dvd_mul_of_dvd_right h _)
  let r (i : ℕ) := (M - i * (n / 10)) % 11 + 1
  have hinj : Set.InjOn r (range k) := by
    intro i hi j hj he
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    have hle (l : ℕ) (hl : l < k) : l * (n / 10) ≤ M :=
      (Nat.mul_le_mul_right _ (show l ≤ k - 1 by omega)).trans hM
    have hm : M - i * (n / 10) ≡ M - j * (n / 10) [MOD 11] :=
      Nat.add_right_cancel he
    have heq : M - i * (n / 10) + i * (n / 10) ≡ M - j * (n / 10) + j * (n / 10) [MOD 11] := by
      rw [Nat.sub_add_cancel (hle i hi'), Nat.sub_add_cancel (hle j hj')]
    exact (Nat.ModEq.cancel_right_of_coprime hc (hm.add_left_cancel heq)).eq_of_lt_of_lt
      (by omega) (by omega)
  have hsum := triangular_le_sum (E := (range k).image r) (by
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    exact Nat.succ_pos _)
  rw [card_image_of_injOn hinj, card_range, sum_image hinj] at hsum
  exact hsum

/-- The interval count wins strictly at each fixed floor cutoff. -/
theorem eighth_ramp_left_compare {n : ℕ} (hd : 420 ∣ n) (h11 : ¬ 11 ∣ n) :
    finalRampCount 11 3 (91 * n / 240) n + 3 < n / 12 + 3 ∧
      finalRampCount 11 6 (149 * n / 240) n + 4 <
        n / 2 - (n - 149 * n / 240 - 1) + n / 12 + 2 := by
  constructor
  · have h := eighth_ramp_left_remainders (k := 4) (M := 91 * n / 240)
      hd h11 (by decide) (by norm_num; omega)
    norm_num [finalRampCount, sum_range_succ] at h ⊢
    omega
  · have hn : 420 ≤ n := by omega
    have h := eighth_ramp_left_remainders (k := 7) (M := 149 * n / 240)
      hd h11 (by decide) (by norm_num; omega)
    have hsum : 11 * finalRampCount 11 6 (149 * n / 240) n + 21 * (n / 10) + 21 ≤
        7 * (149 * n / 240) := by
      norm_num [finalRampCount, sum_range_succ] at h ⊢
      omega
    clear h
    omega

end Erdos361.Reciprocal
