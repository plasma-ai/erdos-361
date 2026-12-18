module

public import Erdos361.Exact.FinalSwitchFloors
import all Erdos361.Exact.Prefix
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum

/-! # Rounding losses on the order-thirteen ramp at 23/60 -/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

/-- The k distinct remainders lose at least k(k-1)/2 in total. -/
private theorem eighth_join_remainders {n M k : ℕ}
    (hd : 12 ∣ n) (h13 : ¬ 13 ∣ n) (hk : k ≤ 13) (hM : (k - 1) * (n / 12) ≤ M) :
    k * (k + 1) ≤ 2 * ∑ i ∈ range k, ((M - i * (n / 12)) % 13 + 1) := by
  have hc : Nat.Coprime 13 (n / 12) := by
    apply (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 13)).mpr
    intro h
    exact h13 (by rw [← Nat.mul_div_cancel' hd]; exact dvd_mul_of_dvd_right h _)
  let r (i : ℕ) := (M - i * (n / 12)) % 13 + 1
  have hinj : Set.InjOn r (range k) := by
    intro i hi j hj he
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    have hle (l : ℕ) (hl : l < k) : l * (n / 12) ≤ M :=
      (Nat.mul_le_mul_right _ (show l ≤ k - 1 by omega)).trans hM
    have hm : M - i * (n / 12) ≡ M - j * (n / 12) [MOD 13] :=
      Nat.add_right_cancel he
    have heq : M - i * (n / 12) + i * (n / 12) ≡ M - j * (n / 12) + j * (n / 12) [MOD 13] := by
      rw [Nat.sub_add_cancel (hle i hi'), Nat.sub_add_cancel (hle j hj')]
    exact (Nat.ModEq.cancel_right_of_coprime hc (hm.add_left_cancel heq)).eq_of_lt_of_lt
      (by omega) (by omega)
  have hsum := triangular_le_sum (E := (range k).image r) (by
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    exact Nat.succ_pos _)
  rw [card_image_of_injOn hinj, card_range, sum_image hinj] at hsum
  exact hsum

/-- Even with four extra terms, the order-thirteen counts fall strictly
below the larger of the plateau and order-five counts at both cutoffs. -/
theorem eighth_join_floor {n N : ℕ} (hd : 4620 ∣ n) (hp : ¬ 13 ∣ n)
    (hn : 10 ^ 30 ≤ n) (hl : 382 * n ≤ 1000 * N) (hu : 1000 * N ≤ 384 * n) :
    finalRampCount 13 4 N n + 4 < max (n / 12 + 3) (N - 3 * n / 10 + 5) ∧
      finalRampCount 13 7 (n - N - 1) n + 4 <
        max (n / 2 - N + n / 12 + 2) (n / 5 + 1) := by
  have h12 : 12 ∣ n := by omega
  constructor
  · have h := eighth_join_remainders (k := 5) (M := N) h12 hp (by decide) (by norm_num; omega)
    have hsum : 13 * finalRampCount 13 4 N n + 10 * (n / 12) + 10 ≤ 5 * N := by
      norm_num [finalRampCount, sum_range_succ] at h ⊢
      omega
    clear h
    omega
  · have h := eighth_join_remainders (k := 8) (M := n - N - 1)
      h12 hp (by decide) (by norm_num; omega)
    have hsum : 13 * finalRampCount 13 7 (n - N - 1) n + 28 * (n / 12) + 28 ≤
        8 * (n - N - 1) := by
      norm_num [finalRampCount, sum_range_succ] at h ⊢
      omega
    clear h
    omega

end Erdos361.Reciprocal
