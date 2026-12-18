module

public import Erdos361.Exact.FinalRampRank
import Erdos361.Exact.FinalRampEdgeOrder
import all Erdos361.Exact.Prefix
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum

/-!
# The order-eleven counts at four ninths

A dense prefix of multiples supplies the edge bound for the whole
set. At the reflected cutoff the six strict counts lose at least
two sites to rounding, offsetting two of the three extra terms.
-/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

/-- The six remainders are distinct, so their sum is at least fifteen. -/
private theorem ninths_eleven_floors {n M : ℕ} (hd : 210 ∣ n) (h11 : ¬ 11 ∣ n)
    (hM : M = 5 * n / 9) : finalRampCount 11 5 M n + 2 ≤ n / 6 := by
  have hc : Nat.Coprime 11 (n / 10) := by
    apply (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 11)).mpr
    intro h
    exact h11 (by rw [← show 10 * (n / 10) = n by omega]; exact dvd_mul_of_dvd_right h _)
  let r (i : ℕ) := (M - i * (n / 10)) % 11 + 1
  have hinj : Set.InjOn r (range 6) := by
    intro i hi j hj he
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    have hle (k : ℕ) (hk : k < 6) : k * (n / 10) ≤ M :=
      (Nat.mul_le_mul_right _ (show k ≤ 5 by omega)).trans (by omega)
    have hm : M - i * (n / 10) ≡ M - j * (n / 10) [MOD 11] :=
      Nat.add_right_cancel he
    have heq : M - i * (n / 10) + i * (n / 10) ≡ M - j * (n / 10) + j * (n / 10) [MOD 11] := by
      rw [Nat.sub_add_cancel (hle i hi'), Nat.sub_add_cancel (hle j hj')]
    exact (Nat.ModEq.cancel_right_of_coprime hc (hm.add_left_cancel heq)).eq_of_lt_of_lt
      (by omega) (by omega)
  have hsum := triangular_le_sum (E := (range 6).image r) (by
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    exact Nat.succ_pos _)
  rw [card_image_of_injOn hinj, card_range, sum_image hinj] at hsum
  norm_num [r, finalRampCount, sum_range_succ] at hsum ⊢
  omega

private theorem ninths_eleven_edge {n T : ℕ} {A C : Finset ℕ} (hd : 210 ∣ n)
    (hn : 10 ^ 20 ≤ n) (h11 : ¬ 11 ∣ n) (hT : T = n - 5 * n / 9 - 1)
    (ha : Avoids A n) (hC : C ⊆ Icc 1 T) (hCA : C ⊆ A) (hs : T - n / 3 ≤ C.card)
    (hh : 10 ^ 16 * (multiplesInInterval T 11 \ C).card ≤ n) :
    ∀ y ∈ A, ∀ j : ℕ, j ≤ 10 → y ≡ j * (n / 10) [MOD 11] →
      j * (n / 10) ≤ y + (n / 10) / 1000 := by
  have he : 10 * (n / 10) = n := by omega
  have h := card_le_card (sdiff_subset_sdiff (Subset.refl (multiplesInInterval T 11)) hCA)
  exact final_ramp_edge (r := 10) (v := n / 10) (Or.inl rfl) (by rw [he]; exact h11)
    (by omega) (by omega) (by rw [he]; exact ha)
    (by rw [show 10 + 1 = 11 by rfl]; omega) hC hCA (by omega)

theorem ninths_eleven_low {n T : ℕ} {A : Finset ℕ} (hd : 210 ∣ n)
    (hn : 10 ^ 20 ≤ n) (h11 : ¬ 11 ∣ n) (hT : T = n - 5 * n / 9 - 1)
    (hA : A ⊆ Icc 1 T) (ha : Avoids A n) (hs : T - n / 3 ≤ A.card)
    (hh : 10 ^ 16 * (multiplesInInterval T 11 \ A).card ≤ n) :
    A.card ≤ T - n / 3 + 4 := by
  have he := ninths_eleven_edge hd hn h11 hT ha hA (Subset.refl _) hs hh
  have h := final_eleven_upper (l := 4) (by omega) h11 (by omega) (Or.inl rfl)
    (by omega) (by omega) hA ha he
  norm_num [finalRampCount, sum_range_succ] at h
  omega

theorem ninths_eleven_high {n T : ℕ} {A : Finset ℕ} (hd : 210 ∣ n)
    (hn : 10 ^ 20 ≤ n) (h11 : ¬ 11 ∣ n) (hT : T = n - 5 * n / 9 - 1)
    (hA : A ⊆ Icc 1 (n - T - 1)) (ha : Avoids A n) (hs : T - n / 3 ≤ (A ∩ Icc 1 T).card)
    (hh : 10 ^ 16 * (multiplesInInterval T 11 \ (A ∩ Icc 1 T)).card ≤ n) :
    A.card ≤ n / 6 + 1 := by
  have he := ninths_eleven_edge hd hn h11 hT ha inter_subset_right inter_subset_left hs hh
  have h := final_eleven_upper (l := 5) (by omega) h11 (by omega) (Or.inr rfl)
    (by omega) (by omega) hA ha he
  have hf := ninths_eleven_floors (M := n - T - 1) hd h11 (by omega)
  omega

end Erdos361.Reciprocal
