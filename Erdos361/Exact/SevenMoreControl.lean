module

public import Erdos361.Exact.SevenMoreRank
import Erdos361.Exact.SevenLabels
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Forcing the active labels from six representatives

For each selected term of label j take 6 - j other terms of label
one near n / 6. The remaining deficit is a multiple of seven. It
must be small, or the prefix multiples would complete the sum.
-/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

private theorem seven_more_gap {A : Finset ℕ} {N n x : ℕ}
    (h7 : ¬ 7 ∣ n) (hl : 7 * n ≤ 20 * N) (ha : Avoids A n)
    (hnear : 6 ≤ ((A.filter fun x => 7 ∣ x + n).filter (· ≤ n / 6 + n / 10000)).card)
    (hholes : 1000000 * ((multiplesInInterval N 7 \ A).card + 100) ≤ n)
    (hx : x ∈ A) (hx7 : ¬ 7 ∣ x) (m : ℕ) (hm : m ≤ 5) (hd : 7 ∣ x + (6 - m) * n) :
    9999 * n < 10000 * (x + m * (n / 6 + n / 10000)) := by
  let T := (A.filter fun x => 7 ∣ x + n).filter (· ≤ n / 6 + n / 10000)
  change 6 ≤ T.card at hnear
  have hpred := pred_card_le_card_erase (s := T) (a := x)
  obtain ⟨D, hD, hcard⟩ := exists_subset_card_eq (show m ≤ (T.erase x).card by omega)
  have hDT := hD.trans (erase_subset _ _)
  have hnot : x ∉ D := fun h => (mem_erase.mp (hD h)).1 rfl
  have hsub := hDT.trans (filter_subset _ _)
  have hout (z : ℕ) (hz : ¬ 7 ∣ z) : z ∉ multiplesInInterval N 7 := by
    intro h
    obtain ⟨i, _, rfl⟩ := mem_image.mp h
    exact hz (dvd_mul_right _ _)
  have hB : insert x D ⊆ A \ multiplesInInterval N 7 := by
    refine insert_subset (mem_sdiff.mpr ⟨hx, hout _ hx7⟩) ?_
    intro z hz
    obtain ⟨hzA, hzd⟩ := mem_filter.mp (hsub hz)
    exact mem_sdiff.mpr ⟨hzA, hout _ (by omega)⟩
  have hsum : ∑ b ∈ D, b ≤ m * (n / 6 + n / 10000) := by
    simpa only [smul_eq_mul, hcard] using sum_le_card_nsmul D (fun b => b)
      (n / 6 + n / 10000) (fun _ hb => (mem_filter.mp (hDT hb)).2)
  have hs : 7 ∣ ∑ b ∈ D, (b + n) := dvd_sum fun b hb => (mem_filter.mp (hsub hb)).2
  rw [sum_add_distrib, sum_const, smul_eq_mul, hcard] at hs
  have hhit : 7 ∣ x + (∑ b ∈ D, b) + 6 * n := by
    have hmul : (6 - m) * n + m * n = 6 * n := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    rw [← hmul, add_add_add_comm]
    exact dvd_add hd hs
  by_contra! h
  apply forbid_deficit_of_multiples (k := 3) (by decide) ha hB
  · rw [sum_insert hnot]
    omega
  · rw [sum_insert hnot]
    omega
  · omega
  · rw [sum_insert hnot]
    omega

/-- At both cutoffs only the active classes occur. Each term
is within the permitted slack below its class threshold. -/
theorem seven_more_shape {A : Finset ℕ} {N M n : ℕ} (h6 : 6 ∣ n) (h7 : ¬ 7 ∣ n)
    (hl : 7 * n ≤ 20 * N) (hu : 100 * (N + 1) ≤ 49 * n) (hM : M = N ∨ M = n - N - 1)
    (hA : A ⊆ Icc 1 M) (ha : Avoids A n)
    (hnear : 6 ≤ ((A.filter fun x => 7 ∣ x + n).filter (· ≤ n / 6 + n / 10000)).card)
    (hholes : 1000000 * ((multiplesInInterval N 7 \ A).card + 100) ≤ n) :
    SevenMoreShape M n A := by
  intro x hx
  by_cases hx7 : 7 ∣ x
  · exact Or.inl hx7
  have hgap := seven_more_gap h7 hl ha hnear hholes hx hx7
  have hxM := (mem_Icc.mp (hA hx)).2
  rcases seven_label h7 hx7 with h | h | h | h | h | h
  · have := hgap 5 (by decide) h
    exact Or.inr (Or.inl ⟨by simpa using h, by omega⟩)
  · have := hgap 4 (by decide) h
    exact Or.inr (Or.inr (Or.inl ⟨h, by omega⟩))
  · have := hgap 3 (by decide) h
    exact Or.inr (Or.inr (Or.inr ⟨by omega, h, by omega⟩))
  · have := hgap 2 (by decide) h
    omega
  · have := hgap 1 (by decide) h
    omega
  · have := hgap 0 (by decide) h
    omega

end Erdos361.Reciprocal
