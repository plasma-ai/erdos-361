module

public import Erdos361.Exact.OuterActiveRoom
import Erdos361.Exact.OuterOddLowBottom
import Erdos361.Exact.OuterOddLowPrefix
import Erdos361.Exact.OuterOddLowTop
import Mathlib.Tactic.Ring

/-!
# The odd progression below half at the common join

A surplus of even terms supplies a short sum whose complement
is realized by odd terms above V. The cost of the missing odd sites
cancels when the two parts of the progression are counted together.
-/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

private theorem outer_odd_low_room {k D T H R : ℕ}
    (hT : 1000 * (k + 2) * T ≤ D) (hH : 10 * (k + 2) * ((k + 2) * (R + k + 2)) ≤ T)
    (hr : H ≤ R) :
    1000 * (k + 2) * ((k + 2) * (H + k + 2)) ≤ D ∧
    1000 * (k + 2) ^ 2 ≤ D ∧ T ≤ D / (10 * (k + 2)) ∧ T ≤ D / 10 := by
  have h₁ : 1000 * T ≤ D :=
    (Nat.mul_le_mul_right T (show 1000 ≤ 1000 * (k + 2) by omega)).trans hT
  have h₂ := (Nat.mul_le_mul_left (10 * (k + 2))
    (Nat.mul_le_mul_left (k + 2) (show H + k + 2 ≤ R + k + 2 by omega))).trans hH
  rw [Nat.mul_assoc 10] at h₂
  have h₃ : 1000 * (k + 2) * ((k + 2) * (H + k + 2)) ≤ D := by
    rw [Nat.mul_assoc 1000]
    omega
  refine ⟨h₃, ?_, ?_, by omega⟩
  · rw [pow_two, ← Nat.mul_assoc]
    exact (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by omega))).trans h₃
  · apply (Nat.le_div_iff_mul_le (by omega)).mpr
    rw [Nat.mul_comm T]
    exact (Nat.mul_le_mul_right T (show 10 * (k + 2) ≤ 1000 * (k + 2) by omega)).trans hT

private theorem outer_odd_low_cost {k n D V M H : ℕ} {A : Finset ℕ}
    (hk : 6 ≤ k) (hke : 2 ∣ k) (hv : 2 ∣ V) (hM : M = V + D)
    (hn : n = k * M + 2 * D) (hA : A ⊆ Icc 1 M) (ha : Avoids A n)
    (hH : H = ((Ioc V M).filter (fun x => x % 2 = 1) \ A).card)
    (hD : 1000 * (k + 2) * ((k + 2) * (H + k + 2)) ≤ D)
    (he : ∀ x ∈ A, x % 2 = 0 → x ≤ 2 * D + D / 10) :
    (A.filter (fun x => x % 2 = 0)).card + k + 3 <
      triangularInverse (2 * D + (k - 1) * k / 2 - 1) + H := by
  let E := A.filter fun x => x % 2 = 0
  have hE : E ⊆ Icc 1 (2 * D + D / 10) := by
    intro x hx
    obtain ⟨hx, h₀⟩ := mem_filter.mp hx
    exact mem_Icc.mpr ⟨(mem_Icc.mp (hA hx)).1, he x hx h₀⟩
  have he' : ∀ x ∈ E, x % 2 = 0 := fun _ hx => (mem_filter.mp hx).2
  by_contra! h
  obtain ⟨S, hS, hz, hl, hu⟩ := outer_odd_low_prefix hk hD hE he' h
  obtain ⟨B, hB, hsum⟩ := outer_odd_low_top hk hke hv hM hn hH hD hz hl hu
  have hdis : Disjoint B S := by
    refine disjoint_left.mpr fun x hx hy => ?_
    have := (mem_filter.mp (mem_inter.mp (hB hx)).2).2
    have := he' x (hS hy)
    omega
  apply ha (B ∪ S) (mem_powerset.mpr (union_subset (hB.trans inter_subset_left)
    (hS.trans (filter_subset _ _))))
  rwa [sum_union hdis]

private theorem outer_odd_low_count {D V M : ℕ} {A : Finset ℕ}
    (hv : 2 ∣ V) (hM : M = V + D) (hA : A ⊆ Icc 1 M) :
    A.card + ((Ioc V M).filter (fun x => x % 2 = 1) \ A).card ≤
      (A.filter (fun x => x % 2 = 0)).card +
      (A.filter (fun x => x ≤ V ∧ x % 2 = 1)).card + (D + 1) / 2 := by
  let E := A.filter fun x => x % 2 = 0
  let B := A.filter fun x => x ≤ V ∧ x % 2 = 1
  let O := (Ioc V M).filter fun x => x % 2 = 1
  have hO : O.card ≤ (Ioc (V / 2) ((M + 1) / 2)).card := by
    apply card_le_card_of_injOn (fun x : ℕ => (x + 1) / 2)
    · intro x hx
      obtain ⟨hx, ho⟩ := mem_filter.mp hx
      have := mem_Ioc.mp hx
      change (x + 1) / 2 ∈ Ioc (V / 2) ((M + 1) / 2)
      exact mem_Ioc.mpr ⟨by omega, by omega⟩
    intro x hx y hy heq
    have := (mem_filter.mp hx).2
    have := (mem_filter.mp hy).2
    dsimp at heq
    omega
  rw [Nat.card_Ioc] at hO
  have hcover : A ⊆ E ∪ B ∪ (O ∩ A) := by
    intro x hx
    have := mem_Icc.mp (hA hx)
    simp only [E, B, O, mem_union, mem_inter, mem_filter, hx, true_and, and_true, mem_Ioc]
    omega
  have hc := (card_le_card hcover).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  have := card_sdiff_add_card_inter O A
  change A.card + (O \ A).card ≤ E.card + B.card + (D + 1) / 2
  omega

theorem outer_odd_low {k n U V D M T : ℕ} {A : Finset ℕ}
    (hk : 6 ≤ k) (hke : 2 ∣ k) (hn : n = (k + 2) * U) (hu : U = (k + 1) * D)
    (hv : V = U + D) (hM : M = U + 2 * D) (hA : A ⊆ Icc 1 M) (ha : Avoids A n)
    (hT : 1000 * (k + 2) * T ≤ D)
    (hH : 10 * (k + 2) * ((k + 2) * (((Ioc U M).filter (fun x => x % 2 = 1) \ A).card +
      k + 2)) ≤ T)
    (ho : ∀ x ∈ A, x ≤ M → x % 2 = 1 → U ≤ x + T)
    (he : ∀ x ∈ A, x ≤ M → x % 2 = 0 → x ≤ 2 * D + T) :
    A.card ≤ outerActiveLow k M n := by
  let H := ((Ioc V M).filter (fun x => x % 2 = 1) \ A).card
  have hr : H ≤ ((Ioc U M).filter (fun x => x % 2 = 1) \ A).card :=
    card_le_card (sdiff_subset_sdiff (filter_subset_filter _
      (Ioc_subset_Ioc_left (by omega : U ≤ V))) (Subset.refl _))
  obtain ⟨hD, hD', hT₁, hT₂⟩ := outer_odd_low_room hT hH hr
  have hV : V = (k + 2) * D := by rw [hv, hu]; ring
  have hd : 2 ∣ V := by rw [hV]; exact dvd_mul_of_dvd_left (by omega) _
  have hj : M = V + D := by omega
  have hz : n = k * M + 2 * D := by rw [hn, hM, hu]; ring
  have hdiv : n / (k + 1) = V := by
    rw [show n = V * (k + 1) by rw [hn, hV, hu]; ring, Nat.mul_div_cancel _ (by omega)]
  have hcost := outer_odd_low_cost hk hke hd hj hz hA ha (H := H) rfl hD
    (fun x hx he' => (he x hx (mem_Icc.mp (hA hx)).2 he').trans (Nat.add_le_add_left hT₂ _))
  have hbottom := outer_odd_low_bottom (A := A) hk hke hD' (by rwa [← hu, ← hn])
    (fun x hx ho' => by
      rw [← hu]
      exact (ho x hx (mem_Icc.mp (hA hx)).2 ho').trans (Nat.add_le_add_left hT₁ _))
  rw [← hV] at hbottom
  have hcount := outer_odd_low_count hd hj hA
  rw [outerActiveLow, hdiv, show n - k * M = 2 * D by omega]
  omega

end Erdos361.Reciprocal
