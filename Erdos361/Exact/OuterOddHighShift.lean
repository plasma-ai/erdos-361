module

public import Erdos361.Exact.BandHighMiddleChain
import Erdos361.Exact.OuterOddDense

/-!
# Empty pairs above the odd progression at the join

Shift the chosen odd terms of the last v sites by the even term v.
Shifting the later chosen odd terms at the same time counts all
starts without having to choose a representative in each residue.
-/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

/-- At and beyond U + 9D/2, the complement of each odd terminal site
is a sum of k - 1 distinct odd prefix terms. -/
private theorem outer_odd_terminal {k n U D N T y : ℕ} {A : Finset ℕ}
    (hk : 6 ≤ k) (hke : 2 ∣ k) (hn : n = (k + 2) * U) (hu : U = (k + 1) * D)
    (hN : N + 1 = U + 2 * D) (ha : Avoids A n) (hd : 1000 * T ≤ D)
    (hH : 10 * (k + 2) * ((k + 2) *
      (((Ioc U N).filter (fun x => x % 2 = 1) \ A).card + k + 2)) ≤ T)
    (ho : y % 2 = 1) (hl : 2 * U + 9 * D ≤ 2 * y) (hr : 4 * y + D ≤ 8 * U) : y ∉ A := by
  have hkT : k + 2 ≤ T := by
    refine le_trans ?_ hH
    refine le_trans ?_ (Nat.le_mul_of_pos_left _ (by omega))
    refine le_trans ?_ (Nat.le_mul_of_pos_left _ (by omega))
    omega
  have hkU : n = (k - 1) * U + 3 * U := by
    rw [← Nat.add_mul, show k - 1 + 3 = k + 2 by omega, hn]
  have hkD : U = (k - 1) * D + 2 * D := by
    rw [← Nat.add_mul, show k - 1 + 2 = k + 1 by omega, hu]
  have hkN : (k - 1) * N + (k - 1) = (k - 1) * U + 2 * ((k - 1) * D) := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one N, hN, Nat.mul_add, Nat.mul_left_comm]
  have he : 2 ∣ n := by
    rw [hn]
    exact (dvd_add hke (dvd_refl 2)).trans (dvd_mul_right _ _)
  have hU := (Nat.mul_le_mul_right D (show 7 ≤ k + 1 by omega)).trans_eq hu.symm
  obtain ⟨S, hs, _, hsum⟩ := outer_odd_dense (j := k - 1) (y := n - y)
    hH (by omega) (by omega) (by omega) (by omega) (by omega)
  have hnot : y ∉ S := by
    intro h
    have := mem_Ioc.mp (mem_filter.mp (mem_inter.mp (hs h)).2).1
    omega
  intro h
  apply ha (insert y S) (mem_powerset.mpr (insert_subset h (hs.trans inter_subset_left)))
  rw [sum_insert hnot, hsum]
  omega

/-- Every chosen odd term in the last v sites costs one empty pair
below the region charged to the lower boundary. -/
theorem outer_odd_high_shift {k n U D N T v : ℕ} {A : Finset ℕ}
    (hk : 6 ≤ k) (hke : 2 ∣ k) (hn : n = (k + 2) * U) (hu : U = (k + 1) * D)
    (hN : N + 1 = U + 2 * D) (ha : Avoids A n) (hT : 1000 * (k + 2) * T ≤ D)
    (hH : 10 * (k + 2) * ((k + 2) *
      (((Ioc U N).filter (fun x => x % 2 = 1) \ A).card + k + 2)) ≤ T)
    (hv : v ∈ A) (hve : v % 2 = 0) (hv0 : 0 < v) (hvb : v ≤ 2 * D + T) :
    ((A ∩ Ioc (N - v) N).filter (fun x => x % 2 = 1)).card ≤
      ((Ioc N (n / 2)).filter (fun x => 4 * x + D ≤ 8 * U ∧ x ∉ A ∧ n - x ∉ A)).card := by
  let E := (A ∩ Ioc (N - v) N).filter (fun x => x % 2 = 1)
  let C := A.filter (fun x => N < x ∧ x % 2 = 1 ∧ 2 * x < 2 * U + 9 * D)
  let H := (Ioc N (n / 2)).filter (fun x => 4 * x + D ≤ 8 * U ∧ x ∉ A ∧ n - x ∉ A)
  have hd : 1000 * T ≤ D := by
    rw [Nat.mul_assoc] at hT
    exact (Nat.mul_le_mul_left 1000 (Nat.le_mul_of_pos_left T (by omega))).trans hT
  have hU := (Nat.mul_le_mul_right D (show 7 ≤ k + 1 by omega)).trans_eq hu.symm
  have hn' := (Nat.mul_le_mul_right U (show 8 ≤ k + 2 by omega)).trans_eq hn.symm
  have hsub : (E ∪ C).image (· + v) ⊆ C ∪ H := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    obtain ⟨hxA, ho, hl, hr⟩ : x ∈ A ∧ x % 2 = 1 ∧ N < x + v ∧ 2 * x < 2 * U + 9 * D := by
      rcases mem_union.mp hx with h | h
      · obtain ⟨hi, ho⟩ := mem_filter.mp h
        obtain ⟨hxA, hi⟩ := mem_inter.mp hi
        have := mem_Ioc.mp hi
        exact ⟨hxA, ho, by omega, by omega⟩
      · obtain ⟨hxA, hl, ho, hr⟩ := mem_filter.mp h
        exact ⟨hxA, ho, by omega, hr⟩
    have hbound : 4 * (x + v) + D ≤ 8 * U := by omega
    have hodd : (x + v) % 2 = 1 := by omega
    by_cases hm : x + v ∈ A
    · refine mem_union_left _ (mem_filter.mpr ⟨hm, hl, hodd, ?_⟩)
      exact lt_of_not_ge fun h => outer_odd_terminal hk hke hn hu hN ha hd hH hodd h hbound hm
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hl, by omega⟩, hbound, hm,
        band_high_three ha hv hxA (by omega) (by omega) (by omega)⟩)
  have hdis : Disjoint E C := by
    refine disjoint_left.mpr fun x hx hy => ?_
    exact (mem_filter.mp hy).2.1.not_ge (mem_Ioc.mp (mem_inter.mp (mem_filter.mp hx).1).2).2
  have hcard := (card_le_card hsub).trans (card_union_le C H)
  have hinj : Function.Injective (fun x : ℕ => x + v) := fun _ _ h => Nat.add_right_cancel h
  rw [card_image_of_injective _ hinj, card_union_of_disjoint hdis] at hcard
  change E.card ≤ H.card
  omega

end Erdos361.Reciprocal
