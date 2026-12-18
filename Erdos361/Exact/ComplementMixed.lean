module

public import Erdos361.Exact.ComplementMixedEdge
import Erdos361.Exact.ComplementMixedCharge
import Erdos361.Exact.ComplementMixedCount
import Erdos361.Exact.OuterPairs

/-!
# The two residue classes at a complementary reciprocal

Starting the second progression below its usual boundary increases
the number of sites. Every extra site costs either a missing term in
the progression or an empty pair above the prefix.
-/

@[expose] public section

namespace Erdos361.Reciprocal

/-- When both progressions are dense, their joint contribution after
charging the empty pairs is at most the uncorrected interval count. -/
theorem complement_mixed {k : ℕ} (hk : 3 ≤ k) :
    ∃ K : ℕ, 0 < K ∧ ∀ {n D : ℕ} {A : Finset ℕ}, n = k * D → 2 ∣ n →
      Nat.Coprime n (k + 2) → A ⊆ Finset.Icc 1 (n - D) → Avoids A n →
      K * ((multiplesInInterval D (k + 2) \ A).card + 1) ≤ n →
      K * ((((Finset.Ioc (n / (k + 1)) D).filter
        (fun x => (k + 2) ∣ x + n)) \ A).card + 1) ≤ n →
      A.card ≤ n / 2 - D + 1 + D / (k + 1) := by
  obtain ⟨K, hK, hedge⟩ := complement_mixed_edge hk (4 * (k + 1) ^ 2)
  refine ⟨K, hK, ?_⟩
  intro n D A hn he hcop hA ha hholes hnear
  have hD : 0 < D := by
    by_contra! h
    rw [show D = 0 by omega, Nat.mul_zero] at hn
    have : 0 < n := (Nat.mul_pos hK (Nat.succ_pos _)).trans_le hholes
    omega
  have hn3 : 3 * D ≤ n := (Nat.mul_le_mul_right D hk).trans_eq hn.symm
  let C := A ∩ Finset.Icc 1 (D - 1)
  let E := C.filter (fun x => ¬ (k + 2) ∣ x)
  let H := (Finset.Ioc (D - 1) (n / 2)).filter (fun y => y ∉ A ∧ n - y ∉ A)
  have hp : A.card + H.card ≤ C.card + (n / 2 - (D - 1)) := outer_pairs
    (N := D - 1) (by omega) (by rwa [show n - (D - 1) - 1 = n - D by omega]) ha
  have hsub : C ⊆ multiplesInInterval (D - 1) (k + 2) ∪ E := by
    intro x hx
    by_cases hd : k + 2 ∣ x
    · obtain ⟨hx1, hxD⟩ := Finset.mem_Icc.mp (Finset.mem_inter.mp hx).2
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x / (k + 2), Finset.mem_Icc.mpr
        ⟨Nat.div_pos (Nat.le_of_dvd hx1 hd) (by omega), Nat.div_le_div_right hxD⟩,
        Nat.mul_div_cancel' hd⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, hd⟩)
  have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [multiplesInInterval_card _ (show 0 < k + 2 by omega)] at hc
  rcases E.eq_empty_or_nonempty with he | hE
  · rw [he, Finset.card_empty] at hc
    have := (Nat.div_le_div_right (c := k + 2) (Nat.sub_le D 1)).trans
      (Nat.div_le_div_left (show k + 1 ≤ k + 2 by omega) (by omega))
    omega
  have hclass (x : ℕ) (hx : x ∈ E) :
      (k + 2) ∣ x + n ∧ n * (4 * (k + 1) ^ 2) ≤ 4 * (k + 1) ^ 2 * (k + 1) * x + n := by
    obtain ⟨hxC, hxdiv⟩ := Finset.mem_filter.mp hx
    obtain ⟨hxA, hxI⟩ := Finset.mem_inter.mp hxC
    exact hedge hn hcop ha hholes hnear x (Finset.mem_inter.mpr
      ⟨hxA, Finset.Icc_subset_Icc_right (Nat.sub_le D 1) hxI⟩) hxdiv
  let t := E.min' hE
  let Z := (Finset.Icc t (D - 1)).filter (fun x => k + 2 ∣ x + n)
  have ht : t ∈ E := E.min'_mem hE
  obtain ⟨hta, htD⟩ := Finset.mem_inter.mp (Finset.mem_filter.mp ht).1
  obtain ⟨hdiv, hsmall⟩ := hclass t ht
  have hcount := complement_mixed_count hk hn htD hdiv
  obtain ⟨h, he⟩ := he
  have hcharge := complement_mixed_charge hk hn he hcop htD hta hdiv ha hsmall
  have hEZ : E ⊆ Z ∩ A := by
    intro x hx
    obtain ⟨hxA, hxI⟩ := Finset.mem_inter.mp (Finset.mem_filter.mp hx).1
    exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨E.min'_le _ hx, (Finset.mem_Icc.mp hxI).2⟩, (hclass x hx).1⟩, hxA⟩
  have hle := Finset.card_le_card hEZ
  have hsplit := Finset.card_sdiff_add_card_inter Z A
  have hfinal : (D - 1) / (k + 2) + Z.card ≤ D / (k + 1) + ((Z \ A).card + H.card) :=
    hcount.trans (Nat.add_le_add_left hcharge _)
  omega

end Erdos361.Reciprocal
