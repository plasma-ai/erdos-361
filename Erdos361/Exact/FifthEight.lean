module

public import Erdos361.Exact.CriticalMultiples
import Erdos361.Exact.ResidueUpper
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# The multiples of eight on the fifth band

The target is four modulo eight. A shortest subset reaching its
residue has at most four terms, so the prefix multiples can fill
its deficit even when the cutoff is as large as one fifth.
-/

@[expose] public section

namespace Erdos361.Reciprocal

private theorem fifth_even_block {B : Finset ℕ} (h : 2 ≤ B.card) :
    ∃ D ⊆ B, 0 < D.card ∧ D.card ≤ 2 ∧ 2 ∣ ∑ x ∈ D, x := by
  obtain ⟨x, hx, y, hy, hne⟩ := Finset.one_lt_card.mp h
  by_cases hx2 : 2 ∣ x
  · exact ⟨{x}, Finset.singleton_subset_iff.mpr hx, by simp, by simp, by simpa⟩
  by_cases hy2 : 2 ∣ y
  · exact ⟨{y}, Finset.singleton_subset_iff.mpr hy, by simp, by simp, by simpa⟩
  refine ⟨{x, y}, Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy),
    by rw [Finset.card_pair hne]; decide, (Finset.card_pair hne).le, ?_⟩
  rw [Finset.sum_pair hne]
  omega

/-- One of two disjoint even blocks, or their union, has sum
divisible by four. -/
private theorem fifth_four_block {B : Finset ℕ} (h : 4 ≤ B.card) :
    ∃ D ⊆ B, 0 < D.card ∧ D.card ≤ 4 ∧ 4 ∣ ∑ x ∈ D, x := by
  obtain ⟨D, hD, hd, hd', hs⟩ := fifth_even_block (show 2 ≤ B.card by omega)
  by_cases h4 : 4 ∣ ∑ x ∈ D, x
  · exact ⟨D, hD, hd, by omega, h4⟩
  obtain ⟨E, hE, he, he', ht⟩ := fifth_even_block
    (show 2 ≤ (B \ D).card by rw [Finset.card_sdiff_of_subset hD]; omega)
  have hEB := hE.trans Finset.sdiff_subset
  by_cases h4' : 4 ∣ ∑ x ∈ E, x
  · exact ⟨E, hEB, he, by omega, h4'⟩
  have hdis : Disjoint D E :=
    Finset.disjoint_left.mpr fun _ hx hy => (Finset.mem_sdiff.mp (hE hy)).2 hx
  refine ⟨D ∪ E, Finset.union_subset hD hEB, ?_⟩
  rw [Finset.card_union_of_disjoint hdis, Finset.sum_union hdis]
  omega

/-- A block divisible by four already reaches the required residue
or may be discarded without changing the sum modulo eight. -/
private theorem fifth_eight_shorten {n : ℕ} {B : Finset ℕ} (hd : 420 ∣ n) (h8 : ¬ 8 ∣ n)
    (hmod : (∑ x ∈ B, x) ≡ n [MOD 8]) :
    ∃ D ⊆ B, D.card ≤ 4 ∧ (∑ x ∈ D, x) ≡ n [MOD 8] := by
  induction B using Finset.strongInductionOn with
  | _ B ih =>
    by_cases h : B.card ≤ 4
    · exact ⟨B, Finset.Subset.rfl, h, hmod⟩
    obtain ⟨D, hD, hd0, hd4, hs⟩ := fifth_four_block (show 4 ≤ B.card by omega)
    by_cases hdiv : 8 ∣ ∑ x ∈ D, x
    · have hlt : B \ D ⊂ B := by
        refine ⟨Finset.sdiff_subset, fun hback => ?_⟩
        have hle := Finset.card_le_card hback
        rw [Finset.card_sdiff_of_subset hD] at hle
        omega
      have hrem : (∑ x ∈ B \ D, x) ≡ n [MOD 8] := by
        rw [← Finset.sum_sdiff hD] at hmod
        unfold Nat.ModEq at hmod ⊢
        omega
      obtain ⟨E, hE, he⟩ := ih _ hlt hrem
      exact ⟨E, hE.trans Finset.sdiff_subset, he⟩
    · exact ⟨D, hD, hd4, by unfold Nat.ModEq; omega⟩

/-- Seven nonmultiples in the lower portion would supply four or
fewer terms whose deficit can be completed by the prefix multiples. -/
theorem fifth_eight_few {n N : ℕ} {A C : Finset ℕ}
    (hd : 420 ∣ n) (h8 : ¬ 8 ∣ n) (hn : 100000000 ≤ n) (hl : n / 6 ≤ N)
    (ha : Avoids A n) (hholes : 100000000 * ((multiplesInInterval N 8 \ A).card + 1) ≤ n)
    (hC : C ⊆ A) (hx : ∀ x ∈ C, ¬ 8 ∣ x ∧ 100 * x ≤ 23 * n) :
    C.card ≤ 6 := by
  have hq : 8 = leastNondivisor n := by
    refine le_antisymm (le_of_not_gt fun h => ?_)
      (le_of_not_gt fun h => h8 (dvd_of_lt_leastNondivisor (by decide) h))
    have hlo := two_le_leastNondivisor n
    apply leastNondivisor_not_dvd (by omega : 0 < n)
    exact dvd_trans (by interval_cases leastNondivisor n <;> decide : leastNondivisor n ∣ 420) hd
  apply nonmultiples_card_le hq (fun x h => (hx x h).1)
  intro B hB _ hmod
  obtain ⟨D, hD, hcard, hsum⟩ := fifth_eight_shorten hd h8 hmod
  have hDC := hD.trans hB
  have hsub : D ⊆ A \ multiplesInInterval N 8 := by
    intro x hxD
    refine Finset.mem_sdiff.mpr ⟨hC (hDC hxD), fun h => ?_⟩
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
    exact (hx _ (hDC hxD)).1 (dvd_mul_right _ i)
  have hle := Finset.sum_le_sum (fun x hxD => (hx x (hDC hxD)).2)
  rw [← Finset.mul_sum, Finset.sum_const, smul_eq_mul] at hle
  have hbound := hle.trans (Nat.mul_le_mul_right _ hcard)
  apply forbid_deficit_of_multiples (k := 8) (by decide) ha hsub
  · exact (Nat.modEq_iff_dvd' (by omega : (∑ x ∈ D, x) ≤ n)).mp hsum
  · have hgap : n ≤ 100 * (n - (∑ x ∈ D, x)) := by omega
    linarith only [hholes, hgap, Nat.zero_le (multiplesInInterval N 8 \ A).card]
  · omega
  · omega

/-- The six possible exceptions are in addition to the prefix multiples. -/
theorem fifth_eight_upper {n N : ℕ} {A : Finset ℕ}
    (hd : 420 ∣ n) (h8 : ¬ 8 ∣ n) (hn : 100000000 ≤ n) (hl : n / 6 ≤ N)
    (hu : 5 * N ≤ n) (hA : A ⊆ Finset.Icc 1 N) (ha : Avoids A n)
    (hholes : 100000000 * ((multiplesInInterval N 8 \ A).card + 1) ≤ n) :
    A.card ≤ N / 8 + 6 := by
  have hfew : (A \ multiplesInInterval N 8).card ≤ 6 := by
    apply fifth_eight_few hd h8 hn hl ha hholes Finset.sdiff_subset
    intro x hx
    obtain ⟨hxA, hnot⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨hx1, hxN⟩ := Finset.mem_Icc.mp (hA hxA)
    refine ⟨fun h => hnot ?_, by omega⟩
    exact Finset.mem_image.mpr ⟨x / 8, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
      Nat.mul_div_cancel' h⟩
  have h : A.card ≤ (A \ multiplesInInterval N 8).card + (multiplesInInterval N 8).card :=
    Finset.card_le_card_sdiff_add_card
  rw [multiplesInInterval_card N (by decide)] at h
  omega

end Erdos361.Reciprocal
