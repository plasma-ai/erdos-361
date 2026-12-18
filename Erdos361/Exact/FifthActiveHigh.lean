module

public import Erdos361.Exact.BandHighBoundary
import Erdos361.Exact.BandCountMiddle
import Erdos361.Exact.BandHighLow
import Erdos361.Exact.BandHighSplit
import Erdos361.Exact.OuterPairs

/-!
# Complementary bound from a dense active interval

A low term x charges the chosen sites in the last x positions of
the prefix to empty pairs. A competitive set therefore has no low
term of size comparable to the width of the active interval. This
leaves room for the boundary count even at the join.
-/

@[expose] public section

namespace Erdos361.Reciprocal

private theorem fifth_active_room {n N B : ℕ} (hl : 4 * n ≤ 21 * (N + 1))
    (hu : 5 * N ≤ n) (hn : 100000000 ≤ n) (hB : 100000 * B ≤ n) :
    N + 2 * (n - 5 * N + B) + 2 * B ≤ 2 * (n / 6) ∧
    N + 2 * (n - 5 * N + B) ≤ n / 2 ∧
    (5 + 1) * B + B ≤ n / (5 + 1) ∧
    n / (5 + 1) + 5 * B + 5 ≤ N - n / 100 := by
  omega

/-- At the join the reflected endpoint uses N = 4n / 21 - 1. -/
theorem fifth_active_upper_high {n N : ℕ} {A : Finset ℕ} (hd : 420 ∣ n)
    (hl : 4 * n ≤ 21 * (N + 1)) (hu : 5 * N ≤ n)
    (hA : A ⊆ Finset.Icc 1 (n - N - 1)) (ha : Avoids A n)
    (hholes : 100000000 * ((Finset.Ioc (n / 6) N \ A).card + 1) ≤ n)
    (hextra : 100000000 * (A ∩ Finset.Icc 1 (n / 6)).card ≤ n) :
    A.card ≤ n / 2 - n / 6 + 1 := by
  let u := n / 6
  let H := (Finset.Ioc u N \ A).card
  let B := 5 * (5 * (H + 5) + 2)
  let z := n - 5 * N
  let W := N + 2 * (z + B)
  let S := n / 100
  have hB : 100000 * B ≤ n := by
    change 100000000 * (H + 1) ≤ n at hholes
    unfold B
    omega
  have heven : n = 2 * (n / 2) := by omega
  have hH : H = N - u - (A ∩ Finset.Ioc u N).card := by
    have hcount := Finset.card_sdiff_add_card_inter (Finset.Ioc u N) A
    rw [Nat.card_Ioc, Finset.inter_comm] at hcount
    unfold H
    omega
  obtain ⟨hW, hh, hsmall, hwide⟩ := fifth_active_room hl hu (by omega) hB
  change W + 2 * B ≤ 2 * u at hW
  change W ≤ n / 2 at hh
  have hN : N < W := by unfold W B; omega
  have hgap := band_high_gap (k := 5) (by decide) (by unfold u; omega)
    (show n = 5 * N + z by unfold z; omega) ha hH (B := B) rfl W hW
  have hlow (x : ℕ) (hx : x = 0 ∨ x ∈ A) (hsmall : x ≤ z + B) :=
    band_high_low heven hx (N := N) (by unfold z at hsmall; omega)
      (by unfold B; omega) (by unfold W; omega) hh ha hgap
  by_contra! hlarge
  have hpairs := outer_pairs (N := N) (by omega) hA ha
  have hprefix : A ∩ Finset.Icc 1 N ⊆ A ∩ Finset.Icc 1 u ∪ Finset.Ioc u N := by
    intro x hx
    obtain ⟨hxA, hxN⟩ := Finset.mem_inter.mp hx
    obtain ⟨hx1, hxn⟩ := Finset.mem_Icc.mp hxN
    rcases le_or_gt x u with hl | hr
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hxA, Finset.mem_Icc.mpr ⟨hx1, hl⟩⟩)
    · exact Finset.mem_union_right _ (Finset.mem_Ioc.mpr ⟨hr, hxn⟩)
  have hsize := (Finset.card_le_card hprefix).trans (Finset.card_union_le _ _)
  rw [Nat.card_Ioc] at hsize
  have hsep (x : ℕ) (hx : x ∈ A) (hxS : S < x) : u < x + B := by
    by_cases hxz : z + B ≤ x
    · exact band_no_intermediate (k := 5) (by decide) (by unfold u; omega)
        (by unfold z; omega) ha hx hH rfl hxz
    have htail := (hlow x (Or.inr hx) (le_of_not_ge hxz)).trans
      (Finset.card_le_card (Finset.monotone_filter_left _ (show Finset.Ioo N W ⊆
        Finset.Ioc N (n / 2) from fun y hy =>
          Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioo.mp hy).1,
            (Finset.mem_Ioo.mp hy).2.le.trans hh⟩)))
    have hmiss : Finset.Ioc (N - S) N \ A ⊆ Finset.Ioc u N \ A := by
      apply Finset.sdiff_subset_sdiff _ (Finset.Subset.refl _)
      exact Finset.Ioc_subset_Ioc (by unfold S u; omega) le_rfl
    have hsel : Finset.Ioc (N - S) N ∩ A ⊆ A ∩ Finset.Ioc (N - x) N := by
      rw [Finset.inter_comm]
      exact Finset.inter_subset_inter (Finset.Subset.refl _)
        (Finset.Ioc_subset_Ioc (by omega) le_rfl)
    have htotal := Finset.card_sdiff_add_card_inter (Finset.Ioc (N - S) N) A
    rw [Nat.card_Ioc] at htotal
    have := Finset.card_le_card hmiss
    have := Finset.card_le_card hsel
    unfold S u at *
    omega
  apply hlarge.not_ge
  apply band_high_split (S := S) heven hN hh
    (by unfold S; omega) hA ha
  · intro x hx hsmall
    by_cases hxz : x ≤ z + B
    · exact hlow x hx hxz
    rcases hx with rfl | hx
    · omega
    have := band_no_intermediate (k := 5) (by decide) (by unfold u; omega)
      (show n ≤ 5 * N + z by unfold z; omega) ha hx hH (B := B) rfl (by omega)
    unfold S u at *
    omega
  · intro V hV _
    apply band_high_boundary (k := 5) (by decide) rfl heven _
      hsmall (hwide.trans hV) hW ha hsep
    simp [show n % 6 = 0 by omega]

end Erdos361.Reciprocal
