module

public import Erdos361.Exact.TenSplit
import Erdos361.Exact.TenRank
import Erdos361.Exact.RestrictedSum

/-!
# Sums near the left endpoints at seven tenths

The partitions 2 + 4 + 5 and 1 + 5 + 5 constrain counts in
the lower pieces of the bands. Pairs supply the sums transferred
from smaller labels to the fourth and fifth bands.
-/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

/-- An avoiding set must fall short of the three-band rank threshold. -/
theorem ten_high_left_rank {A X Y Z : Finset ℕ} {a b c U V W i j k n : ℕ}
    (ha : Avoids A n) (hx : X ⊆ A ∩ Icc a U) (hy : Y ⊆ A ∩ Icc b V)
    (hz : Z ⊆ A ∩ Icc c W) (hpos : 0 < a) (hab : U < b) (hbc : V < c)
    (hi : 0 < i) (hj : 0 < j) (hiX : i ≤ X.card) (hjY : j ≤ Y.card) (hkZ : k ≤ Z.card)
    (hu : n ≤ i * a + j * b + k * c + min (U - a) (V - b)) :
    n < i * (U - X.card) + i * (i + 1) / 2 + (j * (V - Y.card) + j * (j + 1) / 2) +
      (k * (W - Z.card) + k * (k + 1) / 2) := by
  by_contra! h
  have hX := hx.trans inter_subset_right
  have hY := hy.trans inter_subset_right
  have hZ := hz.trans inter_subset_right
  obtain ⟨P, hp, Q, hq, R, hr, _, _, _, heq⟩ :=
    ten_rank hX hY hZ hpos (by omega) (by omega) hi hj hiX hjY hkZ h hu
  have hV := card_le_card hY
  rw [Nat.card_Icc] at hV
  have h₁ (x : ℕ) (h : x ∈ P) := mem_Icc.mp (hX (hp h))
  have h₂ (y : ℕ) (h : y ∈ Q) := mem_Icc.mp (hY (hq h))
  have h₃ (z : ℕ) (h : z ∈ R) := mem_Icc.mp (hZ (hr h))
  apply ten_no_sum ha (empty_subset _) ((hp.trans hx).trans inter_subset_left)
    ((hq.trans hy).trans inter_subset_left) ((hr.trans hz).trans inter_subset_left)
    (by simp) (by simp) (by simp)
    (fun x m y l => by have := h₁ x m; have := h₂ y l; omega)
    (fun x m z l => by have := h₁ x m; have := h₃ z l; omega)
    (fun y m z l => by have := h₂ y m; have := h₃ z l; omega)
  simpa only [sum_empty, zero_add] using heq

/-- Two different labels supply a whole interval of sums. -/
theorem ten_high_left_pair {A X Y : Finset ℕ} {a b U V s M : ℕ}
    (hx : X ⊆ A ∩ Icc a U) (hy : Y ⊆ A ∩ Icc b V)
    (hpos : 0 < a) (hab : U < b) (hV : V ≤ M) (hX : 1 ≤ X.card) (hY : 1 ≤ Y.card)
    (hl : U + V + 2 ≤ s + X.card + Y.card) (hu : s ≤ a + b + min (U - a) (V - b)) :
    ∃ S ⊆ A, (∀ x ∈ S, x ≤ M) ∧ (∑ x ∈ S, x) = s := by
  have hx' := hx.trans inter_subset_right
  have hy' := hy.trans inter_subset_right
  have cx := card_le_card hx'
  have cy := card_le_card hy'
  rw [Nat.card_Icc] at cx cy
  obtain ⟨P, hp, Q, hq, R, hr, _, _, _, heq⟩ :=
    ten_rank (i := 1) (j := 1) (k := 0) (s := s) hx' hy' (empty_subset (Icc 1 1))
      hpos (by omega) (by decide) (by decide) (by decide) hX hY (by decide)
      (by omega) (by omega)
  rw [subset_empty.mp hr, sum_empty, add_zero] at heq
  have hd : Disjoint P Q := by
    refine disjoint_left.mpr fun x h₁ h₂ => ?_
    have := mem_Icc.mp (hx' (hp h₁))
    have := mem_Icc.mp (hy' (hq h₂))
    omega
  refine ⟨P ∪ Q, union_subset ((hp.trans hx).trans inter_subset_left)
    ((hq.trans hy).trans inter_subset_left), ?_, by rw [sum_union hd, heq]⟩
  intro x h
  rcases mem_union.mp h with h | h
  · have := mem_Icc.mp (hx' (hp h))
    omega
  · exact (mem_Icc.mp (hy' (hq h))).2.trans hV

/-- When the labels coincide the first two available ranks must be distinct. -/
theorem ten_high_left_double {A X : Finset ℕ} {a U s M : ℕ}
    (hx : X ⊆ A ∩ Icc a U) (hpos : 0 < a) (hU : U ≤ M) (hX : 2 ≤ X.card)
    (hl : 2 * U + 3 ≤ s + 2 * X.card) (hu : s ≤ U + a) :
    ∃ S ⊆ A, (∀ x ∈ S, x ≤ M) ∧ (∑ x ∈ S, x) = s := by
  have hx' := hx.trans inter_subset_right
  have cx := card_le_card hx'
  rw [Nat.card_Icc] at cx
  have hsub : X ⊆ Icc 1 U := by
    intro x h
    have := mem_Icc.mp (hx' h)
    exact mem_Icc.mpr ⟨by omega, this.2⟩
  obtain ⟨x, hx₁, y, hy₁, hxy, heq⟩ := exists_distinct_pair (s := s) hsub hX
    (by omega) (fun z hz => by have := mem_Icc.mp (hx' hz); omega)
  have hs : ({x, y} : Finset ℕ) ⊆ X := insert_subset hx₁ (singleton_subset_iff.mpr hy₁)
  exact ⟨{x, y}, (hs.trans hx).trans inter_subset_left,
    fun z h => (mem_Icc.mp (hx' (hs h))).2.trans hU, by rw [sum_pair hxy, heq]⟩

end Erdos361.Reciprocal
