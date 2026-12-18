module

public import Erdos361.Exact.TenHighDefs
import Erdos361.Exact.TenSplit
import Erdos361.Exact.TenRank
import Mathlib.Data.Finset.Max

/-!
# Right endpoint constraints at seven tenths

The partitions 2 + 2 + 3 + 3 and 1 + 2 + 3 + 4 constrain sums on
the high sides of the bands. Reserve the largest fourth-band term
in the second partition, then apply the three-band rank bound.
-/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

private theorem ten_high_no_right_sum {A S P Q R T : Finset ℕ} {t D : ℕ}
    (ha : Avoids A (110 * t)) (hD : 1200 ≤ D) (ht : 1000000 * D ≤ t)
    (hs : S ⊆ A ∩ Icc 1 D)
    (hp : P ⊆ tenHighHi A t D 1) (hq : Q ⊆ tenHighHi A t D 2)
    (hr : R ⊆ tenHighHi A t D 3) (ht' : T ⊆ tenHighHi A t D 4) :
    (∑ x ∈ S, x) + (∑ x ∈ P, x) + (∑ x ∈ Q, x) + (∑ x ∈ R, x) + (∑ x ∈ T, x) ≠
      110 * t := by
  have hsmall (s : ℕ) (h : s ∈ S) := (mem_Icc.mp (mem_inter.mp (hs h)).2).2
  have h₁ (x : ℕ) (h : x ∈ P) := mem_Ioc.mp (mem_inter.mp (hp h)).2
  have h₂ (y : ℕ) (h : y ∈ Q) := mem_Ioc.mp (mem_inter.mp (hq h)).2
  have h₃ (z : ℕ) (h : z ∈ R) := mem_Ioc.mp (mem_inter.mp (hr h)).2
  have h₄ (w : ℕ) (h : w ∈ T) := mem_Ioc.mp (mem_inter.mp (ht' h)).2
  have hdis : Disjoint R T := by
    refine disjoint_left.mpr fun x hx hy => ?_
    have := h₃ x hx
    have := h₄ x hy
    omega
  have hlast (z : ℕ) (h : z ∈ R ∪ T) : 30 * t < z := by
    rcases mem_union.mp h with m | m
    · have := h₃ z m
      omega
    · have := h₄ z m
      omega
  rw [add_assoc, ← sum_union hdis]
  exact ten_no_sum ha (hs.trans inter_subset_left) (hp.trans inter_subset_left)
    (hq.trans inter_subset_left)
    (union_subset (hr.trans inter_subset_left) (ht'.trans inter_subset_left))
    (fun s m x l => by have := hsmall s m; have := h₁ x l; omega)
    (fun s m y l => by have := hsmall s m; have := h₂ y l; omega)
    (fun s m z l => by have := hsmall s m; have := hlast z l; omega)
    (fun x m y l => by have := h₁ x m; have := h₂ y l; omega)
    (fun x m z l => by have := h₁ x m; have := hlast z l; omega)
    (fun y m z l => by have := h₂ y m; have := hlast z l; omega)

/-- The same subset S of low terms can be used in both partitions. -/
theorem ten_high_right {A S : Finset ℕ} {t D p : ℕ}
    (ha : Avoids A (110 * t)) (hD : 1200 ≤ D) (ht : 1000000 * D ≤ t)
    (hs : S ⊆ A ∩ Icc 1 D) (hp : p = ∑ x ∈ S, x) (hu : p ≤ 3 * D)
    (hsize : ∀ j ∈ Icc 1 4, j * t ≤ (tenHighHi A t D j).card + t / 2 + 20 * D) :
    2 * tenHighB A t D 2 + 2 * tenHighB A t D 3 + p ≤ 1 ∧
      tenHighB A t D 1 + tenHighB A t D 2 + tenHighB A t D 3 + tenHighB A t D 4 + p ≤ -1 := by
  have hX : tenHighHi A t D 1 ⊆ Ioc (10 * t + t / 2) (11 * t + D) := inter_subset_right
  have hY : tenHighHi A t D 2 ⊆ Ioc (20 * t + t / 2) (22 * t + D) := inter_subset_right
  have hZ : tenHighHi A t D 3 ⊆ Ioc (30 * t + t / 2) (33 * t + D) := inter_subset_right
  have hW : tenHighHi A t D 4 ⊆ Ioc (40 * t + t / 2) (44 * t + D) := inter_subset_right
  have hx := hsize 1 (by decide)
  have hy := hsize 2 (by decide)
  have hz := hsize 3 (by decide)
  have hw := hsize 4 (by decide)
  unfold tenHighB
  constructor
  · by_contra! h
    obtain ⟨Q, hq, R, hr, T, ht', _, _, _, heq⟩ :=
      ten_rank_high (i := 2) (j := 2) (k := 0) (s := 110 * t - p) hY hZ hW
        (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega)
    have hno := ten_high_no_right_sum ha hD ht hs (empty_subset _) hq hr ht'
    rw [sum_empty] at hno
    omega
  · by_contra! h
    let W := tenHighHi A t D 4
    have hne : W.Nonempty := card_pos.mp (by unfold W; omega)
    let w := W.max' hne
    have hmem : w ∈ W := max'_mem W hne
    have hbound := mem_Ioc.mp (hW hmem)
    have hcard : (tenHighHi A t D 4).card ≤ w - (40 * t + t / 2) := by
      have hsub : W ⊆ Ioc (40 * t + t / 2) w := fun x h =>
        mem_Ioc.mpr ⟨(mem_Ioc.mp (hW h)).1, le_max' _ _ h⟩
      simpa only [Nat.card_Ioc] using card_le_card hsub
    obtain ⟨P, hp', Q, hq, R, hr, _, _, _, heq⟩ :=
      ten_rank_high (i := 1) (j := 1) (k := 1) (s := 110 * t - p - w) hX hY hZ
        (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega)
    have hno := ten_high_no_right_sum ha hD ht hs hp' hq hr (singleton_subset_iff.mpr hmem)
    rw [sum_singleton] at hno
    omega

end Erdos361.Reciprocal
