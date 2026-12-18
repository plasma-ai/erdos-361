module

public import Erdos361.Exact.TenSplit
import Erdos361.Exact.TenHighLeftRank
import Erdos361.Exact.TenRank
import all Erdos361.Exact.FifthsBandRank

/-! # Rank bounds for the first two bands at order nine

Two partitions of ten bound the gain at the lower endpoints.
Three terms from each upper piece and the small terms give the
bound at the upper endpoints.
-/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

theorem fourth_local_two_left {A X Y : Finset ℕ} {U V t r D : ℕ}
    (hn : 10 * U = 9 * V + 3 * r) (hr : r ≤ 2) (hw : U + t = V)
    (ha : Avoids A (10 * U)) (hD : 1200 ≤ D) (ht : 1000000 * D ≤ t)
    (hx : X ⊆ A ∩ Icc (U - D) (U + t / 2))
    (hy : Y ⊆ A ∩ Icc (2 * U - D) (2 * U + t / 2))
    (hsx : 4 ≤ X.card) (hsy : 4 ≤ Y.card) :
    X.card + Y.card ≤ 2 * (t / 2) + 4 := by
  have cx := card_le_card (hx.trans inter_subset_right)
  have cy := card_le_card (hy.trans inter_subset_right)
  rw [Nat.card_Icc] at cx cy
  have hempty : (∅ : Finset ℕ) ⊆ A ∩ Icc (3 * U) (3 * U) := empty_subset _
  have h₁ := ten_high_left_rank (i := 4) (j := 3) (k := 0) ha hx hy hempty
    (by omega) (by omega) (by omega) (by decide) (by decide) hsx (by omega) (by decide) (by omega)
  have h₂ := ten_high_left_rank (i := 2) (j := 4) (k := 0) ha hx hy hempty
    (by omega) (by omega) (by omega) (by decide) (by decide) (by omega) hsy (by decide) (by omega)
  omega

theorem fourth_local_two_right {A E X Y : Finset ℕ} {U V t r D : ℕ}
    (hn : 10 * U = 9 * V + 3 * r) (hr : r ≤ 2) (hw : U + t = V)
    (ha : Avoids A (10 * U)) (hD : 1200 ≤ D) (ht : 1000000 * D ≤ t)
    (he : E ⊆ A ∩ Icc 1 D)
    (hx : X ⊆ A ∩ Ioc (U + t / 2) (V + D))
    (hy : Y ⊆ A ∩ Ioc (2 * U + t / 2) (2 * V + D))
    (hsx : 3 ≤ X.card) (hsy : 3 ≤ Y.card) :
    E.card + X.card + Y.card + 2 * (t / 2) ≤ 3 * t + r + 2 := by
  obtain ⟨S, hs, _, h3, _, hu⟩ := fifths_band_prefix (he.trans inter_subset_right)
  let p := ∑ x ∈ S, x
  change 3 * E.card ≤ p + 3 at h3
  change p ≤ 6 * D at hu
  have hX := hx.trans inter_subset_right
  have hY := hy.trans inter_subset_right
  by_contra! h
  obtain ⟨P, hp, Q, hq, R, hR, _, _, _, heq⟩ :=
    ten_rank_high (i := 3) (j := 3) (k := 0) (s := 10 * U - p) hX hY
      (empty_subset (Ioc 0 0)) (by decide) (by decide) hsx hsy (by decide)
      (by omega) (by omega)
  rw [subset_empty.mp hR, sum_empty] at heq
  have hsmall (e : ℕ) (h : e ∈ S) := (mem_Icc.mp (mem_inter.mp (he (hs h))).2).2
  have h₁ (x : ℕ) (h : x ∈ P) := mem_Ioc.mp (hX (hp h))
  have h₂ (y : ℕ) (h : y ∈ Q) := mem_Ioc.mp (hY (hq h))
  apply ten_no_sum ha ((hs.trans he).trans inter_subset_left)
    ((hp.trans hx).trans inter_subset_left) ((hq.trans hy).trans inter_subset_left)
    (empty_subset A) (fun e m x l => by have := hsmall e m; have := h₁ x l; omega)
    (fun e m y l => by have := hsmall e m; have := h₂ y l; omega) (by simp)
    (fun x m y l => by have := h₁ x m; have := h₂ y l; omega) (by simp) (by simp)
  change p + _ + _ + _ = _
  rw [sum_empty]
  omega

end Erdos361.Reciprocal
