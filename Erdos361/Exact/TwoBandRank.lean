module

public import Erdos361.Exact.TenSplit
import Erdos361.Exact.TenHighLeftRank
import Erdos361.Exact.TenRank
import Erdos361.Exact.BandCountTop
import all Erdos361.Exact.FifthsBandRank

/-!
# Rank bounds on the first two bands at order seven

Split each band half a first-band width above its lower endpoint.
The lower pieces use two partitions of eight. The upper pieces
use three partitions of seven and a single-band reflection.
-/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

/-- The partitions 11222 and 111122 bound the total gain at
the two lower endpoints, allowing for the remainder modulo eight. -/
theorem two_band_left {A X Y : Finset ℕ} {U V t r D : ℕ}
    (hn : 7 * V = 8 * U + 4 * r) (hr : r ≤ 1) (hw : U + t = V)
    (ha : Avoids A (7 * V)) (hD : 1200 ≤ D) (ht : 100 * D ≤ t)
    (hx : X ⊆ A ∩ Icc (U - D) (U + t / 2))
    (hy : Y ⊆ A ∩ Icc (2 * U - D) (2 * U + t / 2))
    (hsx : 4 ≤ X.card) (hsy : 3 ≤ Y.card) :
    X.card + Y.card + r ≤ 2 * (t / 2) + 3 := by
  have cx := card_le_card (hx.trans inter_subset_right)
  have cy := card_le_card (hy.trans inter_subset_right)
  rw [Nat.card_Icc] at cx cy
  have hempty : (∅ : Finset ℕ) ⊆ A ∩ Icc (3 * U) (3 * U) := empty_subset _
  have h₁ := ten_high_left_rank (i := 2) (j := 3) (k := 0) ha hx hy hempty
    (by omega) (by omega) (by omega) (by decide) (by decide) (by omega) hsy (by decide) (by omega)
  have h₂ := ten_high_left_rank (i := 4) (j := 2) (k := 0) ha hx hy hempty
    (by omega) (by omega) (by omega) (by decide) (by decide) hsx (by omega) (by decide) (by omega)
  omega

/-- The partitions 11122 and 1222 bound the combined gain. Seven
terms in the first band alone bound its own gain. When that gain
reaches five, the partition 111112 forces six missing sites. -/
theorem two_band_right {A E X Y : Finset ℕ} {U V t r D : ℕ}
    (hn : 7 * V = 8 * U + 4 * r) (hr : r ≤ 1) (hw : U + t = V)
    (ha : Avoids A (7 * V)) (hD : 1200 ≤ D) (ht : 100 * D ≤ t)
    (he : E ⊆ A ∩ Icc 1 D)
    (hx : X ⊆ A ∩ Ioc (U + t / 2) (V + D))
    (hy : Y ⊆ A ∩ Ioc (2 * U + t / 2) (2 * V + D))
    (hsx : 5 ≤ X.card) (hsy : 3 ≤ Y.card) :
    E.card + X.card + Y.card + 2 * (t / 2) ≤ 3 * t + 1 ∧
      E.card + X.card + t / 2 ≤ t + 5 ∧
      (t + 5 ≤ E.card + X.card + t / 2 → Y.card + t / 2 + 6 ≤ 2 * t) := by
  obtain ⟨S, hs, hl, h3, h5, hu⟩ := fifths_band_prefix (he.trans inter_subset_right)
  let p := ∑ x ∈ S, x
  change 2 * E.card ≤ p + 1 at hl
  change 3 * E.card ≤ p + 3 at h3
  change 5 * E.card ≤ p + 10 at h5
  change p ≤ 6 * D at hu
  have hX := hx.trans inter_subset_right
  have hY := hy.trans inter_subset_right
  have hno (P : Finset ℕ) (hp : P ⊆ X) (Q : Finset ℕ) (hq : Q ⊆ Y)
      (heq : p + (∑ x ∈ P, x) + (∑ y ∈ Q, y) = 7 * V) : False := by
    have hsmall (e : ℕ) (h : e ∈ S) := (mem_Icc.mp (mem_inter.mp (he (hs h))).2).2
    have h₁ (x : ℕ) (h : x ∈ P) := mem_Ioc.mp (hX (hp h))
    have h₂ (y : ℕ) (h : y ∈ Q) := mem_Ioc.mp (hY (hq h))
    apply ten_no_sum ha ((hs.trans he).trans inter_subset_left)
      ((hp.trans hx).trans inter_subset_left) ((hq.trans hy).trans inter_subset_left)
      (empty_subset A) (fun e m x l => by have := hsmall e m; have := h₁ x l; omega)
      (fun e m y l => by have := hsmall e m; have := h₂ y l; omega) (by simp)
      (fun x m y l => by have := h₁ x m; have := h₂ y l; omega) (by simp) (by simp)
    simpa only [sum_empty, add_zero] using heq
  have h₁ : 3 * X.card + 2 * Y.card + p + 5 * (t / 2) ≤ 7 * t + 3 := by
    by_contra! h
    obtain ⟨P, hp, Q, hq, R, hR, _, _, _, heq⟩ :=
      ten_rank_high (i := 3) (j := 2) (k := 0) (s := 7 * V - p) hX hY
        (empty_subset (Ioc 0 0)) (by decide) (by decide) (by omega) (by omega) (by decide)
        (by omega) (by omega)
    rw [subset_empty.mp hR, sum_empty] at heq
    exact hno P hp Q hq (by omega)
  have h₂ : X.card + 3 * Y.card + p + 4 * (t / 2) ≤ 7 * t + 2 := by
    by_contra! h
    obtain ⟨P, hp, Q, hq, R, hR, _, _, _, heq⟩ :=
      ten_rank_high (i := 1) (j := 3) (k := 0) (s := 7 * V - p) hX hY
        (empty_subset (Ioc 0 0)) (by decide) (by decide) (by omega) hsy (by decide)
        (by omega) (by omega)
    rw [subset_empty.mp hR, sum_empty] at heq
    exact hno P hp Q hq (by omega)
  have h₃ : 5 * X.card + Y.card + p + 6 * (t / 2) ≤ 7 * t + 9 := by
    by_contra! h
    obtain ⟨P, hp, Q, hq, R, hR, _, _, _, heq⟩ :=
      ten_rank_high (i := 5) (j := 1) (k := 0) (s := 7 * V - p) hX hY
        (empty_subset (Ioc 0 0)) (by decide) (by decide) hsx (by omega) (by decide)
        (by omega) (by omega)
    rw [subset_empty.mp hR, sum_empty] at heq
    exact hno P hp Q hq (by omega)
  refine ⟨by omega, ?_, fun _ => by omega⟩
  by_contra! h
  have he' := card_le_card (he.trans inter_subset_right)
  have hx' := card_le_card hX
  rw [Nat.card_Icc] at he'
  rw [Nat.card_Ioc] at hx'
  have htop := band_plateau_top_card_le (k := 7) (b := D) (by decide) (by omega) ha
    (he.trans inter_subset_left) (he.trans inter_subset_right) (by omega)
    (hx.trans inter_subset_left) hX rfl (by omega)
  omega

end Erdos361.Reciprocal
