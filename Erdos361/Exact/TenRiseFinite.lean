module

public import Erdos361.Exact.TenCount
import all Erdos361.Exact.FifthsBandRank
import Erdos361.Exact.TenRank

/-!
# The order-ten count with a truncated third band

The three lower sides still gain at most four sites in total.
The first two upper sides, together with any small terms, can
gain at most three. The cutoff removes z sites from the last side.
-/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

/-- The partitions with multiplicities (4,3) and (2,4) give the
same weight to each side after doubling the first inequality. -/
private theorem ten_rise_right {A E X Y : Finset ℕ} {t D : ℕ}
    (ha : Avoids A (110 * t)) (ht : 100 * D ≤ t) (hD : 1200 ≤ D)
    (he : E ⊆ A ∩ Icc 1 D)
    (hx : X ⊆ A ∩ Ioc (10 * t + t / 2) (11 * t + D))
    (hy : Y ⊆ A ∩ Ioc (20 * t + t / 2) (22 * t + D))
    (hsx : 4 ≤ X.card) (hsy : 4 ≤ Y.card) :
    E.card + X.card + Y.card + 2 * (t / 2) ≤ 3 * t + 3 := by
  obtain ⟨S, hs, _, h₃, h₅, hu⟩ := fifths_band_prefix (he.trans inter_subset_right)
  let p := ∑ x ∈ S, x
  change 3 * E.card ≤ p + 3 at h₃
  change 5 * E.card ≤ p + 10 at h₅
  change p ≤ 6 * D at hu
  have hX := hx.trans inter_subset_right
  have hY := hy.trans inter_subset_right
  have hno (P : Finset ℕ) (hp : P ⊆ X) (Q : Finset ℕ) (hq : Q ⊆ Y)
      (heq : (∑ x ∈ P, x) + (∑ y ∈ Q, y) = 110 * t - p) : False := by
    have hsmall (e : ℕ) (h : e ∈ S) := (mem_Icc.mp (mem_inter.mp (he (hs h))).2).2
    have h₁ (x : ℕ) (h : x ∈ P) := mem_Ioc.mp (hX (hp h))
    have h₂ (y : ℕ) (h : y ∈ Q) := mem_Ioc.mp (hY (hq h))
    apply ten_no_sum ha ((hs.trans he).trans inter_subset_left)
      ((hp.trans hx).trans inter_subset_left) ((hq.trans hy).trans inter_subset_left)
      (empty_subset A) (fun e m x l => by have := hsmall e m; have := h₁ x l; omega)
      (fun e m y l => by have := hsmall e m; have := h₂ y l; omega) (by simp)
      (fun x m y l => by have := h₁ x m; have := h₂ y l; omega) (by simp) (by simp)
    rw [sum_empty, add_zero, add_assoc, heq]
    omega
  have h₁ : 4 * X.card + 3 * Y.card + p + 7 * (t / 2) ≤ 10 * t + 8 := by
    by_contra! h
    obtain ⟨P, hp, Q, hq, R, hr, _, _, _, heq⟩ :=
      ten_rank_high (i := 4) (j := 3) (k := 0) (s := 110 * t - p) hX hY
        (empty_subset (Ioc 0 0)) (by decide) (by decide) hsx (by omega) (by decide)
        (by omega) (by omega)
    rw [subset_empty.mp hr, sum_empty, add_zero] at heq
    exact hno P hp Q hq heq
  have h₂ : 2 * X.card + 4 * Y.card + p + 6 * (t / 2) ≤ 10 * t + 6 := by
    by_contra! h
    obtain ⟨P, hp, Q, hq, R, hr, _, _, _, heq⟩ :=
      ten_rank_high (i := 2) (j := 4) (k := 0) (s := 110 * t - p) hX hY
        (empty_subset (Ioc 0 0)) (by decide) (by decide) (by omega) hsy (by decide)
        (by omega) (by omega)
    rw [subset_empty.mp hr, sum_empty, add_zero] at heq
    exact hno P hp Q hq heq
  omega

/-- The loss of z sites in the upper part of the last band also
appears in the size hypothesis, leaving all other pieces large. -/
theorem ten_rise_low {A : Finset ℕ} {t N z D : ℕ}
    (hN : N + z = 33 * t) (hz : 2 * z ≤ t) (hD : 1200 ≤ D) (ht : 100 * D ≤ t)
    (hA : A ⊆ Icc 1 N) (ha : Avoids A (110 * t))
    (hH : 1000 * (Ioc (10 * t) (11 * t) \ A).card ≤ D) (hs : 6 * t ≤ A.card + z) :
    A.card + z ≤ 6 * t + 7 := by
  let E := A ∩ Icc 1 D
  let X := A ∩ Icc (10 * t - D) (10 * t + t / 2)
  let Y := A ∩ Icc (20 * t - D) (20 * t + t / 2)
  let Z := A ∩ Icc (30 * t - D) (30 * t + t / 2)
  let R := A ∩ Ioc (10 * t + t / 2) (11 * t + D)
  let S := A ∩ Ioc (20 * t + t / 2) (22 * t + D)
  let T := A ∩ Ioc (30 * t + t / 2) N
  have hsub : A ⊆ E ∪ X ∪ Y ∪ Z ∪ R ∪ S ∪ T := by
    intro x hx
    have hp := mem_Icc.mp (hA hx)
    have h := ten_local (hA.trans (Icc_subset_Icc le_rfl (by omega))) ha hD hH hx
    simp only [E, X, Y, Z, R, S, T, mem_union, mem_inter, hx, true_and, mem_Icc, mem_Ioc]
    omega
  have hcard : A.card ≤ E.card + X.card + Y.card + Z.card + R.card + S.card + T.card := by
    refine (card_le_card hsub).trans ?_
    iterate 6 refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
    exact le_rfl
  have hT := card_le_card (show T ⊆ Ioc (30 * t + t / 2) N from inter_subset_right)
  rw [Nat.card_Ioc] at hT
  have hpieces : 6 ≤ X.card ∧ 6 ≤ Y.card ∧ 6 ≤ Z.card ∧ 4 ≤ R.card ∧ 4 ≤ S.card := by
    have he := card_le_card (show E ⊆ Icc 1 D from inter_subset_right)
    have hx := card_le_card (show X ⊆ Icc (10 * t - D) (10 * t + t / 2) from inter_subset_right)
    have hy := card_le_card (show Y ⊆ Icc (20 * t - D) (20 * t + t / 2) from inter_subset_right)
    have hz := card_le_card (show Z ⊆ Icc (30 * t - D) (30 * t + t / 2) from inter_subset_right)
    have hr := card_le_card (show R ⊆ Ioc (10 * t + t / 2) (11 * t + D) from inter_subset_right)
    have hs := card_le_card (show S ⊆ Ioc (20 * t + t / 2) (22 * t + D) from inter_subset_right)
    simp only [Nat.card_Icc, Nat.card_Ioc] at he hx hy hz hr hs
    omega
  obtain ⟨hx, hy, hz, hr, hs⟩ := hpieces
  have hleft := ten_left (U := 10 * t) (V := 11 * t) (r := 0) (X := X) (Y := Y) (Z := Z)
    (by omega) (by decide) (by omega) (by rwa [show 10 * (11 * t) = 110 * t by omega]) hD ht
    Subset.rfl (by rw [show 2 * (10 * t) = 20 * t by omega])
    (by rw [show 3 * (10 * t) = 30 * t by omega]) hx hy hz
  have hright := ten_rise_right (E := E) (X := R) (Y := S) ha ht hD
    Subset.rfl Subset.rfl Subset.rfl hr hs
  omega

end Erdos361.Reciprocal
