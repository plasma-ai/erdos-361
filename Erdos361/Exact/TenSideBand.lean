module

public import Erdos361.Exact.TenCount
import all Erdos361.Exact.TenHighRight
import Erdos361.Exact.TenRank

/-!
# Three complete bands above three tenths

The third band may extend beyond 33t. The two partitions of ten
still allow only one extra term across the three upper sides and
the small terms. The lower sides contribute at most four more.
-/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

/-- Both upper rank inequalities allow the full error D at the
end of the third band. -/
private theorem ten_side_band_right {A : Finset ℕ} {t D : ℕ}
    (ha : Avoids A (110 * t)) (hD : 1200 ≤ D) (ht : 1000000 * D ≤ t)
    (hsx : 6 ≤ (tenHighHi A t D 1).card) (hsy : 6 ≤ (tenHighHi A t D 2).card)
    (hsz : 6 ≤ (tenHighHi A t D 3).card) :
    (A ∩ Icc 1 D).card + (tenHighHi A t D 1).card + (tenHighHi A t D 2).card +
      (tenHighHi A t D 3).card + 3 * (t / 2) ≤ 6 * t + 1 := by
  obtain ⟨S, hs, hl, hu⟩ := ten_prefix (show A ∩ Icc 1 D ⊆ Icc 1 D from inter_subset_right)
  let p := ∑ x ∈ S, x
  change 2 * (A ∩ Icc 1 D).card ≤ p + 1 at hl
  change p ≤ 3 * D at hu
  have hX : tenHighHi A t D 1 ⊆ Ioc (10 * t + t / 2) (11 * t + D) := inter_subset_right
  have hY : tenHighHi A t D 2 ⊆ Ioc (20 * t + t / 2) (22 * t + D) := inter_subset_right
  have hZ : tenHighHi A t D 3 ⊆ Ioc (30 * t + t / 2) (33 * t + D) := inter_subset_right
  have h₁ : (tenHighHi A t D 1).card + 3 * (tenHighHi A t D 2).card +
      (tenHighHi A t D 3).card + p + 5 * (t / 2) ≤ 10 * t + 2 := by
    by_contra! h
    obtain ⟨P, hp, Q, hq, R, hr, _, _, _, heq⟩ :=
      ten_rank_high (i := 1) (j := 3) (k := 1) (s := 110 * t - p) hX hY hZ
        (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega)
    have hno := ten_high_no_right_sum ha hD ht hs hp hq hr (empty_subset _)
    rw [sum_empty] at hno
    omega
  have h₂ : 2 * (tenHighHi A t D 1).card + (tenHighHi A t D 2).card +
      2 * (tenHighHi A t D 3).card + p + 5 * (t / 2) ≤ 10 * t + 1 := by
    by_contra! h
    obtain ⟨P, hp, Q, hq, R, hr, _, _, _, heq⟩ :=
      ten_rank_high (i := 2) (j := 1) (k := 2) (s := 110 * t - p) hX hY hZ
        (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega)
    have hno := ten_high_no_right_sum ha hD ht hs hp hq hr (empty_subset _)
    rw [sum_empty] at hno
    omega
  omega

/-- The first-band density alone confines all prefix terms. -/
theorem ten_side_band_low {A : Finset ℕ} {t N D : ℕ}
    (hN : N ≤ 34 * t) (hD : 1200 ≤ D) (ht : 1000000 * D ≤ t)
    (hA : A ⊆ Icc 1 N) (ha : Avoids A (110 * t))
    (hH : 1000 * (Ioc (10 * t) (11 * t) \ A).card ≤ D) :
    A.card ≤ 6 * t + 5 := by
  by_cases hsize : 6 * t ≤ A.card
  · let E := A ∩ Icc 1 D
    let X := A ∩ Icc (10 * t - D) (10 * t + t / 2)
    let Y := A ∩ Icc (20 * t - D) (20 * t + t / 2)
    let Z := A ∩ Icc (30 * t - D) (30 * t + t / 2)
    let R := tenHighHi A t D 1
    let S := tenHighHi A t D 2
    let T := tenHighHi A t D 3
    have hsub : A ⊆ E ∪ X ∪ Y ∪ Z ∪ R ∪ S ∪ T := by
      intro x hx
      have hp := mem_Icc.mp (hA hx)
      have h := ten_local_half ha hD hH hx (by omega)
      simp only [E, X, Y, Z, R, S, T, tenHighHi, mem_union, mem_inter, hx, true_and,
        mem_Icc, mem_Ioc]
      omega
    have hcard : A.card ≤ E.card + X.card + Y.card + Z.card + R.card + S.card + T.card := by
      refine (card_le_card hsub).trans ?_
      iterate 6 refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
      exact le_rfl
    have hpieces : 6 ≤ X.card ∧ 6 ≤ Y.card ∧ 6 ≤ Z.card ∧
        6 ≤ R.card ∧ 6 ≤ S.card ∧ 6 ≤ T.card := by
      have he := card_le_card (show E ⊆ Icc 1 D from inter_subset_right)
      have hx := card_le_card (show X ⊆ Icc (10 * t - D) (10 * t + t / 2) from inter_subset_right)
      have hy := card_le_card (show Y ⊆ Icc (20 * t - D) (20 * t + t / 2) from inter_subset_right)
      have hz := card_le_card (show Z ⊆ Icc (30 * t - D) (30 * t + t / 2) from inter_subset_right)
      have hr := card_le_card (show R ⊆ Ioc (10 * t + t / 2) (11 * t + D) from inter_subset_right)
      have hs := card_le_card (show S ⊆ Ioc (20 * t + t / 2) (22 * t + D) from inter_subset_right)
      have ht' := card_le_card (show T ⊆ Ioc (30 * t + t / 2) (33 * t + D) from inter_subset_right)
      simp only [Nat.card_Icc, Nat.card_Ioc] at he hx hy hz hr hs ht'
      omega
    obtain ⟨hx, hy, hz, hr, hs, ht'⟩ := hpieces
    have hleft := ten_left (U := 10 * t) (V := 11 * t) (r := 0) (X := X) (Y := Y) (Z := Z)
      (by omega) (by decide) (by omega) (by rwa [show 10 * (11 * t) = 110 * t by omega]) hD
      (by omega) Subset.rfl (by rw [show 2 * (10 * t) = 20 * t by omega])
      (by rw [show 3 * (10 * t) = 30 * t by omega]) hx hy hz
    have hright : E.card + R.card + S.card + T.card + 3 * (t / 2) ≤ 6 * t + 1 :=
      ten_side_band_right ha hD ht hr hs ht'
    omega
  · omega

theorem ten_side_band_lo {n N : ℕ} {A : Finset ℕ} (hd : 4620 ∣ n)
    (hn : 10 ^ 12 ≤ n) (hu : 110 * N ≤ 34 * n)
    (hA : A ⊆ Icc 1 N) (ha : Avoids A n)
    (hH : 10 ^ 12 * (Ioc (n / 11) (n / 10) \ A).card ≤ n) :
    A.card ≤ 3 * n / 55 + 5 := by
  obtain ⟨t, rfl⟩ := (by decide : 110 ∣ 4620).trans hd
  rw [show 110 * t / 11 = 10 * t by omega, show 110 * t / 10 = 11 * t by omega] at hH
  have := ten_side_band_low (D := t / 1000000) (by omega) (by omega) (by omega) hA ha (by omega)
  omega

end Erdos361.Reciprocal
