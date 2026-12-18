module

public import Erdos361.Exact.FourthLocalTwoLocal
import Erdos361.Exact.FourthLocalTwoLowRank

/-! # The short cutoff for the two bands at order nine -/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

set_option maxHeartbeats 1000000 in
private theorem fourth_local_two_low_count {A : Finset ℕ} {U V t r D N : ℕ}
    (hn : 10 * U = 9 * V + 3 * r) (hr : r ≤ 2) (hw : U + t = V)
    (hD : 1200 ≤ D) (ht : 1000000 * D ≤ t) (hu : N ≤ 7 * (10 * U) / 30)
    (hA : A ⊆ Icc 1 N) (ha : Avoids A (10 * U))
    (hH : 1000 * (Ioc U V \ A).card ≤ D) :
    A.card ≤ 10 * U / 30 + 6 := by
  have hbase : 10 * U / 30 = 3 * t + r := by omega
  by_contra! h
  let E := A ∩ Icc 1 D
  let X := A ∩ Icc (U - D) (U + t / 2)
  let Y := A ∩ Icc (2 * U - D) (2 * U + t / 2)
  let R := A ∩ Ioc (U + t / 2) (V + D)
  let S := A ∩ Ioc (2 * U + t / 2) (2 * V + D)
  have hsub : A ⊆ E ∪ X ∪ Y ∪ R ∪ S := by
    intro x hx
    have hp := mem_Icc.mp (hA hx)
    have := fourth_local_two_local hn hr hD hH ha hx (by omega)
    simp only [E, X, Y, R, S, mem_union, mem_inter, hx, true_and, mem_Icc, mem_Ioc]
    omega
  have hcard : A.card ≤ E.card + X.card + Y.card + R.card + S.card := by
    refine (card_le_card hsub).trans ?_
    iterate 4 refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
    exact le_rfl
  have hpieces : 4 ≤ X.card ∧ 4 ≤ Y.card ∧ 3 ≤ R.card ∧ 3 ≤ S.card := by
    have he := card_le_card (show E ⊆ Icc 1 D from inter_subset_right)
    have hx := card_le_card (show X ⊆ Icc (U - D) (U + t / 2) from inter_subset_right)
    have hy := card_le_card (show Y ⊆ Icc (2 * U - D) (2 * U + t / 2) from inter_subset_right)
    have hr' := card_le_card (show R ⊆ Ioc (U + t / 2) (V + D) from inter_subset_right)
    have hs := card_le_card (show S ⊆ Ioc (2 * U + t / 2) (2 * V + D) from inter_subset_right)
    simp only [Nat.card_Icc, Nat.card_Ioc] at he hx hy hr' hs
    have he' : E.card ≤ D := by omega
    have hx' : X.card ≤ t / 2 + D + 1 := by omega
    have hy' : Y.card ≤ t / 2 + D + 1 := by omega
    have hR' : R.card + t / 2 ≤ t + D := by omega
    have hS' : S.card + t / 2 ≤ 2 * t + D := by omega
    clear he hx hy hr' hs
    omega
  obtain ⟨hx, hy, hR, hS⟩ := hpieces
  have hleft := fourth_local_two_left (X := X) (Y := Y) hn hr hw ha hD ht
    Subset.rfl Subset.rfl hx hy
  have hright := fourth_local_two_right (E := E) (X := R) (Y := S) hn hr hw ha hD ht
    Subset.rfl Subset.rfl Subset.rfl hR hS
  omega

/-- The first band alone supplies the density needed for the short cutoff. -/
theorem fourth_local_two_low {n N : ℕ} {A : Finset ℕ} (hd : 420 ∣ n)
    (hn : 10 ^ 24 ≤ n) (hN : 2 * n / 9 - 1 ≤ N ∧ N ≤ 7 * n / 30)
    (hA : A ⊆ Icc 1 N) (ha : Avoids A n)
    (hh : 10 ^ 18 * (Ioc (n / 10) (n / 9) \ A).card ≤ n) :
    A.card ≤ n / 30 + 6 := by
  obtain ⟨w, rfl⟩ := (by decide : 30 ∣ 420).trans hd
  rw [show 30 * w = 10 * (3 * w) by omega] at ha ⊢
  rw [show 30 * w / 10 = 3 * w by omega] at hh
  exact fourth_local_two_low_count (V := 30 * w / 9) (t := 30 * w / 9 - 3 * w)
    (r := w % 3) (D := 30 * w / 10 ^ 12) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) hA ha (by omega)

end Erdos361.Reciprocal
