module

public import Erdos361.Exact.TenHighLeftRank

/-!
# The lower sides of the three bands near three eighths

The two partitions of nine use three terms from each band in
total. This removes the fractional parts of the band endpoints
when bounding the combined contribution of the lower sides.
-/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

/-- The lower sides gain at most three sites in total. -/
private theorem eighth_plateau_left {A X Y Z : Finset ℕ} {n D : ℕ}
    (hd : 420 ∣ n) (hn : 10 ^ 10 ≤ n) (hD : D = n / 100000) (ha : Avoids A n)
    (hx : X ⊆ A ∩ Icc (n / 9 - D) (n / 9 + n / 144))
    (hy : Y ⊆ A ∩ Icc (2 * n / 9 - D) (2 * n / 9 + n / 144))
    (hz : Z ⊆ A ∩ Icc (3 * n / 9 - D) (3 * n / 9 + n / 144))
    (hsx : 2 ≤ X.card) (hsy : 2 ≤ Y.card) (hsz : 2 ≤ Z.card) :
    X.card + Y.card + Z.card + 2 * n / 3 ≤
      (n / 9 + n / 144) + (2 * n / 9 + n / 144) + (3 * n / 9 + n / 144) + 3 := by
  have hX := card_le_card (hx.trans inter_subset_right)
  have hY := card_le_card (hy.trans inter_subset_right)
  have hZ := card_le_card (hz.trans inter_subset_right)
  rw [Nat.card_Icc] at hX hY hZ
  have h₁ := ten_high_left_rank (i := 2) (j := 2) (k := 1) ha hx hy hz
    (by omega) (by omega) (by omega) (by decide) (by decide) hsx hsy (by omega) (by omega)
  have h₂ := ten_high_left_rank (i := 1) (j := 1) (k := 2) ha hx hy hz
    (by omega) (by omega) (by omega) (by decide) (by decide) (by omega) (by omega) hsz (by omega)
  omega

/-- A prefix reaching the interval count has at least two terms
on each side of every band. Count the lower sides immediately. -/
theorem eighth_plateau_split {A : Finset ℕ} {n D : ℕ}
    (hd : 420 ∣ n) (hn : 10 ^ 10 ≤ n) (hD : D = n / 100000) (ha : Avoids A n)
    (hsize : n / 12 ≤ A.card)
    (hlocal : ∀ x ∈ A, x ∈ Icc 1 D ∨ x ∈ Icc (n / 9 - D) (n / 8 + D) ∨
      x ∈ Icc (2 * n / 9 - D) (2 * n / 8 + D) ∨ x ∈ Icc (3 * n / 9 - D) (3 * n / 8 + D)) :
    ∃ E R S T : Finset ℕ, E ⊆ A ∩ Icc 1 D ∧
      R ⊆ A ∩ Ioc (n / 9 + n / 144) (n / 8 + D) ∧
      S ⊆ A ∩ Ioc (2 * n / 9 + n / 144) (2 * n / 8 + D) ∧
      T ⊆ A ∩ Ioc (3 * n / 9 + n / 144) (3 * n / 8 + D) ∧
      2 ≤ R.card ∧ 2 ≤ S.card ∧ 2 ≤ T.card ∧
      A.card + 2 * n / 3 ≤ E.card + R.card + S.card + T.card +
        (n / 9 + n / 144) + (2 * n / 9 + n / 144) + (3 * n / 9 + n / 144) + 3 := by
  let E := A ∩ Icc 1 D
  let X := A ∩ Icc (n / 9 - D) (n / 9 + n / 144)
  let Y := A ∩ Icc (2 * n / 9 - D) (2 * n / 9 + n / 144)
  let Z := A ∩ Icc (3 * n / 9 - D) (3 * n / 9 + n / 144)
  let R := A ∩ Ioc (n / 9 + n / 144) (n / 8 + D)
  let S := A ∩ Ioc (2 * n / 9 + n / 144) (2 * n / 8 + D)
  let T := A ∩ Ioc (3 * n / 9 + n / 144) (3 * n / 8 + D)
  have hsub : A ⊆ E ∪ X ∪ Y ∪ Z ∪ R ∪ S ∪ T := by
    intro x hx
    have h := hlocal x hx
    simp only [mem_Icc] at h
    simp only [E, X, Y, Z, R, S, T, mem_union, mem_inter, hx, true_and, mem_Icc, mem_Ioc]
    omega
  have hcard : A.card ≤ E.card + X.card + Y.card + Z.card + R.card + S.card + T.card := by
    refine (card_le_card hsub).trans ?_
    iterate 6 refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
    exact le_rfl
  have hpieces : 2 ≤ X.card ∧ 2 ≤ Y.card ∧ 2 ≤ Z.card ∧
      2 ≤ R.card ∧ 2 ≤ S.card ∧ 2 ≤ T.card := by
    have he := card_le_card (show E ⊆ Icc 1 D from inter_subset_right)
    have hx := card_le_card
      (show X ⊆ Icc (n / 9 - D) (n / 9 + n / 144) from inter_subset_right)
    have hy := card_le_card
      (show Y ⊆ Icc (2 * n / 9 - D) (2 * n / 9 + n / 144) from inter_subset_right)
    have hz := card_le_card
      (show Z ⊆ Icc (3 * n / 9 - D) (3 * n / 9 + n / 144) from inter_subset_right)
    have hr := card_le_card
      (show R ⊆ Ioc (n / 9 + n / 144) (n / 8 + D) from inter_subset_right)
    have hs := card_le_card
      (show S ⊆ Ioc (2 * n / 9 + n / 144) (2 * n / 8 + D) from inter_subset_right)
    have ht := card_le_card
      (show T ⊆ Ioc (3 * n / 9 + n / 144) (3 * n / 8 + D) from inter_subset_right)
    simp only [Nat.card_Icc, Nat.card_Ioc] at he hx hy hz hr hs ht
    omega
  obtain ⟨hx, hy, hz, hr, hs, ht⟩ := hpieces
  have := eighth_plateau_left (X := X) (Y := Y) (Z := Z) hd hn hD ha
    Subset.rfl Subset.rfl Subset.rfl hx hy hz
  exact ⟨E, R, S, T, Subset.rfl, Subset.rfl, Subset.rfl, Subset.rfl, hr, hs, ht, by omega⟩

end Erdos361.Reciprocal
