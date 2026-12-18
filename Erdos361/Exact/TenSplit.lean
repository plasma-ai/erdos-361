module

public import Erdos361.Exact.TenLocal
import Erdos361.Exact.Prefix
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# The three bands at 3/10

Write n = 10V = 11U + r and t = V - U. Split each band after t/2 sites past its left
endpoint. Confinement and a total size of at least 6t leave each
of the six pieces large enough for the rank inequalities.
-/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

/-- The low terms can supply twice their count less one at cost
at most three times the width of the low interval. -/
theorem ten_prefix {E : Finset ℕ} {D : ℕ} (hE : E ⊆ Icc 1 D) :
    ∃ S ⊆ E, 2 * E.card ≤ (∑ x ∈ S, x) + 1 ∧ (∑ x ∈ S, x) ≤ 3 * D := by
  rcases Nat.eq_zero_or_pos E.card with he | he
  · exact ⟨∅, empty_subset _, by simp [he]⟩
  have hcard := card_le_card hE
  rw [Nat.card_Icc] at hcard
  obtain ⟨S, hs, hl, hu⟩ := exists_prefix_sum hE (z := 0) (L := 0) (by decide) he
  exact ⟨S, hs, by omega, by omega⟩

/-- A sum from four disjoint parts of an avoiding set cannot hit the target. -/
theorem ten_no_sum {A E X Y Z : Finset ℕ} {n : ℕ} (ha : Avoids A n)
    (he : E ⊆ A) (hx : X ⊆ A) (hy : Y ⊆ A) (hz : Z ⊆ A)
    (hex : ∀ e ∈ E, ∀ x ∈ X, e < x) (hey : ∀ e ∈ E, ∀ y ∈ Y, e < y)
    (hez : ∀ e ∈ E, ∀ z ∈ Z, e < z) (hxy : ∀ x ∈ X, ∀ y ∈ Y, x < y)
    (hxz : ∀ x ∈ X, ∀ z ∈ Z, x < z) (hyz : ∀ y ∈ Y, ∀ z ∈ Z, y < z) :
    (∑ e ∈ E, e) + (∑ x ∈ X, x) + (∑ y ∈ Y, y) + (∑ z ∈ Z, z) ≠ n := by
  have hdis {B C : Finset ℕ} (h : ∀ b ∈ B, ∀ c ∈ C, b < c) : Disjoint B C :=
    disjoint_left.mpr fun x hb hc => (lt_irrefl x) (h x hb x hc)
  have h := ha (E ∪ X ∪ Y ∪ Z) (mem_powerset.mpr
    (union_subset (union_subset (union_subset he hx) hy) hz))
  rw [sum_union (disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨hdis hez, hdis hxz⟩, hdis hyz⟩),
    sum_union (disjoint_union_left.mpr ⟨hdis hey, hdis hxy⟩), sum_union (hdis hex)] at h
  exact h

/-- Each part on either side of the three split points has at least
six terms whenever the full set reaches the leading bound. -/
theorem ten_split {A : Finset ℕ} {U V t r D : ℕ}
    (hn : 10 * V = 11 * U + r) (hrem : r ≤ 10) (hw : U + t = V)
    (hA : A ⊆ Icc 1 (3 * V))
    (ha : Avoids A (10 * V)) (hD : 1200 ≤ D) (ht : 100 * D ≤ t)
    (hH : 1000 * (Ioc U V \ A).card ≤ D) (hsize : 6 * t ≤ A.card) :
    ∃ E X Y Z R S T : Finset ℕ,
      E ⊆ A ∩ Icc 1 D ∧
      X ⊆ A ∩ Icc (U - D) (U + t / 2) ∧
      Y ⊆ A ∩ Icc (2 * U - D) (2 * U + t / 2) ∧
      Z ⊆ A ∩ Icc (3 * U - D) (3 * U + t / 2) ∧
      R ⊆ A ∩ Ioc (U + t / 2) (V + D) ∧
      S ⊆ A ∩ Ioc (2 * U + t / 2) (2 * V + D) ∧
      T ⊆ A ∩ Ioc (3 * U + t / 2) (3 * V) ∧
      6 ≤ X.card ∧ 6 ≤ Y.card ∧ 6 ≤ Z.card ∧ 6 ≤ R.card ∧ 6 ≤ S.card ∧ 6 ≤ T.card ∧
      A.card ≤ E.card + X.card + Y.card + Z.card + R.card + S.card + T.card := by
  let E := A ∩ Icc 1 D
  let X := A ∩ Icc (U - D) (U + t / 2)
  let Y := A ∩ Icc (2 * U - D) (2 * U + t / 2)
  let Z := A ∩ Icc (3 * U - D) (3 * U + t / 2)
  let R := A ∩ Ioc (U + t / 2) (V + D)
  let S := A ∩ Ioc (2 * U + t / 2) (2 * V + D)
  let T := A ∩ Ioc (3 * U + t / 2) (3 * V)
  have hsub : A ⊆ E ∪ X ∪ Y ∪ Z ∪ R ∪ S ∪ T := by
    intro x hx
    have hp := (mem_Icc.mp (hA hx)).1
    have h := ten_round_local hn hrem hA ha hD hH hx
    simp only [E, X, Y, Z, R, S, T, mem_union, mem_inter, hx, true_and, mem_Icc, mem_Ioc]
    omega
  have hcard : A.card ≤ E.card + X.card + Y.card + Z.card + R.card + S.card + T.card := by
    refine (card_le_card hsub).trans ?_
    iterate 6 refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
    exact le_rfl
  refine ⟨E, X, Y, Z, R, S, T, Subset.rfl, Subset.rfl, Subset.rfl, Subset.rfl,
    Subset.rfl, Subset.rfl, Subset.rfl, ?_, ?_, ?_, ?_, ?_, ?_, hcard⟩
  all_goals
    have he := card_le_card (show E ⊆ Icc 1 D from inter_subset_right)
    have hx := card_le_card (show X ⊆ Icc (U - D) (U + t / 2) from inter_subset_right)
    have hy := card_le_card (show Y ⊆ Icc (2 * U - D) (2 * U + t / 2) from inter_subset_right)
    have hz := card_le_card (show Z ⊆ Icc (3 * U - D) (3 * U + t / 2) from inter_subset_right)
    have hr := card_le_card (show R ⊆ Ioc (U + t / 2) (V + D) from inter_subset_right)
    have hs := card_le_card (show S ⊆ Ioc (2 * U + t / 2) (2 * V + D) from inter_subset_right)
    have ht' := card_le_card (show T ⊆ Ioc (3 * U + t / 2) (3 * V) from inter_subset_right)
    simp only [Nat.card_Icc, Nat.card_Ioc] at he hx hy hz hr hs ht'
    omega

end Erdos361.Reciprocal
