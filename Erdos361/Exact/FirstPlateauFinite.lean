module

public import Erdos361.Exact.FirstPlateauEdges
import Erdos361.Exact.FirstPlateauMiddle
import Erdos361.Exact.FirstPlateauTop
import Erdos361.Exact.OuterPairs

/-! # The two finite counts from order-four stability -/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

/-- The middle and top counts use disjoint sets of empty pairs. -/
theorem first_plateau_high_upper {n N : ℕ} {A : Finset ℕ}
    (hd : 60 ∣ n) (hn : 10 ^ 12 ≤ n) (hl : n / 4 ≤ N) (hu : 10 * N ≤ 3 * n)
    (hA : A ⊆ Icc 1 (n - N - 1)) (ha : Avoids A n)
    (hh : 10 ^ 9 * (Ioc (n / 5) (n / 4) \ A).card ≤ n) :
    A.card ≤ n / 2 - N + n / 20 + 1 := by
  let B := 4 * (4 * ((Ioc (n / 5) (n / 4) \ A).card + 4) + 2)
  have hb : 1000000 * B ≤ n := by unfold B; omega
  have he : ∀ x ∈ A, x ≤ N → x ≤ B ∨ (n / 5 < x + B ∧ x ≤ n / 4 + B) :=
    first_plateau_edges hd hn hu ha hh
  have hmid := first_plateau_middle hd hn hb ha (by
    intro x hx hxB hxW
    exact ((he x hx (by omega)).resolve_left hxB.not_ge).1)
  have htop := first_plateau_top ha hd hn hb
  have hsub : A ∩ Icc 1 N ⊆ (A ∩ Icc 1 B ∪ A ∩ Ioc (9 * n / 40) (n / 4 + B)) ∪
      A ∩ Ioc B (9 * n / 40) := by
    intro x hx
    obtain ⟨hx, hxI⟩ := mem_inter.mp hx
    obtain ⟨h1, hN⟩ := mem_Icc.mp hxI
    have := he x hx hN
    simp only [mem_union, mem_inter, hx, true_and, mem_Icc, mem_Ioc]
    omega
  have hpre := (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  let empty := fun y => y ∉ A ∧ n - y ∉ A
  let L := (Icc (n / 3) (9 * n / 20)).filter empty
  let R := (Ioc (9 * n / 20) (n / 2)).filter empty
  have hdis : Disjoint L R := by
    refine disjoint_left.mpr fun x hx hx' => ?_
    have := mem_Icc.mp (mem_filter.mp hx).1
    have := mem_Ioc.mp (mem_filter.mp hx').1
    omega
  have hp : L ∪ R ⊆ (Ioc N (n / 2)).filter empty := by
    intro y hy
    rcases mem_union.mp hy with h | h
    · obtain ⟨hi, hem⟩ := mem_filter.mp h
      have := mem_Icc.mp hi
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, hem⟩
    · obtain ⟨hi, hem⟩ := mem_filter.mp h
      have := mem_Ioc.mp hi
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, hem⟩
  have hh' := card_le_card hp
  rw [card_union_of_disjoint hdis] at hh'
  unfold L R empty at hh'
  have := outer_pairs (N := N) (by omega) hA ha
  omega

theorem first_plateau_finite {n N : ℕ} (hd : 60 ∣ n) (hn : 10 ^ 12 ≤ n)
    (hl : n / 4 ≤ N) (hu : 10 * N ≤ 3 * n)
    (hc : ∀ A ⊆ Icc 1 N, Avoids A n → n / 20 ≤ A.card →
      10 ^ 9 * (Ioc (n / 5) (n / 4) \ A).card ≤ n) :
    intervalMaximumSize N n = n / 20 + 4 ∧
    intervalMaximumSize (n - N - 1) n = n / 2 - N + n / 20 + 1 := by
  obtain ⟨hlo, hhi⟩ := first_plateau_lower hd hn hl hu
  constructor
  · refine le_antisymm (intervalMaximumSize_le ?_) hlo
    intro A hA ha
    by_contra! h
    exact h.not_ge (first_plateau_low_upper hd hn hl hu hA ha (hc _ hA ha (by omega)))
  · refine le_antisymm (intervalMaximumSize_le ?_) hhi
    intro A hA ha
    by_contra! h
    have hp := outer_pairs (N := N) (by omega) hA ha
    have hav : Avoids (A ∩ Icc 1 N) n := fun B hB =>
      ha B (mem_powerset.mpr ((mem_powerset.mp hB).trans inter_subset_left))
    have hh := hc _ inter_subset_right hav (by omega)
    apply h.not_ge (first_plateau_high_upper hd hn hl hu hA ha ?_)
    exact (Nat.mul_le_mul_left _ (card_le_card
      (sdiff_subset_sdiff (Subset.refl _) inter_subset_left))).trans hh

end Erdos361.Reciprocal
