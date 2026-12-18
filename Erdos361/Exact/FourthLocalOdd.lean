module

public import Erdos361.Exact.FourthLocalOddPrefix
import Erdos361.Exact.FourthLocalOddBoundary
import Erdos361.Exact.FourthLocalOddBottom
import Erdos361.Exact.FourthLocalOddEven
import Erdos361.Exact.FourthLocalOddFill
import Erdos361.Exact.FourthLocalOddTop
import Erdos361.Exact.OuterPairs
import Mathlib.Data.Finset.Max

/-! # Both upper bounds for the odd progression at the fourth-band join -/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

/-- Each missing odd near the top allows at most one additional
even term. Otherwise a short even prefix and four odds hit the target. -/
theorem fourth_local_odd_cost {D N : ℕ} {A : Finset ℕ}
    (hd : 2 ∣ D) (hn : 10 ^ 18 ≤ D) (ha : Avoids A (30 * D))
    (hN : 7 * D - 1 ≤ N ∧ N ≤ 7 * D)
    (hh : 10 ^ 14 * ((Ioc (5 * D) N).filter (fun x => x % 2 = 1) \ A).card ≤ D)
    (heven : ∀ x ∈ A, x ≤ 7 * D → x % 2 = 0 → x ≤ 2 * D + D / 10 ^ 8) :
    let E := (A ∩ Icc 1 N).filter (fun x => x % 2 = 0)
    let H := ((Ioc (6 * D) (7 * D)).filter (fun x => x % 2 = 1) \ A).card
    E.card + 2 ≤ triangularInverse (2 * D + 5) + H ∧ E.card ≤ D / 100 := by
  let E := (A ∩ Icc 1 N).filter (fun x => x % 2 = 0)
  let H := ((Ioc (6 * D) (7 * D)).filter (fun x => x % 2 = 1) \ A).card
  have hs : (Ioc (6 * D) (7 * D)).filter (fun x => x % 2 = 1) ⊆
      (Ioc (5 * D) N).filter (fun x => x % 2 = 1) := by
    intro x hx
    obtain ⟨hx, ho⟩ := mem_filter.mp hx
    have := mem_Ioc.mp hx
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, ho⟩
  have ht : 10 ^ 14 * H ≤ D :=
    (Nat.mul_le_mul_left _ (card_le_card (sdiff_subset_sdiff hs (Subset.refl _)))).trans hh
  have hE : E ⊆ Icc 1 (2 * D + D / 10 ^ 8) := by
    intro x hx
    obtain ⟨hx, ho⟩ := mem_filter.mp hx
    obtain ⟨hx, hi⟩ := mem_inter.mp hx
    have := mem_Icc.mp hi
    exact mem_Icc.mpr ⟨this.1, heven x hx (by omega) ho⟩
  have he : ∀ x ∈ E, x % 2 = 0 := fun _ hx => (mem_filter.mp hx).2
  have hbound : E.card + 2 ≤ triangularInverse (2 * D + 5) + H := by
    by_contra! h
    obtain ⟨S, hS, hz, hl, hu⟩ := fourth_local_odd_prefix hn ht hE he (by omega)
    obtain ⟨B, hB, hsum⟩ := fourth_local_odd_top hd hn ht hz hl hu
    have hdis : Disjoint B S := by
      refine disjoint_left.mpr fun x hx hy => ?_
      have := (mem_filter.mp (mem_inter.mp (hB hx)).2).2
      have := he x (hS hy)
      omega
    have hsub : E ⊆ A := (filter_subset _ _).trans inter_subset_left
    apply ha (B ∪ S) (mem_powerset.mpr
      (union_subset (hB.trans inter_subset_left) (hS.trans hsub)))
    rwa [sum_union hdis]
  exact ⟨hbound, by
    change E.card ≤ _
    have := fourth_local_odd_inverse hn
    omega⟩

/-- Earlier odd terms and all even terms cost at most D, apart
from the empty pairs charged near twice and three times 5D.
For a large even step the omitted final interval already suffices. -/
private theorem fourth_local_odd_earlier {D v : ℕ} {A E : Finset ℕ}
    (hd : 2 ∣ D) (hn : 10 ^ 18 ≤ D) (ha : Avoids A (30 * D))
    (hsmall : ∀ x ∈ A, x ≤ 7 * D → x % 2 = 1 → 5 * D ≤ x + D / 10 ^ 8)
    (hv : v ≤ 2 * D + D / 10 ^ 8) (hve : v % 2 = 0)
    (hE : ∀ x ∈ E, 1 ≤ x ∧ x ≤ v ∧ x % 2 = 0) (hcount : E.card ≤ D / 100) :
    ((A ∩ Icc 1 (7 * D - 1 - v)).filter (fun x => x % 2 = 1)).card + E.card ≤ D +
      ((Ioc (19 * D / 2 + v) (15 * D)).filter (fun y => y ∉ A ∧ 30 * D - y ∉ A)).card := by
  rcases le_or_gt v (D / 10) with h | h
  · have hb := fourth_local_odd_boundary hd hn ha hsmall h hve
    have hle : E.card ≤ v / 2 := by
      rw [← show (Ioc 0 (v / 2)).card = v / 2 by rw [Nat.card_Ioc, Nat.sub_zero]]
      apply card_le_card_of_injOn (fun x : ℕ => x / 2)
      · intro x hx
        have := hE x hx
        change x / 2 ∈ Ioc 0 (v / 2)
        exact mem_Ioc.mpr ⟨by omega, by omega⟩
      intro x hx y hy heq
      have := hE x hx
      have := hE y hy
      dsimp at heq
      omega
    have he := card_le_card (filter_subset_filter (fun y => y ∉ A ∧ 30 * D - y ∉ A)
      (show Ioc (19 * D / 2 + D / 10) (15 * D) ⊆ Ioc (19 * D / 2 + v) (15 * D) by
        intro y hy
        have := mem_Ioc.mp hy
        exact mem_Ioc.mpr ⟨by omega, by omega⟩))
    omega
  let B := (A ∩ Icc 1 (7 * D - 1 - v)).filter (fun x => x % 2 = 1)
  let T := Icc ((5 * D - D / 10 ^ 8) / 2) ((7 * D - 1 - v) / 2)
  have hle : B.card ≤ T.card := by
    apply card_le_card_of_injOn (fun x : ℕ => x / 2)
    · intro x hx
      obtain ⟨hx, ho⟩ := mem_filter.mp hx
      obtain ⟨hx, hi⟩ := mem_inter.mp hx
      have := mem_Icc.mp hi
      have := hsmall x hx (by omega) ho
      change x / 2 ∈ T
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    intro x hx y hy heq
    have := (mem_filter.mp hx).2
    have := (mem_filter.mp hy).2
    dsimp at heq
    omega
  unfold T at hle
  rw [Nat.card_Icc] at hle
  change B.card + E.card ≤ _
  omega

set_option maxHeartbeats 500000 in
/-- The maximum even term charges the final odd terms to the
first region of empty pairs. Earlier terms use the disjoint remainder. -/
theorem fourth_local_odd_reflected {D : ℕ} {A : Finset ℕ}
    (hd : 2 ∣ D) (hn : 10 ^ 18 ≤ D)
    (hA : A ⊆ Icc 1 (30 * D - (7 * D - 1) - 1)) (ha : Avoids A (30 * D))
    (hsmall : ∀ x ∈ A, x ≤ 7 * D → x % 2 = 1 → 5 * D ≤ x + D / 10 ^ 8)
    (heven : ∀ x ∈ A, x ≤ 7 * D → x % 2 = 0 → x ≤ 2 * D + D / 10 ^ 8)
    (hterminal : ∀ x : ℕ, x % 2 = 1 → 19 * D ≤ 2 * x → 2 * x ≤ 24 * D → x ∉ A)
    (hcount : ((A ∩ Icc 1 (7 * D - 1)).filter (fun x => x % 2 = 0)).card ≤ D / 100) :
    A.card ≤ 15 * D - (7 * D - 1) + D := by
  let C := A ∩ Icc 1 (7 * D - 1)
  let E := C.filter (fun x => x % 2 = 0)
  let v := (insert 0 E).max' (insert_nonempty _ _)
  have hv : v = 0 ∨ v ∈ E := mem_insert.mp (max'_mem _ (insert_nonempty 0 E))
  have hE : ∀ x ∈ E, 1 ≤ x ∧ x ≤ v ∧ x % 2 = 0 := by
    intro x hx
    have hle : x ≤ v := le_max' _ x (mem_insert_of_mem hx)
    obtain ⟨hx, he⟩ := mem_filter.mp hx
    exact ⟨(mem_Icc.mp (mem_inter.mp hx).2).1, hle, he⟩
  have hv' : v ≤ 2 * D + D / 10 ^ 8 ∧ v % 2 = 0 := by
    rcases hv with h | h
    · omega
    obtain ⟨hi, he⟩ := mem_filter.mp h
    obtain ⟨hA', hm⟩ := mem_inter.mp hi
    have := mem_Icc.mp hm
    exact ⟨heven v hA' (by omega) he, he⟩
  let B := (A ∩ Icc 1 (7 * D - 1 - v)).filter (fun x => x % 2 = 1)
  let T := (A ∩ Icc (7 * D - v) (7 * D - 1)).filter (fun x => x % 2 = 1)
  have hsub : C ⊆ (B ∪ E) ∪ T := by
    intro x hx
    obtain ⟨hx, hi⟩ := mem_inter.mp hx
    have := mem_Icc.mp hi
    simp only [B, E, T, C, mem_union, mem_filter, mem_inter, hx, true_and, mem_Icc]
    omega
  have hc := (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  let empty := fun y => y ∉ A ∧ 30 * D - y ∉ A
  let L := (Icc (7 * D) (19 * D / 2 + v)).filter empty
  let R := (Ioc (19 * D / 2 + v) (15 * D)).filter empty
  have ht : T.card ≤ L.card := by
    rcases hv with h | h
    · have hz : T = ∅ := by
        refine eq_empty_iff_forall_notMem.mpr fun x hx => ?_
        have := mem_Icc.mp (mem_inter.mp (mem_filter.mp hx).1).2
        omega
      simp [hz]
    obtain ⟨hi, he⟩ := mem_filter.mp h
    obtain ⟨hA', hm⟩ := mem_inter.mp hi
    have := mem_Icc.mp hm
    exact fourth_local_odd_even hd hn ha heven hterminal hA' (by omega) (by omega) he
  have hb : B.card + E.card ≤ D + R.card :=
    fourth_local_odd_earlier hd hn ha hsmall hv'.1 hv'.2 hE hcount
  have hd' : Disjoint L R := by
    refine disjoint_left.mpr fun x hx hy => ?_
    have := mem_Icc.mp (mem_filter.mp hx).1
    have := mem_Ioc.mp (mem_filter.mp hy).1
    omega
  have hp : L ∪ R ⊆ (Ioc (7 * D - 1) (30 * D / 2)).filter empty := by
    intro x hx
    rcases mem_union.mp hx with h | h
    · obtain ⟨hi, he⟩ := mem_filter.mp h
      have := mem_Icc.mp hi
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, he⟩
    · obtain ⟨hi, he⟩ := mem_filter.mp h
      have := mem_Ioc.mp hi
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, he⟩
  have hslots := card_le_card hp
  rw [card_union_of_disjoint hd'] at hslots
  have ho := outer_pairs (N := 7 * D - 1) (by omega) hA ha
  change A.card + ((Ioc (7 * D - 1) (30 * D / 2)).filter empty).card ≤
    C.card + (30 * D / 2 - (7 * D - 1)) at ho
  omega

/-- Six-term completion controls the earlier odds. Missing later
odds pay for the correction to the even count. -/
theorem fourth_local_odd_low {n N : ℕ} {A : Finset ℕ} (hd : 60060 ∣ n)
    (hn : 10 ^ 24 ≤ n) (hN : N = 7 * n / 30) (hA : A ⊆ Icc 1 N) (ha : Avoids A n)
    (hh : 10 ^ 18 * ((Ioc (n / 6) N).filter (fun x => x % 2 = 1) \ A).card ≤ n) :
    A.card ≤ n / 30 + 2 + triangularInverse (n - 4 * N + 5) := by
  obtain ⟨D, hd', rfl⟩ : ∃ D : ℕ, 2 ∣ D ∧ n = 30 * D := ⟨n / 30, by omega, by omega⟩
  have hn' : 10 ^ 18 ≤ D := by omega
  have he : N = 7 * D := by omega
  rw [he] at hA hh ⊢
  rw [show 30 * D / 6 = 5 * D by omega] at hh
  rw [show 30 * D / 30 = D by omega, show 30 * D - 4 * (7 * D) = 2 * D by omega]
  have h₁ : 10 ^ 14 * ((Ioc (5 * D) (7 * D)).filter (fun x => x % 2 = 1) \ A).card ≤ D :=
    by omega
  have hsub : Ioc (5 * D) (7 * D - 1) ⊆ Ioc (5 * D) (7 * D) := by
    intro x hx
    have := mem_Ioc.mp hx
    exact mem_Ioc.mpr ⟨by omega, by omega⟩
  obtain ⟨hmin, hmax, -⟩ := fourth_local_odd_fill hd' hn' ha
    ((Nat.mul_le_mul_left _ (card_le_card
      (sdiff_subset_sdiff (filter_subset_filter _ hsub) (Subset.refl _)))).trans h₁)
  let E := (A ∩ Icc 1 (7 * D)).filter (fun x => x % 2 = 0)
  let B := (A ∩ Icc 1 (6 * D)).filter (fun x => x % 2 = 1)
  let T := (Ioc (6 * D) (7 * D)).filter (fun x => x % 2 = 1)
  have heven : E.card + 2 ≤ triangularInverse (2 * D + 5) + (T \ A).card :=
    (fourth_local_odd_cost (N := 7 * D) hd' hn' ha ⟨by omega, le_rfl⟩ h₁ hmax).1
  have hodd : B.card ≤ D / 2 + 4 := fourth_local_odd_bottom hd' hn' ha hmin
  have ht : T.card ≤ (Ioc (3 * D) (7 * D / 2)).card := by
    apply card_le_card_of_injOn (fun x : ℕ => (x + 1) / 2)
    · intro x hx
      obtain ⟨hx, ho⟩ := mem_filter.mp hx
      have := mem_Ioc.mp hx
      change (x + 1) / 2 ∈ Ioc (3 * D) (7 * D / 2)
      exact mem_Ioc.mpr ⟨by omega, by omega⟩
    intro x hx y hy heq
    have := (mem_filter.mp hx).2
    have := (mem_filter.mp hy).2
    dsimp at heq
    omega
  rw [Nat.card_Ioc] at ht
  have hcover : A ⊆ E ∪ B ∪ (T ∩ A) := by
    intro x hx
    have := mem_Icc.mp (hA hx)
    simp only [E, B, T, mem_union, mem_inter, mem_filter, hx, true_and, and_true, mem_Icc, mem_Ioc]
    omega
  have hc := (card_le_card hcover).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  have := card_sdiff_add_card_inter T A
  omega

/-- The reflected count uses two disjoint ranges of empty pairs,
one for the upper odd sites and one for the lower boundary. -/
theorem fourth_local_odd_high_strict {n N : ℕ} {A : Finset ℕ} (hd : 60060 ∣ n)
    (hn : 10 ^ 24 ≤ n) (hN : N = 7 * n / 30 - 1)
    (hA : A ⊆ Icc 1 (n - N - 1)) (ha : Avoids A n)
    (hh : 10 ^ 18 * ((Ioc (n / 6) N).filter (fun x => x % 2 = 1) \ A).card ≤ n) :
    A.card ≤ n / 2 - N + n / 30 := by
  obtain ⟨D, hd', rfl⟩ : ∃ D : ℕ, 2 ∣ D ∧ n = 30 * D := ⟨n / 30, by omega, by omega⟩
  have hn' : 10 ^ 18 ≤ D := by omega
  have he : N = 7 * D - 1 := by omega
  rw [he] at hA hh ⊢
  rw [show 30 * D / 6 = 5 * D by omega] at hh
  rw [show 30 * D / 30 = D by omega, show 30 * D / 2 = 15 * D by omega]
  have h₁ : 10 ^ 14 * ((Ioc (5 * D) (7 * D - 1)).filter (fun x => x % 2 = 1) \ A).card ≤ D :=
    by omega
  obtain ⟨hmin, hmax, ht⟩ := fourth_local_odd_fill hd' hn' ha h₁
  have hcost := fourth_local_odd_cost (N := 7 * D - 1) hd' hn' ha ⟨le_rfl, by omega⟩ h₁ hmax
  exact fourth_local_odd_reflected hd' hn' hA ha hmin hmax ht hcost.2

/-- In particular, the odd progression is strictly below the reflected plateau. -/
theorem fourth_local_odd_high {n N : ℕ} {A : Finset ℕ} (hd : 60060 ∣ n)
    (hn : 10 ^ 24 ≤ n) (hN : N = 7 * n / 30 - 1)
    (hA : A ⊆ Icc 1 (n - N - 1)) (ha : Avoids A n)
    (hh : 10 ^ 18 * ((Ioc (n / 6) N).filter (fun x => x % 2 = 1) \ A).card ≤ n) :
    A.card ≤ n / 2 - N + n / 30 + 1 :=
  (fourth_local_odd_high_strict hd hn hN hA ha hh).trans (Nat.le_succ _)

end Erdos361.Reciprocal
