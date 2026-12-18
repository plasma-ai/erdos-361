module

public import Erdos361.Exact.CriticalMultiples
import Erdos361.Exact.OuterPairs

/-!
# Counting near the multiples of four

The target has residue two. Two distinct terms of the same odd
residue suffice to hit that class. At the reflected cutoff even
one such term in the prefix forces three empty pairs.
-/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

/-- A fixed tolerance suffices through the endpoint four ninths. -/
def FourDense (N n : ℕ) (A : Finset ℕ) : Prop :=
  100000 * ((multiplesInInterval N 4 \ A).card + 1) ≤ n

theorem FourDense.mono {N n : ℕ} {A B : Finset ℕ} (hd : FourDense N n A) (h : A ⊆ B) :
    FourDense N n B := by
  have := card_le_card (sdiff_subset_sdiff (Subset.refl (multiplesInInterval N 4)) h)
  unfold FourDense at *
  omega

private theorem four_pair {A : Finset ℕ} {N n x y : ℕ}
    (hl : n ≤ 4 * N) (ha : Avoids A n) (hd : FourDense N n A)
    (hx : x ∈ A) (hy : y ∈ A) (hne : x ≠ y) (hx4 : ¬ 4 ∣ x)
    (hy4 : y ∉ multiplesInInterval N 4)
    (hmod : 4 ∣ n - (x + y)) (hgap : 100 * (x + y) ≤ 99 * n) : False := by
  have hB : {x, y} ⊆ A \ multiplesInInterval N 4 := by
    refine insert_subset (mem_sdiff.mpr ⟨hx, ?_⟩) (singleton_subset_iff.mpr
      (mem_sdiff.mpr ⟨hy, hy4⟩))
    intro h
    obtain ⟨i, _, rfl⟩ := mem_image.mp h
    exact hx4 (dvd_mul_right _ _)
  unfold FourDense at hd
  refine forbid_deficit_of_multiples (k := 5) (by decide) ha hB ?_ ?_ (by omega) ?_
  all_goals rw [sum_pair hne]; omega

private theorem four_odd {A : Finset ℕ} {N n x : ℕ} (h2 : 2 ∣ n) (h4 : ¬ 4 ∣ n)
    (hl : n ≤ 4 * N) (hu : 20 * N ≤ 9 * n) (ha : Avoids A n) (hd : FourDense N n A)
    (hx : x ∈ A) (hxN : x ≤ N) (hx4 : ¬ 4 ∣ x) : x % 4 = 1 ∨ x % 4 = 3 := by
  by_contra h
  have hB : {x} ⊆ A \ multiplesInInterval N 4 := by
    refine singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hx, ?_⟩)
    intro hm
    obtain ⟨i, _, rfl⟩ := mem_image.mp hm
    exact hx4 (dvd_mul_right _ _)
  unfold FourDense at hd
  refine forbid_deficit_of_multiples (k := 5) (by decide) ha hB ?_ ?_ (by omega) ?_
  all_goals rw [sum_singleton]; omega

theorem four_upper {A : Finset ℕ} {N n : ℕ} (h2 : 2 ∣ n) (h4 : ¬ 4 ∣ n)
    (hl : n ≤ 4 * N) (hu : 20 * N ≤ 9 * n) (hA : A ⊆ Icc 1 N) (ha : Avoids A n)
    (hd : FourDense N n A) : A.card ≤ N / 4 + 2 := by
  let D := A \ multiplesInInterval N 4
  have hinfo (x : ℕ) (hx : x ∈ D) : x ∈ A ∧ x ≤ N ∧ ¬ 4 ∣ x := by
    obtain ⟨hxA, hx4⟩ := mem_sdiff.mp hx
    obtain ⟨hx1, hxN⟩ := mem_Icc.mp (hA hxA)
    refine ⟨hxA, hxN, fun h => hx4 ?_⟩
    exact mem_image.mpr ⟨x / 4, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  have hmaps : Set.MapsTo (fun x => x % 4) D ({1, 3} : Finset ℕ) := by
    intro x hx
    obtain ⟨hxA, hxN, hx4⟩ := hinfo x hx
    simpa using four_odd h2 h4 hl hu ha hd hxA hxN hx4
  have hinj : Set.InjOn (fun x => x % 4) D := by
    intro x hx y hy heq
    obtain ⟨hxA, hxN, hx4⟩ := hinfo x hx
    obtain ⟨hyA, hyN, _⟩ := hinfo y hy
    have := four_odd h2 h4 hl hu ha hd hxA hxN hx4
    change x % 4 = y % 4 at heq
    by_contra hne
    exact four_pair hl ha hd hxA hyA hne hx4 (mem_sdiff.mp hy).2 (by omega) (by omega)
  have hfew : D.card ≤ 2 := (card_le_card_of_injOn _ hmaps hinj).trans (by decide)
  have hcount : D.card + (A ∩ multiplesInInterval N 4).card = A.card :=
    card_sdiff_add_card_inter _ _
  have hmul := (card_le_card (inter_subset_right (s₁ := A) (s₂ := multiplesInInterval N 4))).trans_eq
    (multiplesInInterval_card N (by decide : 0 < 4))
  omega

/-- An exceptional prefix term rules out both members of three pairs
above the prefix. The earlier count permits at most two empty pairs. -/
theorem four_upper_high {A : Finset ℕ} {N n : ℕ} (h2 : 2 ∣ n) (h4 : ¬ 4 ∣ n)
    (hl : n ≤ 4 * N) (hu : 20 * N ≤ 9 * n) (hA : A ⊆ Icc 1 (n - N - 1)) (ha : Avoids A n)
    (hd : FourDense N n (A ∩ Icc 1 N)) : A.card ≤ n / 2 - N + N / 4 := by
  have hd' := hd.mono inter_subset_left
  have hn : 100000 ≤ n := by unfold FourDense at hd; omega
  have hp := outer_pairs (N := N) (by omega) hA ha
  by_contra! h
  have hav : Avoids (A ∩ Icc 1 N) n := fun B hB =>
    ha B (mem_powerset.mpr ((mem_powerset.mp hB).trans inter_subset_left))
  have hupper := four_upper h2 h4 hl hu inter_subset_right hav hd
  obtain ⟨x, hx, hx4⟩ : ∃ x ∈ A ∩ Icc 1 N, ¬ 4 ∣ x := by
    by_contra! hdiv
    have hsub : A ∩ Icc 1 N ⊆ multiplesInInterval N 4 := by
      intro x hx
      obtain ⟨hx1, hxN⟩ := mem_Icc.mp (mem_inter.mp hx).2
      have := hdiv x hx
      exact mem_image.mpr ⟨x / 4, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    have := (card_le_card hsub).trans_eq (multiplesInInterval_card N (by decide : 0 < 4))
    omega
  obtain ⟨hxa, hxi⟩ := mem_inter.mp hx
  have hxN := (mem_Icc.mp hxi).2
  have hodd := four_odd h2 h4 hl hu ha hd' hxa hxN hx4
  let E := (Ioc N (n / 2)).filter (fun y => y ∉ A ∧ n - y ∉ A)
  let y := 4 * ((N + n / 50) / 4) + x % 4
  have hempty (z : ℕ) (hz : z = y ∨ z = y + 4 ∨ z = y + 8) : z ∈ E := by
    have hzN : N < z := by unfold y at hz; omega
    have hzh : 2 * z < n := by unfold y at hz; omega
    have hmod : z % 4 = x % 4 := by unfold y at hz; omega
    have hout (w : ℕ) (hw : N < w) : w ∉ multiplesInInterval N 4 := fun hm =>
      hw.not_ge (mem_Icc.mp (multiplesInInterval_subset N (by decide : 0 < 4) hm)).2
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨hzN, by omega⟩, ?_, ?_⟩
    · intro hzA
      exact four_pair hl ha hd' hxa hzA (by omega) hx4 (hout z hzN) (by omega) (by omega)
    · intro hzA
      apply four_pair hl ha hd' hxa hzA (by omega) hx4 (hout _ (by omega)) (by omega)
      unfold y at hz
      omega
  have hsub : {y, y + 4, y + 8} ⊆ E :=
    insert_subset (hempty _ (by simp)) (insert_subset (hempty _ (by simp))
      (singleton_subset_iff.mpr (hempty _ (by simp))))
  have hcount := card_le_card hsub
  rw [card_insert_of_notMem (by simp), card_insert_of_notMem (by simp), card_singleton] at hcount
  change A.card + E.card ≤ _ at hp
  omega

end Erdos361.Reciprocal
