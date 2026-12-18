module

public import Erdos361.Exact.FifthsBandRank
import Erdos361.Exact.FifthsShape
import Erdos361.Exact.OuterPairs
import Mathlib.Data.Finset.Max

/-!
# The two-band upper bounds around two and three fifths

Count the four sides of the two bands and the small terms.
For the reflected cutoff, adjust the prefix using the largest
selected term. Its complement is forbidden.
-/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

/-- Count the two bands, including the loss for a truncated second
band and the stronger loss if the next site is forbidden. -/
private theorem fifths_band_count {A : Finset ℕ} {n N U V t D : ℕ}
    (hU : 6 * U = n) (hV : 5 * V = n) (hw : U + t = V)
    (hN : 2 * V ≤ N + D) (hA : A ⊆ Icc 1 N)
    (ha : Avoids A n) (hD : 1 ≤ D) (ht : 100 * D ≤ t)
    (hlocal : ∀ x ∈ A, x ∈ Icc 1 D ∨ x ∈ Icc (U - D) (V + D) ∨
      x ∈ Icc (2 * U - D) (2 * V + D)) :
    A.card ≤ n / 10 + 2 ∧ (N + 3 ≤ 2 * V → A.card ≤ n / 10 + 1) ∧
      A.card + 2 * V ≤ n / 10 + 5 + N ∧ ((N < 2 * V → Avoids A (N + 1)) →
        A.card + max N (2 * V) ≤ n / 10 + 2 + N ∧
        (Avoids A (n / 2) → A.card + max N (2 * V) ≤ n / 10 + 1 + N)) := by
  by_cases hsize : A.card + D ≤ n / 10
  · exact ⟨by omega, fun _ => by omega, by omega, fun _ => ⟨by omega, fun _ => by omega⟩⟩
  let E := A ∩ Icc 1 D
  let X := A ∩ Icc (U - D) (U + t / 2)
  let Y := A ∩ Icc (2 * U - D) (2 * U + t / 2)
  let R := A ∩ Ioc (U + t / 2) (V + D)
  let S := A ∩ Ioc (2 * U + t / 2) (2 * V + D)
  have hsub : A ⊆ E ∪ X ∪ Y ∪ R ∪ S := by
    intro x hx
    have h := hlocal x hx
    simp only [mem_Icc] at h
    simp only [E, X, Y, R, S, mem_union, mem_inter, hx, true_and, mem_Icc, mem_Ioc]
    omega
  have hcard : A.card ≤ E.card + X.card + Y.card + R.card + S.card := by
    refine (card_le_card hsub).trans ?_
    iterate 4 refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
    exact le_rfl
  have hpieces : 2 ≤ X.card ∧ 2 ≤ Y.card ∧ 5 ≤ R.card ∧ 2 ≤ S.card := by
    have he := card_le_card (show E ⊆ Icc 1 D from inter_subset_right)
    have hx := card_le_card (show X ⊆ Icc (U - D) (U + t / 2) from inter_subset_right)
    have hy := card_le_card (show Y ⊆ Icc (2 * U - D) (2 * U + t / 2) from inter_subset_right)
    have hr := card_le_card (show R ⊆ Ioc (U + t / 2) (V + D) from inter_subset_right)
    have hs := card_le_card (show S ⊆ Ioc (2 * U + t / 2) (2 * V + D) from inter_subset_right)
    simp only [Nat.card_Icc, Nat.card_Ioc] at he hx hy hr hs
    omega
  obtain ⟨hx, hy, hr, hs⟩ := hpieces
  obtain ⟨hl, hh⟩ := fifths_band_left (X := X) (Y := Y) hU hV hw ha hD ht
    Subset.rfl Subset.rfl hx hy
  obtain ⟨hu, hb, h3, he⟩ := fifths_band_right (E := E) (X := R) (Y := S) hU hV hw ha hD ht
    Subset.rfl Subset.rfl Subset.rfl hr hs
  have hS : S ⊆ Ioc (2 * U + t / 2) N := by
    intro x hx
    exact mem_Ioc.mpr ⟨(mem_Ioc.mp (mem_inter.mp hx).2).1, (mem_Icc.mp (hA (mem_inter.mp hx).1)).2⟩
  have := card_le_card hS
  rw [Nat.card_Ioc] at this
  refine ⟨by omega, ?_, by omega, ?_⟩
  · intro h
    have := h3 (by omega)
    omega
  · intro h
    have htop : E.card + R.card + S.card + 2 * (t / 2) + max N (2 * V) ≤ 3 * t + N := by
      by_cases hlt : N < 2 * V
      · have := he (N + 1) (by omega) (by omega) (h hlt)
        omega
      · omega
    exact ⟨by omega, fun hm => by have := hh hm; omega⟩

/-- At least three missing sites at the upper end cost one term.
After the fourth, each additional missing site costs another term. -/
theorem fifths_band_window_low {n N : ℕ} {A : Finset ℕ}
    (hd : 30 ∣ n) (hn : 10 ^ 20 ≤ n) (hl : 2 * n / 5 ≤ N + n / 100000)
    (hu : N + n / 100000 ≤ n / 2) (hA : A ⊆ Icc 1 N) (ha : Avoids A n)
    (hh : 10 ^ 20 * (Ioc (n / 6) (n / 5) \ A).card ≤ n) :
    A.card ≤ n / 10 + 2 ∧ (N + 3 ≤ 2 * n / 5 → A.card ≤ n / 10 + 1) ∧
      A.card + 2 * n / 5 ≤ n / 10 + 5 + N := by
  have hlocal := fifths_band_local (D := n / 100000) hd hA (by omega) ha (by omega) (by omega)
  obtain ⟨h₁, h₂, h₃, _⟩ := fifths_band_count (U := n / 6) (V := n / 5) (t := n / 5 - n / 6)
    (by omega) (by omega) (by omega) (by omega) hA ha (by omega) (by omega) hlocal
  rw [show 2 * n / 5 = 2 * (n / 5) by omega]
  exact ⟨h₁, h₂, h₃⟩

/-- Extend the strict prefix as far as two fifths, stopping before
the complement of the largest term. Choosing that term forbids the
next site and pays for every outer pair gained by stopping early. -/
theorem fifths_band_window_high {n N : ℕ} {A : Finset ℕ}
    (hd : 30 ∣ n) (hn : 10 ^ 20 ≤ n) (hl : 2 * n / 5 ≤ N + n / 100000)
    (hu : N + n / 100000 ≤ n / 2) (hA : A ⊆ Icc 1 (n - N - 1)) (ha : Avoids A n)
    (hh : 10 ^ 20 * (Ioc (n / 6) (n / 5) \ (A ∩ Icc 1 N)).card ≤ n) :
    A.card ≤ n / 2 - max N (2 * n / 5) + n / 10 + 1 := by
  rcases A.eq_empty_or_nonempty with h | h
  · simp [h]
  let x := A.max' h
  have hx : x ∈ A := A.max'_mem _
  have hx' := mem_Icc.mp (hA hx)
  let M := min (max N (2 * n / 5)) (n - x - 1)
  have hM : N ≤ M ∧ max M (2 * (n / 5)) = max N (2 * n / 5) := by unfold M; omega
  have hsub : A ⊆ Icc 1 (n - M - 1) := by
    intro y hy
    have : y ≤ x := le_max' A y hy
    refine mem_Icc.mpr ⟨(mem_Icc.mp (hA hy)).1, ?_⟩
    unfold M
    omega
  have hp := outer_pairs (by omega : 2 * M + 1 ≤ n) hsub ha
  have hc : Avoids (A ∩ Icc 1 M) n := fun B hB =>
    ha B (mem_powerset.mpr ((mem_powerset.mp hB).trans inter_subset_left))
  have hholes : 10 ^ 20 * (Ioc (n / 6) (n / 5) \ (A ∩ Icc 1 M)).card ≤ n := by
    have hpre : A ∩ Icc 1 N ⊆ A ∩ Icc 1 M :=
      subset_inter inter_subset_left (inter_subset_right.trans (Icc_subset_Icc le_rfl hM.1))
    exact (Nat.mul_le_mul_left _ (card_le_card (sdiff_subset_sdiff Subset.rfl hpre))).trans hh
  have hlocal := fifths_band_local (D := n / 100000) hd inter_subset_right
    (by omega) hc (by omega) (by omega)
  obtain ⟨_, _, _, hend⟩ := fifths_band_count (U := n / 6) (V := n / 5) (t := n / 5 - n / 6)
    (by omega) (by omega) (by omega) (by omega) inter_subset_right hc (by omega) (by omega) hlocal
  have avoid (y : ℕ) (hy : y ∈ A) (hyl : M < y) : Avoids (A ∩ Icc 1 M) (n - y) := by
    intro B hB hs
    have hb := mem_powerset.mp hB
    have hnot : y ∉ B := by
      intro h
      have := mem_Icc.mp (mem_inter.mp (hb h)).2
      omega
    have := mem_Icc.mp (hA hy)
    apply ha (insert y B) (mem_powerset.mpr (insert_subset hy (hb.trans inter_subset_left)))
    rw [sum_insert hnot, hs]
    omega
  have hnext (hlt : M < 2 * (n / 5)) : Avoids (A ∩ Icc 1 M) (M + 1) := by
    have he : M + 1 = n - x := by unfold M at *; omega
    rw [he]
    exact avoid x hx (by omega)
  obtain ⟨hbase, hhalf⟩ := hend hnext
  by_cases hmid : n / 2 ∈ A
  · have havoid := avoid _ hmid (by omega)
    rw [show n - n / 2 = n / 2 by omega] at havoid
    have := hhalf havoid
    omega
  · have hmiss : n / 2 ∈ (Ioc M (n / 2)).filter (fun y => y ∉ A ∧ n - y ∉ A) := by
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, le_rfl⟩, hmid, by
        rwa [show n - n / 2 = n / 2 by omega]⟩
    have := card_pos.mpr ⟨_, hmiss⟩
    omega

end Erdos361.Reciprocal
