module

public import Erdos361.Exact.FifthsBridgeRank
import Erdos361.Exact.FinalBandShape
import Erdos361.Exact.OuterPairs

/-! # Three bands with a moving right endpoint below three sevenths -/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

set_option maxHeartbeats 800000 in
private theorem fifths_bridge_count {A : Finset ℕ} {n U V t D N : ℕ}
    (hd : 420 ∣ n) (hU : U = n / 8) (hV : 7 * V = n) (hw : U + t = V)
    (ha : Avoids A n) (hD : 1 ≤ D) (ht : 100 * D ≤ t)
    (hA : A ⊆ Icc 1 N) (hl : 3 * V + 8 * D ≤ N + t / 2) (hu : N ≤ 3 * V)
    (hlocal : ∀ x ∈ A, x ∈ Icc 1 D ∨ x ∈ Icc (U - D) (V + D) ∨
      x ∈ Icc (2 * U - D) (2 * V + D) ∨ x ∈ Icc (3 * U - D) (3 * V + D)) :
    A.card + 3 * V ≤ 3 * n / 28 + 4 + N ∧
      ((N < 3 * V → Avoids A (N + 1)) →
        A.card + 3 * V ≤ 3 * n / 28 + 3 + N ∧
          (Avoids A (n / 2) → A.card + 3 * V ≤ 3 * n / 28 + 2 + N)) := by
  by_cases hsize : A.card + 3 * V ≤ 3 * n / 28 + 2 + N
  · exact ⟨by omega, fun _ => ⟨by omega, fun _ => hsize⟩⟩
  let E := A ∩ Icc 1 D
  let X := A ∩ Icc (U - D) (U + t / 2)
  let Y := A ∩ Icc (2 * U - D) (2 * U + t / 2)
  let Z := A ∩ Icc (3 * U - D) (3 * U + t / 2)
  let R := A ∩ Ioc (U + t / 2) (V + D)
  let S := A ∩ Ioc (2 * U + t / 2) (2 * V + D)
  let T := A ∩ Ioc (3 * U + t / 2) (3 * V + D)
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
  have hT : T ⊆ Ioc (3 * U + t / 2) N := by
    intro x hx
    exact mem_Ioc.mpr ⟨(mem_Ioc.mp (mem_inter.mp hx).2).1, (mem_Icc.mp (hA (mem_inter.mp hx).1)).2⟩
  have hcut := card_le_card hT
  rw [Nat.card_Ioc] at hcut
  have hpieces : 2 ≤ X.card ∧ 2 ≤ Y.card ∧ 2 ≤ Z.card ∧
      3 ≤ R.card ∧ 3 ≤ S.card ∧ 2 ≤ T.card := by
    have he := card_le_card (show E ⊆ Icc 1 D from inter_subset_right)
    have hx := card_le_card (show X ⊆ Icc (U - D) (U + t / 2) from inter_subset_right)
    have hy := card_le_card (show Y ⊆ Icc (2 * U - D) (2 * U + t / 2) from inter_subset_right)
    have hz := card_le_card (show Z ⊆ Icc (3 * U - D) (3 * U + t / 2) from inter_subset_right)
    have hr := card_le_card (show R ⊆ Ioc (U + t / 2) (V + D) from inter_subset_right)
    have hs := card_le_card (show S ⊆ Ioc (2 * U + t / 2) (2 * V + D) from inter_subset_right)
    have ht' := card_le_card (show T ⊆ Ioc (3 * U + t / 2) (3 * V + D) from inter_subset_right)
    simp only [Nat.card_Icc, Nat.card_Ioc] at he hx hy hz hr hs ht'
    rw [show U + t / 2 + 1 - (U - D) = t / 2 + D + 1 by omega] at hx
    rw [show 2 * U + t / 2 + 1 - (2 * U - D) = t / 2 + D + 1 by omega] at hy
    rw [show 3 * U + t / 2 + 1 - (3 * U - D) = t / 2 + D + 1 by omega] at hz
    rw [show V + D - (U + t / 2) = t + D - t / 2 by omega] at hr
    rw [show 2 * V + D - (2 * U + t / 2) = 2 * t + D - t / 2 by omega] at hs
    rw [show 3 * V + D - (3 * U + t / 2) = 3 * t + D - t / 2 by omega] at ht'
    omega
  obtain ⟨hx, hy, hz, hr, hs, ht'⟩ := hpieces
  obtain ⟨hl, hh⟩ := final_band_rank_left (X := X) (Y := Y) (Z := Z) hd hU hV hw ha hD ht
    Subset.rfl Subset.rfl Subset.rfl hx hy hz
  obtain ⟨h₁, h₂⟩ := fifths_bridge_rank (E := E) (X := R) (Y := S) hU hV hw ha hD ht
    Subset.rfl Subset.rfl Subset.rfl hr hs
  refine ⟨by omega, fun hnext => ?_⟩
  rcases hu.eq_or_lt with h | h
  · have := final_band_rank_right (E := E) (X := R) (Y := S) (Z := T) hU hV hw ha hD ht
      Subset.rfl Subset.rfl Subset.rfl Subset.rfl (by omega) (by omega) ht'
    exact ⟨by omega, fun hmid => by have := hh hmid; omega⟩
  have := h₂ (N + 1) (by omega) h (hnext h)
  exact ⟨by omega, fun hmid => by have := hh hmid; omega⟩

theorem fifths_bridge_seven_low {n N : ℕ} {A : Finset ℕ}
    (hd : 420 ∣ n) (hn : 10 ^ 20 ≤ n) (hl : 21 * n ≤ 50 * N) (hu : N < 3 * n / 7)
    (hA : A ⊆ Icc 1 N) (ha : Avoids A n)
    (hh : 10 ^ 20 * (Ioc (n / 8) (n / 7) \ A).card ≤ n) :
    A.card ≤ N - 9 * n / 28 + 4 := by
  have hlocal := final_band_local (D := n / 100000) hd hA (by omega) ha (by omega) (by omega)
  have h := (fifths_bridge_count (U := n / 8) (V := n / 7) (t := n / 7 - n / 8)
    hd rfl (by omega) (by omega) ha (by omega) (by omega) hA (by omega) (by omega) hlocal).1
  omega

/-- Stop at the complement of the largest selected term. The prefix then
avoids the next sum unless all three bands fit. -/
theorem fifths_bridge_seven_high {n N : ℕ} {A : Finset ℕ}
    (hd : 420 ∣ n) (hn : 10 ^ 20 ≤ n) (hl : 21 * n ≤ 50 * N) (hu : N < 3 * n / 7)
    (hA : A ⊆ Icc 1 (n - N - 1)) (ha : Avoids A n)
    (hh : 10 ^ 20 * (Ioc (n / 8) (n / 7) \ (A ∩ Icc 1 N)).card ≤ n) :
    A.card ≤ 5 * n / 28 + 2 := by
  rcases A.eq_empty_or_nonempty with h | h
  · simp [h]
  let x := A.max' h
  have hx : x ∈ A := A.max'_mem _
  have hx' := mem_Icc.mp (hA hx)
  let M := min (3 * (n / 7)) (n - x - 1)
  have hM : N ≤ M ∧ M ≤ 3 * (n / 7) := by unfold M; omega
  have hsub : A ⊆ Icc 1 (n - M - 1) := by
    intro y hy
    have : y ≤ x := le_max' A y hy
    refine mem_Icc.mpr ⟨(mem_Icc.mp (hA hy)).1, ?_⟩
    unfold M
    omega
  have hp := outer_pairs (by omega : 2 * M + 1 ≤ n) hsub ha
  have hc : Avoids (A ∩ Icc 1 M) n := fun B hB =>
    ha B (mem_powerset.mpr ((mem_powerset.mp hB).trans inter_subset_left))
  have hholes : 10 ^ 20 * (Ioc (n / 8) (n / 7) \ (A ∩ Icc 1 M)).card ≤ n := by
    have hpre : A ∩ Icc 1 N ⊆ A ∩ Icc 1 M :=
      subset_inter inter_subset_left (inter_subset_right.trans (Icc_subset_Icc le_rfl hM.1))
    exact (Nat.mul_le_mul_left _ (card_le_card (sdiff_subset_sdiff Subset.rfl hpre))).trans hh
  have hlocal := final_band_local (D := n / 100000) hd inter_subset_right
    (by omega) hc (by omega) (by omega)
  have hend := (fifths_bridge_count (U := n / 8) (V := n / 7) (t := n / 7 - n / 8)
    hd rfl (by omega) (by omega) hc (by omega) (by omega) inter_subset_right
    (by omega) hM.2 hlocal).2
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
  have hnext (hlt : M < 3 * (n / 7)) : Avoids (A ∩ Icc 1 M) (M + 1) := by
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
