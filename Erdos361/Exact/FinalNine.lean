module

public import Erdos361.Exact.FinalNineShape
import Erdos361.Exact.FinalNineLeft
import Erdos361.Exact.FinalNineRank

/-!
# Local upper counts for the bands of order nine

Split each band t = ⌊n/180⌋ sites past its lower endpoint.
A set exceeding the proposed bound has enough terms in every
piece for the rank estimates. At the lower cutoff the fourth
upper piece is bounded directly by the cutoff.
-/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

private theorem final_nine_left_card {A : Finset ℕ} (u t D : ℕ) :
    (A ∩ Icc (u - D) (u + t)).card ≤ t + D + 1 := by
  have h := card_le_card (show A ∩ Icc (u - D) (u + t) ⊆ Icc (u - D) (u + t) from
    inter_subset_right)
  rw [Nat.card_Icc] at h
  omega

private theorem final_nine_right_card {A : Finset ℕ} (u v : ℕ) (hu : u ≤ v) :
    (A ∩ Ioc u v).card + u ≤ v := by
  have h := card_le_card (show A ∩ Ioc u v ⊆ Ioc u v from inter_subset_right)
  rw [Nat.card_Ioc] at h
  omega

/-- Four lower pieces and the first three upper pieces control the
count through N. The fourth upper piece ends at N. -/
theorem final_nine_upper {A : Finset ℕ} {n N D : ℕ}
    (hd : 210 ∣ n) (hA : A ⊆ Icc 1 N) (ha : Avoids A n)
    (hN : 37 * n ≤ 84 * N) (hN' : 9 * N ≤ 4 * n)
    (hD : 1200 ≤ D) (hsmall : 100000 * D ≤ n)
    (hH : 1000 * (Ioc (n / 10) (n / 9) \ A).card ≤ D) :
    A.card ≤ N - n / 3 + 3 := by
  by_contra! hsize
  let U := n / 10
  let V := n / 9
  let t := n / 180
  have hU : 10 * U = n := Nat.mul_div_cancel' ((by decide : 10 ∣ 210).trans hd)
  have hV : V = n / 9 := rfl
  have ht : t = n / 180 := rfl
  let E := A ∩ Icc 1 D
  let X := A ∩ Icc (U - D) (U + t)
  let Y := A ∩ Icc (2 * U - D) (2 * U + t)
  let Z := A ∩ Icc (3 * U - D) (3 * U + t)
  let W := A ∩ Icc (4 * U - D) (4 * U + t)
  let R := A ∩ Ioc (U + t) (V + D)
  let S := A ∩ Ioc (2 * U + t) (2 * V + D)
  let T := A ∩ Ioc (3 * U + t) (3 * V + D)
  let P := A ∩ Ioc (4 * U + t) N
  have hsub : A ⊆ E ∪ X ∪ Y ∪ Z ∪ W ∪ R ∪ S ∪ T ∪ P := by
    intro x hx
    have hx' := mem_Icc.mp (hA hx)
    have h := final_nine_local hU hV ha hD hH hx (by omega)
    simp only [E, X, Y, Z, W, R, S, T, P, mem_union, mem_inter, hx, true_and, mem_Icc, mem_Ioc]
    omega
  have hcard : A.card ≤ E.card + X.card + Y.card + Z.card + W.card +
      R.card + S.card + T.card + P.card := by
    refine (card_le_card hsub).trans ?_
    iterate 8 refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
    exact le_rfl
  have hp : P.card + (4 * U + t) ≤ N := final_nine_right_card _ _ (by omega)
  have hpieces : 2 ≤ X.card ∧ 2 ≤ Y.card ∧ 2 ≤ Z.card ∧ 2 ≤ W.card ∧
      2 ≤ R.card ∧ 2 ≤ S.card ∧ 2 ≤ T.card := by
    have he := card_le_card (show E ⊆ Icc 1 D from inter_subset_right)
    rw [Nat.card_Icc] at he
    have hx : X.card ≤ t + D + 1 := final_nine_left_card _ _ _
    have hy : Y.card ≤ t + D + 1 := final_nine_left_card _ _ _
    have hz : Z.card ≤ t + D + 1 := final_nine_left_card _ _ _
    have hw : W.card ≤ t + D + 1 := final_nine_left_card _ _ _
    have hr : R.card + (U + t) ≤ V + D := final_nine_right_card _ _ (by omega)
    have hs : S.card + (2 * U + t) ≤ 2 * V + D := final_nine_right_card _ _ (by omega)
    have ht' : T.card + (3 * U + t) ≤ 3 * V + D := final_nine_right_card _ _ (by omega)
    omega
  obtain ⟨hx, hy, hz, hw, hr, hs, ht'⟩ := hpieces
  have hl := final_nine_rank_left hU ht ha (by omega) hsmall
    Subset.rfl Subset.rfl Subset.rfl Subset.rfl hx hy hz hw
  have hu := final_nine_rank_right hd hU hV ht ha (by omega) hsmall
    Subset.rfl Subset.rfl Subset.rfl Subset.rfl hr hs ht'
  unfold E X Y Z W R S T at hcard
  omega

/-- At the reflected cutoff the upper ranks save two of the three
terms allowed by the lower ranks. -/
theorem final_nine_high_upper {A : Finset ℕ} {n M D : ℕ}
    (hd : 210 ∣ n) (hA : A ⊆ Icc 1 M) (ha : Avoids A n)
    (hM : 84 * M ≤ 47 * n) (hD : 1200 ≤ D) (hsmall : 100000 * D ≤ n)
    (hH : 1000 * (Ioc (n / 10) (n / 9) \ A).card ≤ D) :
    A.card ≤ n / 6 + 1 := by
  by_contra! hsize
  let U := n / 10
  let V := n / 9
  let t := n / 180
  have hU : 10 * U = n := Nat.mul_div_cancel' ((by decide : 10 ∣ 210).trans hd)
  have hV : V = n / 9 := rfl
  have ht : t = n / 180 := rfl
  let E := A ∩ Icc 1 D
  let X := A ∩ Icc (U - D) (U + t)
  let Y := A ∩ Icc (2 * U - D) (2 * U + t)
  let Z := A ∩ Icc (3 * U - D) (3 * U + t)
  let W := A ∩ Icc (4 * U - D) (4 * U + t)
  let Q := A ∩ Icc (5 * U - D) (5 * U + t)
  let R := A ∩ Ioc (U + t) (V + D)
  let S := A ∩ Ioc (2 * U + t) (2 * V + D)
  let T := A ∩ Ioc (3 * U + t) (3 * V + D)
  let P := A ∩ Ioc (4 * U + t) (4 * V + D)
  let F := A ∩ Ioc (5 * U + t) (5 * V + D)
  have hsub : A ⊆ E ∪ X ∪ Y ∪ Z ∪ W ∪ Q ∪ R ∪ S ∪ T ∪ P ∪ F := by
    intro x hx
    have hx' := mem_Icc.mp (hA hx)
    have h := final_nine_local hU hV ha hD hH hx (by omega)
    simp only [E, X, Y, Z, W, Q, R, S, T, P, F, mem_union, mem_inter, hx, true_and,
      mem_Icc, mem_Ioc]
    omega
  have hcard : A.card ≤ E.card + X.card + Y.card + Z.card + W.card + Q.card +
      R.card + S.card + T.card + P.card + F.card := by
    refine (card_le_card hsub).trans ?_
    iterate 10 refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
    exact le_rfl
  have hpieces : 2 ≤ X.card ∧ 2 ≤ Y.card ∧ 2 ≤ Z.card ∧ 2 ≤ W.card ∧ 2 ≤ Q.card ∧
      2 ≤ R.card ∧ 2 ≤ S.card ∧ 2 ≤ T.card ∧ 2 ≤ P.card ∧ 2 ≤ F.card := by
    have he := card_le_card (show E ⊆ Icc 1 D from inter_subset_right)
    rw [Nat.card_Icc] at he
    have hx : X.card ≤ t + D + 1 := final_nine_left_card _ _ _
    have hy : Y.card ≤ t + D + 1 := final_nine_left_card _ _ _
    have hz : Z.card ≤ t + D + 1 := final_nine_left_card _ _ _
    have hw : W.card ≤ t + D + 1 := final_nine_left_card _ _ _
    have hq : Q.card ≤ t + D + 1 := final_nine_left_card _ _ _
    have hr : R.card + (U + t) ≤ V + D := final_nine_right_card _ _ (by omega)
    have hs : S.card + (2 * U + t) ≤ 2 * V + D := final_nine_right_card _ _ (by omega)
    have ht' : T.card + (3 * U + t) ≤ 3 * V + D := final_nine_right_card _ _ (by omega)
    have hp : P.card + (4 * U + t) ≤ 4 * V + D := final_nine_right_card _ _ (by omega)
    have hf : F.card + (5 * U + t) ≤ 5 * V + D := final_nine_right_card _ _ (by omega)
    omega
  obtain ⟨hx, hy, hz, hw, hq, hr, hs, ht', hp, hf⟩ := hpieces
  have hl := final_nine_rank_left_high hU ht ha (by omega) hsmall
    Subset.rfl Subset.rfl Subset.rfl Subset.rfl Subset.rfl hx hy hz hw hq
  have hu := final_nine_rank_right_high hd hU hV ht ha (by omega) hsmall
    Subset.rfl Subset.rfl Subset.rfl Subset.rfl Subset.rfl Subset.rfl hr hs ht' hp hf
  unfold E X Y Z W Q R S T P F at hcard
  omega

end Erdos361.Reciprocal
