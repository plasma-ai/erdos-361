module

public import Erdos361.Exact.TenRoundHighLeftRank
import Erdos361.Exact.TenHighLeftRank

/-!
# Lower endpoints of the bands of order nine

The partition 1234 of ten bounds the four lower pieces.
At the reflected cutoff add 145 and 235 to charge every
lower piece twice.
-/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

/-- The four lower pieces together gain at most three terms. -/
theorem final_nine_rank_left {A X Y Z W : Finset ℕ} {n U t D : ℕ}
    (hU : 10 * U = n) (ht : t = n / 180) (ha : Avoids A n)
    (hD : 1 ≤ D) (hsmall : 100000 * D ≤ n)
    (hx : X ⊆ A ∩ Icc (U - D) (U + t))
    (hy : Y ⊆ A ∩ Icc (2 * U - D) (2 * U + t))
    (hz : Z ⊆ A ∩ Icc (3 * U - D) (3 * U + t))
    (hw : W ⊆ A ∩ Icc (4 * U - D) (4 * U + t))
    (hsx : 2 ≤ X.card) (hsy : 2 ≤ Y.card) (hsz : 2 ≤ Z.card) (hsw : 2 ≤ W.card) :
    X.card + Y.card + Z.card + W.card ≤ 4 * t + 3 := by
  have := ten_round_high_left_rank ha hx hy hz hw (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  omega

/-- The fifth lower piece leaves the same total gain. -/
theorem final_nine_rank_left_high {A X Y Z W Q : Finset ℕ} {n U t D : ℕ}
    (hU : 10 * U = n) (ht : t = n / 180) (ha : Avoids A n)
    (hD : 1 ≤ D) (hsmall : 100000 * D ≤ n)
    (hx : X ⊆ A ∩ Icc (U - D) (U + t))
    (hy : Y ⊆ A ∩ Icc (2 * U - D) (2 * U + t))
    (hz : Z ⊆ A ∩ Icc (3 * U - D) (3 * U + t))
    (hw : W ⊆ A ∩ Icc (4 * U - D) (4 * U + t))
    (hq : Q ⊆ A ∩ Icc (5 * U - D) (5 * U + t))
    (hsx : 2 ≤ X.card) (hsy : 2 ≤ Y.card) (hsz : 2 ≤ Z.card)
    (hsw : 2 ≤ W.card) (hsq : 2 ≤ Q.card) :
    X.card + Y.card + Z.card + W.card + Q.card ≤ 5 * t + 3 := by
  have cx := card_le_card (hx.trans inter_subset_right)
  have cy := card_le_card (hy.trans inter_subset_right)
  have cz := card_le_card (hz.trans inter_subset_right)
  have cw := card_le_card (hw.trans inter_subset_right)
  have cq := card_le_card (hq.trans inter_subset_right)
  rw [Nat.card_Icc] at cx cy cz cw cq
  have h₁ := final_nine_rank_left hU ht ha hD hsmall hx hy hz hw hsx hsy hsz hsw
  have h₂ := ten_high_left_rank (i := 1) (j := 1) (k := 1) ha hx hw hq
    (by omega) (by omega) (by omega) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by omega)
  have h₃ := ten_high_left_rank (i := 1) (j := 1) (k := 1) ha hy hz hq
    (by omega) (by omega) (by omega) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by omega)
  omega

end Erdos361.Reciprocal
