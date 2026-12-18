module

public import Erdos361.Exact.TenSplit
import Erdos361.Exact.TenRank
import Mathlib.Data.Finset.Max

/-!
# A four-band rank bound at seven tenths

Take the least member of the first band. The three-band rank
bound applies to the remaining sum on the other three labels.
-/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

/-- Four separated pieces reaching the rank threshold would supply
one term of each piece with sum equal to the target. -/
theorem ten_round_high_left_rank {A E X Y Z : Finset ℕ} {e a b c T U V W n : ℕ}
    (ha : Avoids A n) (he : E ⊆ A ∩ Icc e T)
    (hx : X ⊆ A ∩ Icc a U) (hy : Y ⊆ A ∩ Icc b V) (hz : Z ⊆ A ∩ Icc c W)
    (hea : T < a) (hab : U < b) (hbc : V < c)
    (hsE : 1 ≤ E.card) (hsX : 1 ≤ X.card) (hsY : 1 ≤ Y.card) (hsZ : 1 ≤ Z.card)
    (hu : n ≤ e + a + b + c + min (U - a) (V - b)) :
    n + E.card + X.card + Y.card + Z.card < T + U + V + W + 4 := by
  by_contra! h
  let m := E.min' (card_pos.mp hsE)
  have hm : m ∈ E := min'_mem _ _
  have hme := mem_Icc.mp (mem_inter.mp (he hm)).2
  have hsub : E ⊆ Icc m T := fun x h => mem_Icc.mpr
    ⟨min'_le _ _ h, (mem_Icc.mp (mem_inter.mp (he h)).2).2⟩
  have hX := hx.trans inter_subset_right
  have hY := hy.trans inter_subset_right
  have hZ := hz.trans inter_subset_right
  have cE := card_le_card hsub
  have cX := card_le_card hX
  have cY := card_le_card hY
  have cZ := card_le_card hZ
  rw [Nat.card_Icc] at cE cX cY cZ
  have hs : U - X.card + 1 + (V - Y.card + 1) + (W - Z.card + 1) + m ≤ n := by omega
  obtain ⟨P, hp, Q, hq, R, hr, _, _, _, heq⟩ :=
    ten_rank (i := 1) (j := 1) (k := 1) (s := n - m) hX hY hZ
      (by omega) (by omega) (by omega) (by decide) (by decide)
      hsX hsY hsZ (by omega) (by omega)
  have h₁ (x : ℕ) (h : x ∈ P) := mem_Icc.mp (hX (hp h))
  have h₂ (y : ℕ) (h : y ∈ Q) := mem_Icc.mp (hY (hq h))
  have h₃ (z : ℕ) (h : z ∈ R) := mem_Icc.mp (hZ (hr h))
  apply ten_no_sum ha (singleton_subset_iff.mpr (mem_inter.mp (he hm)).1)
    ((hp.trans hx).trans inter_subset_left) ((hq.trans hy).trans inter_subset_left)
    ((hr.trans hz).trans inter_subset_left)
    (fun _ h x l => by have := mem_singleton.mp h; have := h₁ x l; omega)
    (fun _ h y l => by have := mem_singleton.mp h; have := h₂ y l; omega)
    (fun _ h z l => by have := mem_singleton.mp h; have := h₃ z l; omega)
    (fun x m y l => by have := h₁ x m; have := h₂ y l; omega)
    (fun x m z l => by have := h₁ x m; have := h₃ z l; omega)
    (fun y m z l => by have := h₂ y m; have := h₃ z l; omega)
  rw [sum_singleton]
  omega

end Erdos361.Reciprocal
