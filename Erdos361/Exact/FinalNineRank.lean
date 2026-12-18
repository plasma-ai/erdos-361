module

public import Erdos361.Exact.TenSplit
import Erdos361.Exact.TenRank

/-!
# Upper ranks for the bands of order nine

Each partition of nine uses the same subset of low terms. The two
partitions for the lower cutoff use three bands. At the reflected
cutoff the five partitions give every label total multiplicity three.
-/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

/-- After reserving the low terms, the upper ranks of three separated
pieces must fall short of the remaining target. -/
private theorem final_nine_rank {A S X Y Z : Finset ℕ} {a b c U V W D i j k n p : ℕ}
    (ha : Avoids A n) (hs : S ⊆ A ∩ Icc 1 D) (hp : p = ∑ x ∈ S, x) (hn : p ≤ n)
    (hx : X ⊆ A ∩ Ioc a U) (hy : Y ⊆ A ∩ Ioc b V) (hz : Z ⊆ A ∩ Ioc c W)
    (hda : D ≤ a) (hab : U ≤ b) (hbc : V ≤ c) (hi : 0 < i) (hj : 0 < j)
    (hiX : i ≤ X.card) (hjY : j ≤ Y.card) (hkZ : k ≤ Z.card)
    (hl : i * U + j * V + k * W < n - p + min (U - a) (V - b)) :
    i * (a + X.card) + j * (b + Y.card) + k * (c + Z.card) + p <
      n + i * (i - 1) / 2 + j * (j - 1) / 2 + k * (k - 1) / 2 := by
  by_contra! h
  have hX := hx.trans inter_subset_right
  have hY := hy.trans inter_subset_right
  have hZ := hz.trans inter_subset_right
  obtain ⟨P, hp', Q, hq, R, hr, _, _, _, heq⟩ :=
    ten_rank_high (s := n - p) hX hY hZ hi hj hiX hjY hkZ hl (by omega)
  have hsmall (s : ℕ) (h : s ∈ S) := (mem_Icc.mp (mem_inter.mp (hs h)).2).2
  have h₁ (x : ℕ) (h : x ∈ P) := mem_Ioc.mp (hX (hp' h))
  have h₂ (y : ℕ) (h : y ∈ Q) := mem_Ioc.mp (hY (hq h))
  have h₃ (z : ℕ) (h : z ∈ R) := mem_Ioc.mp (hZ (hr h))
  have cx := card_le_card hX
  have cy := card_le_card hY
  rw [Nat.card_Ioc] at cx cy
  apply ten_no_sum ha (hs.trans inter_subset_left) ((hp'.trans hx).trans inter_subset_left)
    ((hq.trans hy).trans inter_subset_left) ((hr.trans hz).trans inter_subset_left)
    (fun s m x l => by have := hsmall s m; have := h₁ x l; omega)
    (fun s m y l => by have := hsmall s m; have := h₂ y l; omega)
    (fun s m z l => by have := hsmall s m; have := h₃ z l; omega)
    (fun x m y l => by have := h₁ x m; have := h₂ y l; omega)
    (fun x m z l => by have := h₁ x m; have := h₃ z l; omega)
    (fun y m z l => by have := h₂ y m; have := h₃ z l; omega)
  omega

/-- The partitions 11223 and 1233 use each of the first three labels
three times in total. -/
theorem final_nine_rank_right {A E X Y Z : Finset ℕ} {n U V t D : ℕ}
    (hd : 210 ∣ n) (hU : 10 * U = n) (hV : V = n / 9) (ht : t = n / 180)
    (ha : Avoids A n) (hD : 1 ≤ D) (hsmall : 100000 * D ≤ n)
    (he : E ⊆ A ∩ Icc 1 D)
    (hx : X ⊆ A ∩ Ioc (U + t) (V + D))
    (hy : Y ⊆ A ∩ Ioc (2 * U + t) (2 * V + D))
    (hz : Z ⊆ A ∩ Ioc (3 * U + t) (3 * V + D))
    (hsx : 2 ≤ X.card) (hsy : 2 ≤ Y.card) (hsz : 2 ≤ Z.card) :
    E.card + X.card + Y.card + Z.card + 6 * U + 3 * t ≤ 2 * n / 3 := by
  obtain ⟨S, hs, hl, hu⟩ := ten_prefix (he.trans inter_subset_right)
  let p := ∑ x ∈ S, x
  change 2 * E.card ≤ p + 1 at hl
  change p ≤ 3 * D at hu
  have hs := hs.trans he
  have hn : p ≤ n := by omega
  have h₁ := final_nine_rank (i := 2) (j := 2) (k := 1) ha hs rfl hn hx hy hz
    (by omega) (by omega) (by omega) (by decide) (by decide) hsx hsy (by omega) (by omega)
  have h₂ := final_nine_rank (i := 1) (j := 1) (k := 2) ha hs rfl hn hx hy hz
    (by omega) (by omega) (by omega) (by decide) (by decide)
    (by omega) (by omega) hsz (by omega)
  omega

/-- The partitions 45, 234, 135 twice and 1224 give the upper endpoint
bound for the five bands at the reflected cutoff. -/
theorem final_nine_rank_right_high {A E X Y Z W Q : Finset ℕ} {n U V t D : ℕ}
    (hd : 210 ∣ n) (hU : 10 * U = n) (hV : V = n / 9) (ht : t = n / 180)
    (ha : Avoids A n) (hD : 1 ≤ D) (hsmall : 100000 * D ≤ n)
    (he : E ⊆ A ∩ Icc 1 D)
    (hx : X ⊆ A ∩ Ioc (U + t) (V + D))
    (hy : Y ⊆ A ∩ Ioc (2 * U + t) (2 * V + D))
    (hz : Z ⊆ A ∩ Ioc (3 * U + t) (3 * V + D))
    (hw : W ⊆ A ∩ Ioc (4 * U + t) (4 * V + D))
    (hq : Q ⊆ A ∩ Ioc (5 * U + t) (5 * V + D))
    (hsx : 2 ≤ X.card) (hsy : 2 ≤ Y.card) (hsz : 2 ≤ Z.card)
    (hsw : 2 ≤ W.card) (hsq : 2 ≤ Q.card) :
    E.card + X.card + Y.card + Z.card + W.card + Q.card + 5 * t + 2 ≤ n / 6 := by
  obtain ⟨S, hs, hl, hu⟩ := ten_prefix (he.trans inter_subset_right)
  let p := ∑ x ∈ S, x
  change 2 * E.card ≤ p + 1 at hl
  change p ≤ 3 * D at hu
  have hs := hs.trans he
  have hn : p ≤ n := by omega
  have hempty : (∅ : Finset ℕ) ⊆ A ∩ Ioc n n := empty_subset _
  have h₁ := final_nine_rank (i := 1) (j := 1) (k := 0) ha hs rfl hn hw hq hempty
    (by omega) (by omega) (by omega) (by decide) (by decide)
    (by omega) (by omega) (by decide) (by omega)
  have h₂ := final_nine_rank (i := 1) (j := 1) (k := 1) ha hs rfl hn hy hz hw
    (by omega) (by omega) (by omega) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by omega)
  have h₃ := final_nine_rank (i := 1) (j := 1) (k := 1) ha hs rfl hn hx hz hq
    (by omega) (by omega) (by omega) (by decide) (by decide)
    (by omega) (by omega) (by omega) (by omega)
  have h₄ := final_nine_rank (i := 1) (j := 2) (k := 1) ha hs rfl hn hx hy hw
    (by omega) (by omega) (by omega) (by decide) (by decide)
    (by omega) hsy (by omega) (by omega)
  omega

end Erdos361.Reciprocal
