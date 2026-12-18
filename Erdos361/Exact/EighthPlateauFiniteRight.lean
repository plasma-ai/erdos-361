module

public import Erdos361.Exact.TenSplit
import all Erdos361.Exact.FifthsBandRank
import Erdos361.Exact.TenRank

/-! # Upper ranks of the three order-eight bands -/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

/-- The partitions 1223 and 1133 of eight charge the same low terms.
If the midpoint is also forbidden, the partitions 13 and 22 of four
save one more site. -/
theorem eighth_plateau_right {A E X Y Z : Finset ℕ} {n D : ℕ}
    (hd : 420 ∣ n) (hn : 10 ^ 10 ≤ n) (hD : D = n / 100000) (ha : Avoids A n)
    (he : E ⊆ A ∩ Icc 1 D)
    (hx : X ⊆ A ∩ Ioc (n / 9 + n / 144) (n / 8 + D))
    (hy : Y ⊆ A ∩ Ioc (2 * n / 9 + n / 144) (2 * n / 8 + D))
    (hz : Z ⊆ A ∩ Ioc (3 * n / 9 + n / 144) (3 * n / 8 + D))
    (hsx : 2 ≤ X.card) (hsy : 2 ≤ Y.card) (hsz : 2 ≤ Z.card) :
    let K := E.card + X.card + Y.card + Z.card + (n / 9 + n / 144) +
      (2 * n / 9 + n / 144) + (3 * n / 9 + n / 144)
    K ≤ 3 * n / 4 ∧ (Avoids A (n / 2) → K < 3 * n / 4) := by
  obtain ⟨S, hs, hl, hu⟩ := ten_prefix (he.trans inter_subset_right)
  let p := ∑ x ∈ S, x
  change 2 * E.card ≤ p + 1 at hl
  change p ≤ 3 * D at hu
  have hX := hx.trans inter_subset_right
  have hY := hy.trans inter_subset_right
  have hZ := hz.trans inter_subset_right
  have hno {m : ℕ} (hm : Avoids A m) (P : Finset ℕ) (hp : P ⊆ X)
      (Q : Finset ℕ) (hq : Q ⊆ Y) (R : Finset ℕ) (hr : R ⊆ Z)
      (heq : p + (∑ x ∈ P, x) + (∑ y ∈ Q, y) + (∑ z ∈ R, z) = m) : False := by
    have hsmall (e : ℕ) (h : e ∈ S) := (mem_Icc.mp (mem_inter.mp (he (hs h))).2).2
    have h₁ (x : ℕ) (h : x ∈ P) := mem_Ioc.mp (hX (hp h))
    have h₂ (y : ℕ) (h : y ∈ Q) := mem_Ioc.mp (hY (hq h))
    have h₃ (z : ℕ) (h : z ∈ R) := mem_Ioc.mp (hZ (hr h))
    exact ten_no_sum hm ((hs.trans he).trans inter_subset_left)
      ((hp.trans hx).trans inter_subset_left) ((hq.trans hy).trans inter_subset_left)
      ((hr.trans hz).trans inter_subset_left)
      (fun e m x l => by have := hsmall e m; have := h₁ x l; omega)
      (fun e m y l => by have := hsmall e m; have := h₂ y l; omega)
      (fun e m z l => by have := hsmall e m; have := h₃ z l; omega)
      (fun x m y l => by have := h₁ x m; have := h₂ y l; omega)
      (fun x m z l => by have := h₁ x m; have := h₃ z l; omega)
      (fun y m z l => by have := h₂ y m; have := h₃ z l; omega) heq
  let x := n / 9 + n / 144 + X.card
  let y := 2 * n / 9 + n / 144 + Y.card
  let z := 3 * n / 9 + n / 144 + Z.card
  have h₁ : x + 2 * y + z + p ≤ n := by
    by_contra! h
    unfold x y z at h
    obtain ⟨P, hp, Q, hq, R, hr, _, _, _, heq⟩ :=
      ten_rank_high (i := 1) (j := 2) (k := 1) (s := n - p) hX hY hZ
        (by decide) (by decide) (by omega) hsy (by omega) (by omega) (by omega)
    exact hno ha P hp Q hq R hr (by omega)
  have h₂ : 2 * x + 2 * z + p ≤ n + 1 := by
    by_contra! h
    unfold x z at h
    obtain ⟨P, hp, R, hr, Q, hq, _, _, _, heq⟩ :=
      ten_rank_high (i := 2) (j := 2) (k := 0) (s := n - p) hX hZ hY
        (by decide) (by decide) hsx hsz (by omega) (by omega) (by omega)
    exact hno ha P hp Q hq R hr (by omega)
  dsimp only
  constructor
  · unfold x y z at *
    omega
  intro hmid
  have h₃ : x + z + p < n / 2 := by
    by_contra! h
    unfold x z at h
    obtain ⟨P, hp, R, hr, Q, hq, _, _, _, heq⟩ :=
      ten_rank_high (i := 1) (j := 1) (k := 0) (s := n / 2 - p) hX hZ hY
        (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega)
    exact hno hmid P hp Q hq R hr (by omega)
  have h₄ : 2 * y + p ≤ n / 2 := by
    by_contra! h
    unfold y at h
    obtain ⟨Q, hq, heq⟩ := fifths_band_pair (s := n / 2 - p) hY hsy (by omega) (by omega)
    exact hno hmid ∅ (empty_subset _) Q hq ∅ (empty_subset _) (by rw [sum_empty]; omega)
  unfold x y z at *
  omega

end Erdos361.Reciprocal
