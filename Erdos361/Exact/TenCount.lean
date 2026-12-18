module

public import Erdos361.Exact.TenSplit
import Erdos361.Exact.TenRank

/-!
# The two corrections for the three-band maximum

Three partitions of 11 account for the remainder at the lower
endpoints. Two partitions of 10 bound the upper pieces, including
all low terms, by their combined width plus one.
-/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

theorem ten_left {A X Y Z : Finset ℕ} {U V t r D : ℕ}
    (hn : 10 * V = 11 * U + r) (hrem : r ≤ 10) (hw : U + t = V)
    (ha : Avoids A (10 * V)) (hD : 1200 ≤ D) (ht : 100 * D ≤ t)
    (hx : X ⊆ A ∩ Icc (U - D) (U + t / 2))
    (hy : Y ⊆ A ∩ Icc (2 * U - D) (2 * U + t / 2))
    (hz : Z ⊆ A ∩ Icc (3 * U - D) (3 * U + t / 2))
    (hsx : 6 ≤ X.card) (hsy : 6 ≤ Y.card) (hsz : 6 ≤ Z.card) :
    11 * (X.card + Y.card + Z.card) + 6 * r ≤ 33 * (t / 2) + 45 := by
  have hX := hx.trans inter_subset_right
  have hY := hy.trans inter_subset_right
  have hZ := hz.trans inter_subset_right
  have hno (P : Finset ℕ) (hp : P ⊆ X) (Q : Finset ℕ) (hq : Q ⊆ Y)
      (R : Finset ℕ) (hr : R ⊆ Z) :
      (∑ x ∈ P, x) + (∑ y ∈ Q, y) + (∑ z ∈ R, z) ≠ 10 * V := by
    have h := ten_no_sum ha (empty_subset _)
      ((hp.trans hx).trans inter_subset_left) ((hq.trans hy).trans inter_subset_left)
      ((hr.trans hz).trans inter_subset_left) (by simp) (by simp) (by simp)
      (by
        intro x h₁ y h₂
        have := mem_Icc.mp (hX (hp h₁))
        have := mem_Icc.mp (hY (hq h₂))
        omega)
      (by
        intro x h₁ z h₂
        have := mem_Icc.mp (hX (hp h₁))
        have := mem_Icc.mp (hZ (hr h₂))
        omega)
      (by
        intro y h₁ z h₂
        have := mem_Icc.mp (hY (hq h₁))
        have := mem_Icc.mp (hZ (hr h₂))
        omega)
    simpa only [sum_empty, zero_add] using h
  have cx := card_le_card hX
  have cy := card_le_card hY
  have cz := card_le_card hZ
  rw [Nat.card_Icc] at cx cy cz
  have h₁ : X.card + 2 * Y.card + 2 * Z.card + r ≤ 5 * (t / 2) + 6 := by
    by_contra! h
    obtain ⟨P, hp, Q, hq, R, hr, _, _, _, he⟩ :=
      ten_rank (i := 1) (j := 2) (k := 2) (s := 10 * V) hX hY hZ
        (by omega) (by omega) (by omega) (by decide) (by decide)
        (by omega) (by omega) (by omega) (by omega) (by omega)
    exact hno P hp Q hq R hr he
  have h₂ : 3 * X.card + Y.card + 2 * Z.card + r ≤ 6 * (t / 2) + 9 := by
    by_contra! h
    obtain ⟨P, hp, Q, hq, R, hr, _, _, _, he⟩ :=
      ten_rank (i := 3) (j := 1) (k := 2) (s := 10 * V) hX hY hZ
        (by omega) (by omega) (by omega) (by decide) (by decide)
        (by omega) (by omega) (by omega) (by omega) (by omega)
    exact hno P hp Q hq R hr he
  have h₃ : 2 * X.card + 3 * Y.card + Z.card + r ≤ 6 * (t / 2) + 9 := by
    by_contra! h
    obtain ⟨P, hp, Q, hq, R, hr, _, _, _, he⟩ :=
      ten_rank (i := 2) (j := 3) (k := 1) (s := 10 * V) hX hY hZ
        (by omega) (by omega) (by omega) (by decide) (by decide)
        (by omega) (by omega) (by omega) (by omega) (by omega)
    exact hno P hp Q hq R hr he
  omega

theorem ten_right {A E X Y Z : Finset ℕ} {U V t r D : ℕ}
    (hn : 10 * V = 11 * U + r) (hrem : r ≤ 10) (hw : U + t = V)
    (ha : Avoids A (10 * V)) (hD : 1200 ≤ D) (ht : 100 * D ≤ t)
    (he : E ⊆ A ∩ Icc 1 D)
    (hx : X ⊆ A ∩ Ioc (U + t / 2) (V + D))
    (hy : Y ⊆ A ∩ Ioc (2 * U + t / 2) (2 * V + D))
    (hz : Z ⊆ A ∩ Ioc (3 * U + t / 2) (3 * V))
    (hsx : 6 ≤ X.card) (hsy : 6 ≤ Y.card) (hsz : 6 ≤ Z.card) :
    E.card + X.card + Y.card + Z.card + 3 * (t / 2) ≤ 6 * t + 1 := by
  obtain ⟨S, hs, hl, hu⟩ := ten_prefix (he.trans inter_subset_right)
  let p := ∑ x ∈ S, x
  change 2 * E.card ≤ p + 1 at hl
  change p ≤ 3 * D at hu
  have hX := hx.trans inter_subset_right
  have hY := hy.trans inter_subset_right
  have hZ := hz.trans inter_subset_right
  have hno (P : Finset ℕ) (hp : P ⊆ X) (Q : Finset ℕ) (hq : Q ⊆ Y)
      (R : Finset ℕ) (hr : R ⊆ Z)
      (heq : (∑ x ∈ P, x) + (∑ y ∈ Q, y) + (∑ z ∈ R, z) = 10 * V - p) : False := by
    have hsmall (e : ℕ) (h : e ∈ S) := (mem_Icc.mp (mem_inter.mp (he (hs h))).2).2
    have h₁ (x : ℕ) (h : x ∈ P) := mem_Ioc.mp (hX (hp h))
    have h₂ (y : ℕ) (h : y ∈ Q) := mem_Ioc.mp (hY (hq h))
    have h₃ (z : ℕ) (h : z ∈ R) := mem_Ioc.mp (hZ (hr h))
    apply ten_no_sum ha ((hs.trans he).trans inter_subset_left)
      ((hp.trans hx).trans inter_subset_left) ((hq.trans hy).trans inter_subset_left)
      ((hr.trans hz).trans inter_subset_left)
      (fun e m x l => by have := hsmall e m; have := h₁ x l; omega)
      (fun e m y l => by have := hsmall e m; have := h₂ y l; omega)
      (fun e m z l => by have := hsmall e m; have := h₃ z l; omega)
      (fun x m y l => by have := h₁ x m; have := h₂ y l; omega)
      (fun x m z l => by have := h₁ x m; have := h₃ z l; omega)
      (fun y m z l => by have := h₂ y m; have := h₃ z l; omega)
    rw [add_assoc, add_assoc, ← add_assoc _ _ (∑ z ∈ R, z), heq]
    omega
  have h₁ : X.card + 3 * Y.card + Z.card + p + 5 * (t / 2) ≤ 10 * t + 2 := by
    by_contra! h
    obtain ⟨P, hp, Q, hq, R, hr, _, _, _, heq⟩ :=
      ten_rank_high (i := 1) (j := 3) (k := 1) (s := 10 * V - p) hX hY hZ
        (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega)
    exact hno P hp Q hq R hr heq
  have h₂ : 2 * X.card + Y.card + 2 * Z.card + p + 5 * (t / 2) ≤ 10 * t + 1 := by
    by_contra! h
    obtain ⟨P, hp, Q, hq, R, hr, _, _, _, heq⟩ :=
      ten_rank_high (i := 2) (j := 1) (k := 2) (s := 10 * V - p) hX hY hZ
        (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega)
    exact hno P hp Q hq R hr heq
  omega

end Erdos361.Reciprocal
