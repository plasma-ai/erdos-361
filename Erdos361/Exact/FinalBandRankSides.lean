module

public import Erdos361.Exact.TenSplit
import Erdos361.Exact.TenHighLeftRank
import Erdos361.Exact.TenRank

/-!
# The two sides of the three bands above three sevenths

Write n = 7V, U = n / 8 and t = V - U. Split each band t / 2
sites past its lower endpoint. If the midpoint is selected, its
complement gives the stronger pair constraints on the lower sides.
-/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

/-- The partitions 1133 and 1223 give the lower endpoint bound.
When the prefix also avoids n / 2 use the partitions 13 and 22. -/
theorem final_band_rank_left {A X Y Z : Finset ℕ} {n U V t D : ℕ}
    (hd : 420 ∣ n) (hU : U = n / 8) (hV : 7 * V = n) (hw : U + t = V)
    (ha : Avoids A n) (hD : 1 ≤ D) (ht : 100 * D ≤ t)
    (hx : X ⊆ A ∩ Icc (U - D) (U + t / 2))
    (hy : Y ⊆ A ∩ Icc (2 * U - D) (2 * U + t / 2))
    (hz : Z ⊆ A ∩ Icc (3 * U - D) (3 * U + t / 2))
    (hsx : 2 ≤ X.card) (hsy : 2 ≤ Y.card) (hsz : 2 ≤ Z.card) :
    X.card + Y.card + Z.card + 6 * t ≤ 3 * n / 28 + 3 + 3 * (t / 2) ∧
      (Avoids A (n / 2) →
        X.card + Y.card + Z.card + 6 * t ≤ 3 * n / 28 + 2 + 3 * (t / 2)) := by
  have cx := card_le_card (hx.trans inter_subset_right)
  have cy := card_le_card (hy.trans inter_subset_right)
  have cz := card_le_card (hz.trans inter_subset_right)
  rw [Nat.card_Icc] at cx cy cz
  constructor
  · have hempty : (∅ : Finset ℕ) ⊆ A ∩ Icc (4 * U) (4 * U) := empty_subset _
    have h₁ := ten_high_left_rank (i := 2) (j := 2) (k := 0) ha hx hz hempty
      (by omega) (by omega) (by omega) (by decide) (by decide) hsx hsz (by decide) (by omega)
    have h₂ := ten_high_left_rank (i := 1) (j := 2) (k := 1) ha hx hy hz
      (by omega) (by omega) (by omega) (by decide) (by decide)
      (by omega) hsy (by omega) (by omega)
    omega
  · intro hh
    have h₁ : n / 2 + X.card + Z.card < U + t / 2 + (3 * U + t / 2) + 2 := by
      by_contra! h
      obtain ⟨S, hS, _, he⟩ := ten_high_left_pair (s := n / 2) hx hz
        (by omega) (by omega) le_rfl (by omega) (by omega) h (by omega)
      exact hh S (mem_powerset.mpr hS) he
    have h₂ : n / 2 + 2 * Y.card < 2 * (2 * U + t / 2) + 3 := by
      by_contra! h
      obtain ⟨S, hS, _, he⟩ := ten_high_left_double (s := n / 2) hy
        (by omega) le_rfl hsy h (by omega)
      exact hh S (mem_powerset.mpr hS) he
    omega

/-- The partitions 1123, 133 and 223 of seven include the same
subset of low terms. Their weights 3, 1 and 2 give each label
total multiplicity seven. -/
theorem final_band_rank_right {A E X Y Z : Finset ℕ} {n U V t D : ℕ}
    (hU : U = n / 8) (hV : 7 * V = n) (hw : U + t = V)
    (ha : Avoids A n) (hD : 1 ≤ D) (ht : 100 * D ≤ t)
    (he : E ⊆ A ∩ Icc 1 D)
    (hx : X ⊆ A ∩ Ioc (U + t / 2) (V + D))
    (hy : Y ⊆ A ∩ Ioc (2 * U + t / 2) (2 * V + D))
    (hz : Z ⊆ A ∩ Ioc (3 * U + t / 2) (3 * V + D))
    (hsx : 2 ≤ X.card) (hsy : 2 ≤ Y.card) (hsz : 2 ≤ Z.card) :
    E.card + X.card + Y.card + Z.card + 3 * (t / 2) ≤ 6 * t := by
  obtain ⟨S, hs, hl, hu⟩ := ten_prefix (he.trans inter_subset_right)
  let p := ∑ x ∈ S, x
  change 2 * E.card ≤ p + 1 at hl
  change p ≤ 3 * D at hu
  have hX := hx.trans inter_subset_right
  have hY := hy.trans inter_subset_right
  have hZ := hz.trans inter_subset_right
  have hno (P : Finset ℕ) (hp : P ⊆ X) (Q : Finset ℕ) (hq : Q ⊆ Y)
      (R : Finset ℕ) (hr : R ⊆ Z)
      (heq : (∑ x ∈ P, x) + (∑ y ∈ Q, y) + (∑ z ∈ R, z) = n - p) : False := by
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
  have h₁ : 2 * X.card + Y.card + Z.card + p + 4 * (t / 2) ≤ 7 * t := by
    by_contra! h
    obtain ⟨P, hp, Q, hq, R, hr, _, _, _, heq⟩ :=
      ten_rank_high (i := 2) (j := 1) (k := 1) (s := n - p) hX hY hZ
        (by decide) (by decide) hsx (by omega) (by omega) (by omega) (by omega)
    exact hno P hp Q hq R hr heq
  have h₂ : X.card + 2 * Z.card + p + 3 * (t / 2) ≤ 7 * t := by
    by_contra! h
    obtain ⟨P, hp, R, hr, Q, hq, _, _, _, heq⟩ :=
      ten_rank_high (i := 1) (j := 2) (k := 0) (s := n - p) hX hZ hY
        (by decide) (by decide) (by omega) hsz (by omega) (by omega) (by omega)
    exact hno P hp Q hq R hr (by omega)
  have h₃ : 2 * Y.card + Z.card + p + 3 * (t / 2) ≤ 7 * t := by
    by_contra! h
    obtain ⟨Q, hq, R, hr, P, hp, _, _, _, heq⟩ :=
      ten_rank_high (i := 2) (j := 1) (k := 0) (s := n - p) hY hZ hX
        (by decide) (by decide) hsy (by omega) (by omega) (by omega) (by omega)
    exact hno P hp Q hq R hr (by omega)
  omega

end Erdos361.Reciprocal
