module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The two square paths for the doubled-prefix bound -/

@[expose] public section

open scoped Pointwise

namespace Erdos361.Row0

/-- The diagonal and boundary path inequalities combine to give the square path bound. -/
theorem square_path_width {q : ℕ} {m w D : ℝ} (hq : 0 < q)
    (hdiag : 4 * m - w ≤ D) (hboundary : 2 * m + (q - 1) * w ≤ D) :
    (4 - 2 / (q : ℝ)) * m ≤ D := by
  have hq₁ : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hq₀ : (0 : ℝ) < q := by linarith
  apply (mul_le_mul_iff_left₀ hq₀).mp
  have h := mul_le_mul_of_nonneg_left hdiag (sub_nonneg.mpr hq₁)
  have hm : (4 - 2 / (q : ℝ)) * m * q = (4 * q - 2) * m := by
    field_simp
  rw [hm]
  nlinarith

/-- A rectangle of pair-sums with distinct output heights contributes all of its pair sums
to the double of the ambient prefix. -/
private theorem path_sum_card_le {q : ℕ} {B : Finset ℕ} {H : Fin q → ℚ}
    {F : Fin q → Finset ℕ} (hB : ∀ i, F i ⊆ B) (hne : ∀ i, (F i).Nonempty)
    (hsep : ∀ i j k l, ((F i + F j) ∩ (F k + F l)).Nonempty → H i + H j = H k + H l)
    {ι : Type} [Fintype ι] {P : ι → Fin q × Fin q}
    (hinj : Function.Injective (fun t => H (P t).1 + H (P t).2)) :
    (∑ t, ((F (P t).1).card + (F (P t).2).card)) ≤ (B + B).card + Fintype.card ι := by
  classical
  let V (t : ι) := F (P t).1 + F (P t).2
  have hd : ((Finset.univ : Finset ι) : Set ι).PairwiseDisjoint V := by
    intro i _ j _ hij
    change Disjoint (V i) (V j)
    rw [Finset.disjoint_left]
    intro x hxi hxj
    exact hij (hinj (hsep _ _ _ _ ⟨x, Finset.mem_inter.mpr ⟨hxi, hxj⟩⟩))
  have hs : Finset.univ.biUnion V ⊆ B + B := by
    intro x hx
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp hi
    exact Finset.mem_add.mpr ⟨u, hB _ hu, v, hB _ hv, rfl⟩
  have hc := Finset.card_le_card hs
  rw [Finset.card_biUnion hd] at hc
  have hpair (t : ι) : (F (P t).1).card + (F (P t).2).card ≤ (V t).card + 1 := by
    have h := cauchy_davenport_add_of_linearOrder_isCancelAdd (hne (P t).1) (hne (P t).2)
    change _ ≤ (F (P t).1 + F (P t).2).card + 1
    omega
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset ι)) fun i _ => hpair i
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at h
  rw [Finset.sum_add_distrib]
  omega

/-- The diagonal staircase and the boundary path give the finite doubled-size bound for
positive fibers of strictly increasing heights whose pair-sum relations are preserved. -/
theorem square_path_card {q : ℕ} {B : Finset ℕ} {H : Fin (q + 1) → ℚ}
    {F : Fin (q + 1) → Finset ℕ} (hH : StrictMono H) (hB : ∀ i, F i ⊆ B)
    (hne : ∀ i, (F i).Nonempty)
    (hsep : ∀ i j k l, ((F i + F j) ∩ (F k + F l)).Nonempty → H i + H j = H k + H l) :
    (4 * q + 2) * (∑ i, (F i).card) ≤ (q + 1) * ((B + B).card + (2 * q + 1)) := by
  let P : Fin (q + 1) ⊕ Fin q → Fin (q + 1) × Fin (q + 1) :=
    Sum.elim (fun i => (i, i)) (fun j => (j.castSucc, j.succ))
  let Q : Fin (q + 1) ⊕ Fin q → Fin (q + 1) × Fin (q + 1) :=
    Sum.elim (fun i => (0, i)) (fun j => (j.succ, Fin.last q))
  have hPcross (i : Fin (q + 1)) (j : Fin q) :
      H i + H i ≠ H j.castSucc + H j.succ := by
    have hlt : j.castSucc < j.succ := by
      change j.val < j.val + 1
      omega
    rcases le_or_gt i j.castSucc with hle | hgt
    · exact ne_of_lt (add_lt_add_of_le_of_lt (hH.monotone hle) (hH (hle.trans_lt hlt)))
    · have hle : j.succ ≤ i := by
        change j.val + 1 ≤ i.val
        change j.val < i.val at hgt
        omega
      exact ne_of_gt (add_lt_add_of_lt_of_le (hH hgt) (hH.monotone hle))
  have hPinj : Function.Injective (fun t => H (P t).1 + H (P t).2) := by
    intro x y h
    cases x with
    | inl i =>
      cases y with
      | inl j =>
        change H i + H i = H j + H j at h
        exact congrArg Sum.inl (hH.injective (by linarith))
      | inr j => exact (hPcross i j h).elim
    | inr i =>
      cases y with
      | inl j => exact (hPcross j i h.symm).elim
      | inr j =>
        have hmono : StrictMono (fun t : Fin q => H t.castSucc + H t.succ) :=
          fun _ _ hlt => add_lt_add (hH (Fin.castSucc_lt_castSucc_iff.mpr hlt))
            (hH (Fin.succ_lt_succ_iff.mpr hlt))
        exact congrArg Sum.inr (hmono.injective h)
  have hQcross (i : Fin (q + 1)) (j : Fin q) : H 0 + H i ≠ H j.succ + H (Fin.last q) :=
    ne_of_lt (add_lt_add_of_lt_of_le (hH (Fin.succ_pos j)) (hH.monotone (Fin.le_last i)))
  have hQinj : Function.Injective (fun t => H (Q t).1 + H (Q t).2) := by
    intro x y h
    cases x with
    | inl i =>
      cases y with
      | inl j =>
        change H 0 + H i = H 0 + H j at h
        exact congrArg Sum.inl (hH.injective (add_left_cancel h))
      | inr j => exact (hQcross i j h).elim
    | inr i =>
      cases y with
      | inl j => exact (hQcross j i h.symm).elim
      | inr j =>
        change H i.succ + H (Fin.last q) = H j.succ + H (Fin.last q) at h
        exact congrArg Sum.inr (Fin.succ_inj.mp (hH.injective (add_right_cancel h)))
  have hP := path_sum_card_le hB hne hsep hPinj
  have hQ := path_sum_card_le hB hne hsep hQinj
  let m := ∑ i, (F i).card
  have hsucc : (∑ i : Fin q, (F i.succ).card) + (F 0).card = m := by
    show _ = ∑ i, (F i).card
    rw [Fin.sum_univ_succ, Nat.add_comm]
  have hcast : (∑ i : Fin q, (F i.castSucc).card) + (F (Fin.last q)).card = m := by
    show _ = ∑ i, (F i).card
    rw [Fin.sum_univ_castSucc]
  have hdiag : 4 * m ≤ (B + B).card + (2 * q + 1) + ((F 0).card + (F (Fin.last q)).card) := by
    rw [Fintype.sum_sum_type, Finset.sum_add_distrib, Finset.sum_add_distrib, Fintype.card_sum,
      Fintype.card_fin, Fintype.card_fin] at hP
    change m + m + ((∑ i : Fin q, (F i.castSucc).card) + ∑ i : Fin q, (F i.succ).card) ≤ _ at hP
    omega
  have hboundary :
      2 * m + q * ((F 0).card + (F (Fin.last q)).card) ≤ (B + B).card + (2 * q + 1) := by
    rw [Fintype.sum_sum_type, Finset.sum_add_distrib, Finset.sum_add_distrib, Fintype.card_sum,
      Fintype.card_fin, Fintype.card_fin] at hQ
    change ((∑ _ : Fin (q + 1), (F 0).card) + m) +
      ((∑ i : Fin q, (F i.succ).card) + ∑ _ : Fin q, (F (Fin.last q)).card) ≤ _ at hQ
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hQ
    rw [Nat.add_mul, Nat.one_mul] at hQ
    rw [Nat.mul_add]
    omega
  change (4 * q + 2) * m ≤ _
  have hweighted := Nat.mul_le_mul_left q hdiag
  rw [Nat.mul_add] at hweighted
  rw [Nat.add_mul q 1, Nat.one_mul]
  nlinarith

end Erdos361.Row0
