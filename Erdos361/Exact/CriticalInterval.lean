module

public import Erdos361.Exact.IntervalLower
import Erdos361.Exact.CriticalSeparation
import Erdos361.Exact.Prefix
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact count for the high interval at a reciprocal cutoff

When the target is k times the endpoint, the same value is attained at
both endpoints. It suffices to prove the upper bound at the inclusive
endpoint. This file treats the interval alternative in
[Davis's proof, §4](https://github.com/1337isnot1337/solved-conjectures/blob/d169ea9ce6420e28ffe3ad8ca42cd1f5d04a047f/results/erdos-361-critical/PROOF.md).
-/

@[expose] public section

namespace Erdos361.Reciprocal

/-- A middle interval with too many members represents n by k + 1 distinct terms. -/
private theorem critical_middle_card_le {A C : Finset ℕ} {n k v B : ℕ}
    (hk : 2 ≤ k) (ha : Avoids A n) (hC : C ⊆ A) (hcv : C ⊆ Finset.Icc 1 v)
    (hB : 1 ≤ B) (hv : v = n / (k + 1) + k * B)
    (hlo : ∀ x ∈ C, n / (k + 1) < x + B) :
    C.card ≤ v - intervalFloor k n := by
  by_contra! h
  have hsize := Finset.card_le_card hcv
  rw [Nat.card_Icc] at hsize
  have hkB : k ≤ k * B := by simpa using Nat.mul_le_mul_left k hB
  have hD : intervalFloor k n ≤ n / (k + 1) :=
    Nat.div_le_div_right (Nat.sub_le _ _)
  have hcard : k + 1 ≤ C.card := by omega
  have hlower : (k + 1) * (v - C.card) + (k + 1) * (k + 1 + 1) / 2 ≤ n := by
    have hd : v - C.card + 1 ≤ intervalFloor k n := by omega
    have hm := (Nat.mul_le_mul_left (k + 1) hd).trans
      (Nat.mul_div_le (n - k * (k + 1) / 2) (k + 1))
    rw [Nat.mul_succ] at hm
    have htri : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) := by ring
    omega
  have hupper (S : Finset ℕ) (hS : S ⊆ C) (hc : S.card = k + 1 - 1) :
      n ≤ v + ∑ x ∈ S, x := by
    have hsum : (∑ _x ∈ S, (n / (k + 1) + 1)) ≤ ∑ x ∈ S, (x + B) :=
      Finset.sum_le_sum (fun x hx => hlo x (hS hx))
    rw [Finset.sum_const, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
      smul_eq_mul, show S.card = k by omega] at hsum
    have hdiv : n < (k + 1) * (n / (k + 1) + 1) := Nat.lt_mul_div_succ n (Nat.succ_pos k)
    rw [Nat.add_mul, Nat.one_mul] at hdiv
    omega
  obtain ⟨S, hS, _, hsum⟩ := exists_restricted_sum hcv (by omega) hcard hlower hupper
  exact ha S (Finset.mem_powerset.mpr (hS.trans hC)) hsum

/-- Each of the h missing high terms raises the threshold for the low sum by k.
At h + k - 1 low terms the triangular lower bound already suffices. -/
private theorem critical_prefix {E : Finset ℕ} {k h B : ℕ} (hk : 2 ≤ k)
    (hE : E ⊆ Finset.Icc 1 B) (he : h + k - 1 ≤ E.card) :
    ∃ S ⊆ E, k * h + k * (k + 1) / 2 ≤ k + ∑ x ∈ S, x ∧
      k + (∑ x ∈ S, x) < k * h + k * (k + 1) / 2 + B := by
  have hpos : k < k * (k + 1) / 2 := by
    have := Nat.mul_le_mul_left k (show 3 ≤ k + 1 by omega)
    omega
  let P := k * h + k * (k + 1) / 2 - k
  have hsum : P ≤ E.card * (E.card + 1) / 2 := by
    have hsq : h ≤ h * h := by
      by_cases hh : h = 0
      · simp [hh]
      · simpa using Nat.mul_le_mul_left h (show 1 ≤ h by omega)
    have hmul := Nat.mul_le_mul (show h + k - 1 ≤ E.card from he)
      (show h + k ≤ E.card + 1 by omega)
    have htri : 2 * (k * h) + k * (k + 1) ≤ E.card * (E.card + 1) + 2 * k := by
      nlinarith only [hsq, hmul, congrArg (· * (h + k)) (show h + k - 1 + 1 = h + k by omega)]
    unfold P
    omega
  have hsmall : P - 1 < (E.card - 1 + 1) * (E.card - 1 + 2) / 2 := by
    rw [show E.card - 1 + 1 = E.card by omega, show E.card - 1 + 2 = E.card + 1 by omega]
    unfold P at *
    omega
  obtain ⟨S, hS, hlo, hhi⟩ := exists_prefix_sum hE hsmall (by omega)
  refine ⟨S, hS, ?_, ?_⟩ <;> unfold P at * <;> omega

/-- Reflect the high terms by x ↦ N + 1 - x. With too many low terms,
a prefix sum is completed to kN by the preimages of a restricted sum. -/
private theorem critical_top_card_le {A E T : Finset ℕ} {n k N v B h : ℕ}
    (hk : 2 ≤ k) (hn : n = k * N) (ha : Avoids A n)
    (hEA : E ⊆ A) (hE : E ⊆ Finset.Icc 1 B) (hB : B ≤ v)
    (hTA : T ⊆ A) (hT : T ⊆ Finset.Ioc v N)
    (hh : h = N - v - T.card) (hroom : k * h + k * (k + 1) / 2 + B ≤ N - v) :
    E.card ≤ h + k - 2 := by
  by_contra! he
  obtain ⟨S, hS, hlo, hhi⟩ := critical_prefix (h := h) hk hE (by omega)
  let f (x : ℕ) := N + 1 - x
  have hinj : (T : Set ℕ).InjOn f := by
    intro x hx y hy hxy
    have hx' := Finset.mem_Ioc.mp (hT hx)
    have hy' := Finset.mem_Ioc.mp (hT hy)
    unfold f at hxy
    omega
  have hsub : T.image f ⊆ Finset.Icc 1 (N - v) := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    have := Finset.mem_Ioc.mp (hT hy)
    unfold f
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hc := Finset.card_image_of_injOn hinj
  have hsize : k ≤ (T.image f).card := by
    have hmul : h ≤ k * h := Nat.le_mul_of_pos_left _ (by omega)
    have := Nat.mul_le_mul_left k (show 2 ≤ k + 1 by omega)
    omega
  rw [hh, ← hc] at hlo
  obtain ⟨R, hR, hcard, hsum⟩ := exists_restricted_sum hsub hk hsize hlo
    (fun _ _ _ => by omega)
  obtain ⟨U, hU, rfl⟩ := Finset.subset_image_iff.mp hR
  have hinjU : (U : Set ℕ).InjOn f := hinj.mono hU
  rw [Finset.card_image_of_injOn hinjU] at hcard
  rw [Finset.sum_image hinjU] at hsum
  have heq : (∑ x ∈ U, x) + (∑ x ∈ U, f x) = k * (N + 1) := by
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _x ∈ U, (N + 1) := Finset.sum_congr rfl fun x hx => by
        have := Finset.mem_Ioc.mp (hT (hU hx))
        unfold f
        omega
      _ = k * (N + 1) := by rw [Finset.sum_const, smul_eq_mul, hcard]
  have hd : Disjoint S U := by
    refine Finset.disjoint_left.mpr fun x hx hy => ?_
    exact (Nat.not_le_of_lt (Finset.mem_Ioc.mp (hT (hU hy))).1)
      ((Finset.mem_Icc.mp (hE (hS hx))).2.trans hB)
  apply ha (S ∪ U) (Finset.mem_powerset.mpr (Finset.union_subset (hS.trans hEA) (hU.trans hTA)))
  rw [Finset.sum_union hd]
  rw [Nat.mul_succ] at heq
  omega

/-- For the interval alternative, H counts the missing terms in (n/(k+1), N].
The room condition holds eventually for fixed k when H = o(N). -/
theorem critical_interval_upper {A : Finset ℕ} {k N n H B : ℕ}
    (hk : 2 ≤ k) (hn : n = k * N) (hA : A ⊆ Finset.Icc 1 N) (ha : Avoids A n)
    (hH : H = N - n / (k + 1) - (A ∩ Finset.Ioc (n / (k + 1)) N).card)
    (hB : B = k * (k * (H + k) + 2))
    (hroom : n / (k + 1) + (k + 1) * B + k * H + k * (k + 1) / 2 ≤ N) :
    A.card ≤ N - intervalFloor k n + k - 2 := by
  let v := n / (k + 1) + k * B
  let U := A.filter (· ≤ v)
  let T := A.filter (fun x => ¬ x ≤ v)
  let E := U.filter (· < B)
  let C := U.filter (fun x => ¬ x < B)
  have hsplit : U.card + T.card = A.card := A.card_filter_add_card_filter_not (· ≤ v)
  have hsplit' : E.card + C.card = U.card := U.card_filter_add_card_filter_not (· < B)
  have hUA : U ⊆ A := Finset.filter_subset _ _
  have hTA : T ⊆ A := Finset.filter_subset _ _
  have hEA : E ⊆ A := (Finset.filter_subset _ _).trans hUA
  have hCA : C ⊆ A := (Finset.filter_subset _ _).trans hUA
  have hE : E ⊆ Finset.Icc 1 B := fun _ hx => Finset.mem_Icc.mpr
    ⟨(Finset.mem_Icc.mp (hA (hEA hx))).1, Nat.le_of_lt (Finset.mem_filter.mp hx).2⟩
  have hC : C ⊆ Finset.Icc 1 v := fun _ hx => Finset.mem_Icc.mpr
    ⟨(Finset.mem_Icc.mp (hA (hCA hx))).1, (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2⟩
  have hT : T ⊆ Finset.Ioc v N := fun _ hx => Finset.mem_Ioc.mpr
    ⟨Nat.lt_of_not_ge (Finset.mem_filter.mp hx).2, (Finset.mem_Icc.mp (hA (hTA hx))).2⟩
  have hBpos : 1 ≤ B := by
    rw [hB]
    exact Nat.mul_pos (by omega) (by omega)
  have hBv : B ≤ v := (Nat.le_mul_of_pos_left B (show 0 < k by omega)).trans
    (Nat.le_add_left _ _)
  have hmiddle := critical_middle_card_le hk ha hCA hC hBpos rfl
    (fun _ hx => critical_no_intermediate hk hn ha (hCA hx) hH hB
      (Nat.le_of_not_gt (Finset.mem_filter.mp hx).2))
  let h := N - v - T.card
  have hle : h ≤ H := by
    unfold h
    rw [hH, ← Nat.card_Ioc (a := v) (b := N), ← Nat.card_Ioc (a := n / (k + 1)) (b := N),
      ← Finset.card_sdiff_of_subset hT,
      ← Finset.card_sdiff_of_subset Finset.inter_subset_right]
    apply Finset.card_le_card
    intro x hx
    obtain ⟨hmem, hnot⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨hl, hr⟩ := Finset.mem_Ioc.mp hmem
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, hr⟩, ?_⟩
    · unfold v at hl
      omega
    · exact fun h' => hnot (Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp h').1,
        Nat.not_le_of_gt hl⟩)
  have hsize := Finset.card_le_card hT
  rw [Nat.card_Ioc] at hsize
  rw [Nat.add_mul, Nat.one_mul] at hroom
  have hv : v + B + k * H + k * (k + 1) / 2 ≤ N := by
    unfold v
    omega
  have htop := critical_top_card_le (h := h) hk hn ha hEA hE hBv hTA hT rfl (by
    have := Nat.mul_le_mul_left k hle
    omega)
  have hD : intervalFloor k n ≤ n / (k + 1) :=
    Nat.div_le_div_right (Nat.sub_le _ _)
  unfold h v at *
  omega

/-- A single density condition on the missing terms suffices at the inclusive endpoint. -/
theorem critical_interval_upper_of_dense {A : Finset ℕ} {k N n : ℕ}
    (hk : 2 ≤ k) (hn : n = k * N) (hA : A ⊆ Finset.Icc 1 N) (ha : Avoids A n)
    (hholes : (k + 1) ^ 5 * ((Finset.Ioc (n / (k + 1)) N \ A).card + 1) ≤ N) :
    A.card ≤ N - intervalFloor k n + k - 2 := by
  let H := (Finset.Ioc (n / (k + 1)) N \ A).card
  have hH : H = N - n / (k + 1) - (A ∩ Finset.Ioc (n / (k + 1)) N).card := by
    rw [← Nat.card_Ioc (a := n / (k + 1)) (b := N),
      ← Finset.card_sdiff_of_subset Finset.inter_subset_right]
    apply congrArg Finset.card
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_inter]
    tauto
  apply critical_interval_upper hk hn hA ha hH rfl
  have hbudget : (k + 1) * ((k + 1) * (k * (k * (H + k) + 2)) + k * H + k * (k + 1)) ≤
      (k + 1) ^ 5 * (H + 1) := by
    linarith only [Nat.zero_le k, Nat.zero_le (k ^ 2), Nat.zero_le (k ^ 3), Nat.zero_le (k ^ 4),
      Nat.zero_le H, Nat.zero_le (k * H), Nat.zero_le (k ^ 2 * H), Nat.zero_le (k ^ 3 * H),
      Nat.zero_le (k ^ 4 * H), Nat.zero_le (k ^ 5 * H)]
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos k)
  have htri := Nat.mul_le_mul_left (k + 1) (Nat.div_le_self (k * (k + 1)) 2)
  linarith only [hbudget.trans hholes, Nat.mul_div_le n (k + 1), htri, hn]

end Erdos361.Reciprocal
