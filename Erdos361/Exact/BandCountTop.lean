module

public import Erdos361.Reciprocal.Definitions
import Erdos361.Exact.Prefix
import Erdos361.Exact.RestrictedSum
import Mathlib.Tactic.Linarith

/-!
# Counting low terms using a reflected high interval

The deficit z between n and k times the endpoint raises the triangular
threshold for the low terms. Each missing high term then costs k more
units of prefix sum.
-/

@[expose] public section

namespace Erdos361.Reciprocal

private theorem band_crossing {E : Finset ℕ} {B P : ℕ} (hE : E ⊆ Finset.Icc 1 B)
    (hpos : 0 < P) (hsum : P ≤ E.card * (E.card + 1) / 2) :
    ∃ S ⊆ E, P ≤ (∑ x ∈ S, x) ∧ (∑ x ∈ S, x) < P + B := by
  have he : 0 < E.card := by
    by_contra! h
    rw [show E.card = 0 by omega] at hsum
    omega
  have hsmall : P - 1 < (E.card - 1 + 1) * (E.card - 1 + 2) / 2 := by
    rw [show E.card - 1 + 1 = E.card by omega, show E.card - 1 + 2 = E.card + 1 by omega]
    omega
  obtain ⟨S, hS, hlo, hhi⟩ := exists_prefix_sum hE hsmall (by omega)
  exact ⟨S, hS, by omega, by omega⟩

/-- With more than L + h terms, a low prefix reaches the threshold and
overshoots it by less than z + B. -/
private theorem band_prefix {E : Finset ℕ} {k h z B L : ℕ} (hk : 2 ≤ k)
    (hE : E ⊆ Finset.Icc 1 (z + B)) (he : h + L < E.card)
    (hL : z + (k - 1) * k / 2 ≤ (L + 1) * (L + 2) / 2) :
    ∃ S ⊆ E, z + k * h + k * (k + 1) / 2 ≤ k + ∑ x ∈ S, x ∧
      k + (∑ x ∈ S, x) < z + k * h + k * (k + 1) / 2 + (z + B) := by
  have hstep : k ≤ L + 2 := by
    by_contra! h
    have hmul : (L + 2) * (L + 3) ≤ (k - 1) * k := Nat.mul_le_mul (by omega) h
    have : (L + 1) * (L + 2) + 2 ≤ (k - 1) * k := by nlinarith
    omega
  have htri : k * (k + 1) = (k - 1) * k + 2 * k := by
    nlinarith only [congrArg (· * k) (show k - 1 + 1 = k by omega)]
  have hpos : k < k * (k + 1) / 2 := by
    have := Nat.mul_le_mul_left k (show 3 ≤ k + 1 by omega)
    omega
  let P := z + k * h + k * (k + 1) / 2 - k
  have hsum : P ≤ E.card * (E.card + 1) / 2 := by
    have hsq : h ≤ h * h := by
      by_cases hh : h = 0
      · simp [hh]
      · exact Nat.le_mul_of_pos_left _ (by omega)
    have hmul := Nat.mul_le_mul (show h + L + 1 ≤ E.card from he)
      (show h + L + 2 ≤ E.card + 1 by omega)
    have : (L + 1) * (L + 2) + 2 * (k * h) ≤ E.card * (E.card + 1) := by
      nlinarith only [hsq, hmul, Nat.mul_le_mul_right h hstep]
    unfold P
    omega
  obtain ⟨S, hS, hlo, hhi⟩ := band_crossing hE (by unfold P; omega) hsum
  refine ⟨S, hS, ?_, ?_⟩ <;> unfold P at * <;> omega

/-- Above the reciprocal endpoint each extra site lowers the threshold by k.
When the threshold is nonpositive the empty prefix suffices. -/
private theorem plateau_prefix {E : Finset ℕ} {k h b B : ℕ} (hk : 2 ≤ k)
    (hE : E ⊆ Finset.Icc 1 B) (he : h + (k - 2) < E.card + b) :
    ∃ S ⊆ E, k * h + k * (k + 1) / 2 ≤ k + k * b + ∑ x ∈ S, x ∧
      k + k * b + (∑ x ∈ S, x) ≤ k * h + k * (k + 1) / 2 + B + k * b := by
  let P := k * h + k * (k + 1) / 2 - (k + k * b)
  by_cases hp : P = 0
  · have := Nat.mul_le_mul_left k (show 2 ≤ k + 1 by omega)
    refine ⟨∅, Finset.empty_subset _, ?_⟩
    rw [Finset.sum_empty]
    unfold P at hp
    omega
  have hquad : 2 * k * E.card + k ≤ E.card * (E.card + 1) + k * k := by
    rcases le_or_gt k E.card with h | h
    · obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le h
      rw [ht]
      nlinarith only [Nat.zero_le t, Nat.zero_le (t * t)]
    · obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (show E.card + 1 ≤ k by omega)
      rw [ht]
      nlinarith only [Nat.zero_le t, Nat.zero_le (t * t)]
  have hsum : P ≤ E.card * (E.card + 1) / 2 := by
    have hmul : k * (h + k) ≤ k * (E.card + b + 1) := Nat.mul_le_mul_left k (by omega)
    have : 2 * (k * h) + k * (k + 1) ≤ E.card * (E.card + 1) + 2 * (k + k * b) := by
      nlinarith only [hmul, hquad]
    unfold P
    omega
  obtain ⟨S, hS, hlo, hhi⟩ := band_crossing hE (Nat.pos_of_ne_zero hp) hsum
  refine ⟨S, hS, ?_, ?_⟩ <;> unfold P at * <;> omega

/-- Reflect high terms by x ↦ N + 1 - x. A sum of k images complements
a disjoint low prefix to n whenever its sum lies in the permitted range. -/
private theorem band_reflection {A S T : Finset ℕ} {n k N v h s : ℕ}
    (hk : 2 ≤ k) (ha : Avoids A n) (hS : S ⊆ A) (hsmall : ∀ x ∈ S, x ≤ v)
    (hTA : T ⊆ A) (hT : T ⊆ Finset.Ioc v N) (hh : h = N - v - T.card)
    (hlo : k * h + k * (k + 1) / 2 ≤ s) (hhi : s ≤ N - v)
    (htarget : n + s = k * N + k + ∑ x ∈ S, x) : False := by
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
      (hsmall x hx)
  apply ha (S ∪ U) (Finset.mem_powerset.mpr (Finset.union_subset hS (hU.trans hTA)))
  rw [Finset.sum_union hd]
  rw [Nat.mul_succ] at heq
  omega

/-- Reflect high terms by x ↦ N + 1 - x. A restricted sum of the images
at k plus the prefix sum minus z completes the prefix to n. -/
theorem band_top_card_le {A E T : Finset ℕ} {n k N v B h z L : ℕ}
    (hk : 2 ≤ k) (hn : n = k * N + z) (ha : Avoids A n)
    (hEA : E ⊆ A) (hE : E ⊆ Finset.Icc 1 (z + B)) (hB : z + B ≤ v)
    (hTA : T ⊆ A) (hT : T ⊆ Finset.Ioc v N)
    (hh : h = N - v - T.card) (hroom : z + k * h + k * (k + 1) / 2 + B ≤ N - v)
    (hL : z + (k - 1) * k / 2 ≤ (L + 1) * (L + 2) / 2) :
    E.card ≤ h + L := by
  by_contra! he
  obtain ⟨S, hS, hlo, hhi⟩ := band_prefix hk hE he hL
  have htarget : k * h + k * (k + 1) / 2 ≤ k + (∑ x ∈ S, x) - z := by omega
  exact band_reflection hk ha (hS.trans hEA)
    (fun _ hx => (Finset.mem_Icc.mp (hE (hS hx))).2.trans hB) hTA hT hh htarget
    (by omega) (by omega)

/-- For an endpoint b above n / k, the gain of b sites is offset by
missing high terms and the reduction of the low allowance. -/
theorem band_plateau_top_card_le {A E T : Finset ℕ} {n k N v B h b : ℕ}
    (hk : 2 ≤ k) (hn : n + k * b = k * N) (ha : Avoids A n)
    (hEA : E ⊆ A) (hE : E ⊆ Finset.Icc 1 B) (hB : B ≤ v)
    (hTA : T ⊆ A) (hT : T ⊆ Finset.Ioc v N)
    (hh : h = N - v - T.card) (hroom : k * h + k * (k + 1) / 2 + B + k * b ≤ N - v) :
    E.card + b ≤ h + (k - 2) := by
  by_contra! he
  obtain ⟨S, hS, hlo, hhi⟩ := plateau_prefix hk hE he
  exact band_reflection hk ha (hS.trans hEA)
    (fun _ hx => (Finset.mem_Icc.mp (hE (hS hx))).2.trans hB) hTA hT hh hlo
    (hhi.trans hroom) (by omega)

end Erdos361.Reciprocal
