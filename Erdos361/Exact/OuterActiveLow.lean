module

public import Erdos361.Exact.OuterActiveRoom
import Erdos361.Exact.BandCountMiddle
import all Erdos361.Exact.BandCountTop
import Mathlib.Tactic.Linarith

/-!
# The lower cutoff of an active outer interval

A low prefix can overshoot the triangular threshold by more than the
width of the upper interval. In that case its complement lies in the
interior of the range of sums of k high terms.
-/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

/-- Above the triangular allowance, each extra low term costs at least
one missing site above v. -/
private theorem outer_active_prefix {k n N v H h z B L : ℕ} {A E : Finset ℕ}
    (hk : 2 ≤ k) (hz : n = k * N + z) (ha : Avoids A n)
    (hEA : E ⊆ A) (hE : E ⊆ Icc 1 (z + B)) (hv : z + B ≤ v)
    (hh : h = N - v - (A ∩ Ioc v N).card) (hle : h ≤ H)
    (hwide : v + k * (k * (H + k)) + k ≤ N)
    (htop : 2 * z + k * H + (k - 1) * k / 2 + B + k * (v + H + k) ≤ n)
    (hL : z + (k - 1) * k / 2 ≤ (L + 1) * (L + 2) / 2) :
    E.card ≤ h + L := by
  by_contra! he
  obtain ⟨S, hS, hlo, hhi⟩ := band_prefix hk hE he hL
  have hsmall (x : ℕ) (hx : x ∈ S) : x ≤ v :=
    (mem_Icc.mp (hE (hS hx))).2.trans hv
  by_cases hwidth : k + (∑ x ∈ S, x) - z ≤ N - v
  · exact band_reflection hk ha (hS.trans hEA) hsmall
      inter_subset_left inter_subset_right hh (by omega) hwidth (by omega)
  have htri : k * (k + 1) = (k - 1) * k + 2 * k := by
    nlinarith only [congrArg (· * k) (show k - 1 + 1 = k by omega)]
  have hsum : (∑ x ∈ S, x) + k * (v + h + k) ≤ n := by
    have := Nat.mul_le_mul_left k hle
    have := Nat.mul_le_mul_left k (show v + h + k ≤ v + H + k by omega)
    omega
  have hupper : n - (∑ x ∈ S, x) + k * (k * (h + k)) ≤ k * N := by
    have := Nat.mul_le_mul_left k (Nat.mul_le_mul_left k (Nat.add_le_add_right hle k))
    omega
  obtain ⟨D, hD, _, htarget⟩ := exists_dense_interval_sum hk hh (by omega) hupper
  have hdis : Disjoint S D := disjoint_left.mpr fun x hx hy =>
    (mem_Ioc.mp (mem_inter.mp (hD hy)).2).1.not_ge (hsmall x hx)
  apply ha (S ∪ D) (mem_powerset.mpr (union_subset (hS.trans hEA) (hD.trans inter_subset_left)))
  rw [sum_union hdis, htarget]
  omega

/-- For a set with few holes above u, the upper interval and the
triangular correction give an upper bound on the entire count. -/
theorem outer_active_left {k n N u L : ℕ} {A : Finset ℕ}
    (hk : 6 ≤ k) (hn : n = (k + 1) * u) (hkN : k * N ≤ n)
    (hA : A ⊆ Icc 1 N) (ha : Avoids A n)
    (hroom : OuterActiveRoom k n N u L (Ioc u N \ A).card) :
    A.card ≤ N - u + (k + 1) / 2 + L := by
  let H := (Ioc u N \ A).card
  let B := outerActiveB k H
  let z := n - k * N
  let v := u + k * B
  let U := A \ Ioc v N
  let E := U ∩ Icc 1 (z + B)
  let C := U \ Icc 1 (z + B)
  let h := (Ioc v N \ A).card
  have hsplit : U.card + (A ∩ Ioc v N).card = A.card := card_sdiff_add_card_inter _ _
  have hsplit' : C.card + E.card = U.card := card_sdiff_add_card_inter _ _
  have hUA : U ⊆ A := sdiff_subset
  have hEA : E ⊆ A := inter_subset_left.trans hUA
  have hCA : C ⊆ A := sdiff_subset.trans hUA
  have hC (x : ℕ) (hx : x ∈ C) : x ∈ Icc 1 v ∧ z + B ≤ x := by
    have hxN := mem_Icc.mp (hA (hCA hx))
    obtain ⟨hxU, hxE⟩ := mem_sdiff.mp hx
    have hxT := (mem_sdiff.mp hxU).2
    rw [mem_Icc] at hxE
    rw [mem_Ioc] at hxT
    rw [mem_Icc]
    omega
  have hH : H = N - u - (A ∩ Ioc u N).card := by
    have hcount := card_sdiff_add_card_inter (Ioc u N) A
    rw [Nat.card_Ioc, inter_comm] at hcount
    unfold H
    omega
  have hk' : 2 ≤ k := by omega
  have hz : n = k * N + z := (Nat.add_sub_of_le hkN).symm
  have hmiddle := band_middle_card_le hk' hn hz.le ha hCA
    (fun {x} hx => (hC x hx).1) hH (B := B) rfl rfl (fun x hx => (hC x hx).2)
  have hcount : h + (A ∩ Ioc v N).card = N - v := by
    rw [← Nat.card_Ioc, inter_comm]
    exact card_sdiff_add_card_inter _ _
  have hle : h ≤ H := card_le_card (sdiff_subset_sdiff
    (Ioc_subset_Ioc (Nat.le_add_right u (k * B)) le_rfl) (Subset.refl A))
  have hwide : v + 4 * B + L + k ≤ N := hroom.hwide
  have hgap : N + 2 * z + 4 * B ≤ 2 * u := hroom.hgap
  have hB : k * (k * (H + k)) ≤ B := Nat.mul_le_mul_left k (Nat.le_add_right _ _)
  have huv : u ≤ v := Nat.le_add_right _ _
  have htop : 2 * z + k * H + (k - 1) * k / 2 + B + k * (v + H + k) ≤ n := by
    rw [Nat.mul_comm (k - 1) k]
    exact hroom.htop
  have hlow := outer_active_prefix hk' hz ha hEA (B := B) inter_subset_right
    (v := v) (h := h) (by omega) (by omega) hle (by omega) htop hroom.hL
  omega

end Erdos361.Reciprocal
