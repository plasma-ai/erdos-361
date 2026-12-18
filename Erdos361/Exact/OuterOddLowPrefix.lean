module

public import Erdos361.Exact.HalfExact
import all Erdos361.Exact.FourthLocalOddPrefix
import all Erdos361.Exact.Prefix
import Mathlib.Tactic.Linarith

/-! # A short sum of even terms at the outer odd join -/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

/-- The triangular correction leaves enough even terms to cross the
deficit of the odd summands, with overshoot at most the largest term. -/
theorem outer_odd_low_prefix {E : Finset ℕ} {k D H : ℕ} (hk : 6 ≤ k)
    (hD : 1000 * (k + 2) * ((k + 2) * (H + k + 2)) ≤ D)
    (hE : E ⊆ Icc 1 (2 * D + D / 10)) (he : ∀ x ∈ E, x % 2 = 0)
    (hc : triangularInverse (2 * D + (k - 1) * k / 2 - 1) + H ≤ E.card + k + 3) :
    ∃ S ⊆ E, (∑ x ∈ S, x) % 2 = 0 ∧
      2 * D + 2 * k * H + k * (k + 1) ≤ (∑ x ∈ S, x) ∧ (∑ x ∈ S, x) ≤ 5 * D := by
  let L := triangularInverse (2 * D + (k - 1) * k / 2 - 1)
  change L + H ≤ E.card + k + 3 at hc
  have hL : 2 * D + (k - 1) * k / 2 - 1 < (L + 1) * (L + 2) / 2 :=
    (triangularInverse_spec _).2
  have hL₂ : 4 * D ≤ (L + 1) * (L + 2) := by omega
  have hsq : 1000 * ((k + 2) * (k + 2)) ≤ D :=
    (Nat.mul_le_mul (Nat.le_mul_of_pos_right _ (by omega))
      (Nat.mul_le_mul_left _ (by omega))).trans hD
  have hsmall : 2 * (2 * k * H + k * (k + 1)) ≤ D := by
    have h : 4 * (k * (H + k + 1)) ≤ D :=
      (Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))).trans hD
    nlinarith only [h, Nat.zero_le (k * (k + 1))]
  have hs : 4 * (k + 5) ≤ E.card := by
    by_contra! h
    have h₁ : L + 1 ≤ 8 * (k + 2) := by omega
    have h₂ : L + 2 ≤ 8 * (k + 2) := by omega
    nlinarith only [hL₂, hsq, Nat.mul_le_mul h₁ h₂, Nat.zero_le k, Nat.zero_le (k * k)]
  have hbound := Nat.mul_le_mul (show 4 * (L + 1) ≤ 5 * E.card by omega)
    (show 4 * (L + 2) ≤ 5 * E.card by omega)
  have hsum : 5 * D ≤ 2 * (E.card * (E.card + 1)) := by
    nlinarith only [hL₂, hbound, Nat.zero_le D, Nat.zero_le E.card]
  have hm := fourth_local_odd_minimum (E := E) (fun _ hx => (mem_Icc.mp (hE hx)).1) he
  have hpos : 0 < k * (k + 1) := Nat.mul_pos (by omega) (by omega)
  obtain ⟨S, hS, hl, hu⟩ := exists_crossing_sum hE
    (show 0 < 2 * D + 2 * k * H + k * (k + 1) by omega) (by omega)
  refine ⟨S, hS, Nat.dvd_iff_mod_eq_zero.mp ?_, hl, by omega⟩
  exact Finset.dvd_sum (fun x hx => Nat.dvd_iff_mod_eq_zero.mpr (he x (hS hx)))

end Erdos361.Reciprocal
