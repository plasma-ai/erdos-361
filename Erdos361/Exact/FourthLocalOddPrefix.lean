module

public import Erdos361.Exact.HalfExact
import all Erdos361.Exact.Prefix
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-! # A short sum of even terms at the fourth-band join -/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

/-- Distinct positive evens have twice the triangular lower bound. -/
private theorem fourth_local_odd_minimum {E : Finset ℕ}
    (hp : ∀ x ∈ E, 0 < x) (he : ∀ x ∈ E, x % 2 = 0) :
    E.card * (E.card + 1) ≤ ∑ x ∈ E, x := by
  let f (x : ℕ) := x / 2
  have hi : Set.InjOn f E := by
    intro x hx y hy h
    unfold f at h
    have := he x hx
    have := he y hy
    omega
  have h := triangular_le_sum (E := E.image f) (by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    have := he x hx
    have := hp x hx
    unfold f
    omega)
  rw [card_image_of_injOn hi, sum_image hi, Finset.mul_sum] at h
  refine h.trans (Finset.sum_le_sum fun x hx => ?_)
  unfold f
  omega

/-- Crossing the deficit of the four odd summands with an even sum
costs at most the largest even term in overshoot. -/
theorem fourth_local_odd_prefix {E : Finset ℕ} {D H : ℕ}
    (hn : 10 ^ 18 ≤ D) (hh : 10 ^ 14 * H ≤ D)
    (hE : E ⊆ Icc 1 (2 * D + D / 10 ^ 8)) (he : ∀ x ∈ E, x % 2 = 0)
    (hc : triangularInverse (2 * D + 5) + H ≤ E.card + 1) :
    ∃ S ⊆ E, (∑ x ∈ S, x) % 2 = 0 ∧
      2 * D + 8 * H + 20 ≤ (∑ x ∈ S, x) ∧ (∑ x ∈ S, x) ≤ 5 * D := by
  let L := triangularInverse (2 * D + 5)
  have hL : 2 * D + 5 < (L + 1) * (L + 2) / 2 := (triangularInverse_spec _).2
  change L + H ≤ E.card + 1 at hc
  have hbound := Nat.mul_le_mul (show L + 1 ≤ E.card + 2 by omega)
    (show L + 2 ≤ E.card + 3 by omega)
  have hs : 16 ≤ E.card := by
    by_contra! h
    have := Nat.mul_le_mul (show E.card + 2 ≤ 17 by omega) (show E.card + 3 ≤ 18 by omega)
    omega
  have hmul : 2 * ((E.card + 2) * (E.card + 3)) ≤ 3 * (E.card * (E.card + 1)) := by
    nlinarith only [hs, Nat.mul_le_mul_right E.card hs]
  have hm := fourth_local_odd_minimum (E := E) (fun _ hx => (mem_Icc.mp (hE hx)).1) he
  obtain ⟨S, hS, hl, hu⟩ := exists_crossing_sum hE
    (show 0 < 2 * D + 8 * H + 20 by omega) (by omega)
  refine ⟨S, hS, Nat.dvd_iff_mod_eq_zero.mp ?_, hl, by omega⟩
  exact Finset.dvd_sum (fun x hx => Nat.dvd_iff_mod_eq_zero.mpr (he x (hS hx)))

/-- The triangular inverse at this join is negligible on the
scale of a tenth of the band width. -/
theorem fourth_local_odd_inverse {D : ℕ} (hn : 10 ^ 18 ≤ D) :
    1000 * triangularInverse (2 * D + 5) ≤ D := by
  let L := triangularInverse (2 * D + 5)
  have hL : L * (L + 1) / 2 ≤ 2 * D + 5 := (triangularInverse_spec _).1
  change 1000 * L ≤ D
  by_contra! h
  have := Nat.mul_le_mul_left L (show 5000 ≤ L + 1 by omega)
  omega

end Erdos361.Reciprocal
