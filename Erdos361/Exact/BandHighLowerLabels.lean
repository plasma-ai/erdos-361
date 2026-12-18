module

public import Erdos361.Reciprocal.Definitions
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Labels for the complementary construction

The intervals (ju, jN) admit both endpoints for j = 1. In a sum of
distinct terms, equality at either endpoint requires a singleton.
-/

@[expose] public section

namespace Erdos361.Reciprocal

/-- A term lies in an open band or at an endpoint of the first band. -/
def BandLabel (u N x : ℕ) : Prop :=
  x = u ∨ x = N ∨ ∃ j : ℕ, j * u < x ∧ x < j * N

/-- Adding the labels places the sum in the corresponding band.
Two distinct terms force both inequalities to be strict. -/
theorem band_label_sum {u N : ℕ} {S : Finset ℕ} (hN : u < N)
    (h : ∀ x ∈ S, BandLabel u N x) (hs : S.Nonempty) :
    BandLabel u N (∑ x ∈ S, x) := by
  by_cases hsmall : S.card ≤ 1
  · have := Finset.card_pos.mpr hs
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp (show S.card = 1 by omega)
    rw [Finset.sum_singleton]
    exact h x (Finset.mem_singleton_self x)
  have hlabel (x : ℕ) (hx : x ∈ S) : ∃ j : ℕ, j * u ≤ x ∧ x ≤ j * N ∧
      (x ≠ u → j * u < x) ∧ (x ≠ N → x < j * N) := by
    rcases h x hx with rfl | rfl | ⟨j, hl, hr⟩
    · exact ⟨1, by omega⟩
    · exact ⟨1, by omega⟩
    · exact ⟨j, hl.le, hr.le, fun _ => hl, fun _ => hr⟩
  choose! j hlow hhigh hl hr using hlabel
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (show 1 < S.card by omega)
  have hne (t : ℕ) : ∃ z ∈ S, z ≠ t := by
    by_cases hxt : x = t
    · exact ⟨y, hy, by omega⟩
    · exact ⟨x, hx, hxt⟩
  refine Or.inr (Or.inr ⟨∑ x ∈ S, j x, ?_, ?_⟩)
  · obtain ⟨z, hz, hzu⟩ := hne u
    rw [Finset.sum_mul]
    exact Finset.sum_lt_sum hlow ⟨z, hz, hl z hz hzu⟩
  · obtain ⟨z, hz, hzN⟩ := hne N
    rw [Finset.sum_mul]
    exact Finset.sum_lt_sum hhigh ⟨z, hz, hr z hz hzN⟩

/-- If k is even, the first label above k / 2 has twice its
lower endpoint at least (k + 1)u + 2. -/
private theorem band_label_index {n k u h j : ℕ} (heven : n = 2 * h) (hu : 2 ≤ u)
    (hbound : n ≤ (k + 1) * u ∨ (k % 2 = 0 ∧ n ≤ (k + 1) * u + 2))
    (hl : j * u < h) : j ≤ k / 2 := by
  by_contra! hj
  rcases hbound with hn | ⟨hk, hn⟩
  · have := Nat.mul_le_mul_right u (show k + 1 ≤ 2 * j by omega)
    rw [Nat.mul_assoc] at this
    omega
  · have := Nat.mul_le_mul_right u (show k + 1 + 1 ≤ 2 * j by omega)
    rw [Nat.succ_mul, Nat.mul_assoc] at this
    omega

/-- A band reaching the midpoint from below must end at or
below it. The only included endpoints belong to the first band. -/
theorem band_label_excludes_half {n k N u h x : ℕ} (hk : 3 ≤ k)
    (heven : n = 2 * h) (hN : u < N) (hkN : k * N ≤ n) (hu : 2 ≤ u)
    (hbound : n ≤ (k + 1) * u ∨ (k % 2 = 0 ∧ n ≤ (k + 1) * u + 2))
    (hx : BandLabel u N x) : x ≠ h := by
  have htop := (Nat.mul_le_mul_right N hk).trans hkN
  rcases hx with rfl | rfl | ⟨j, hl, hr⟩
  · omega
  · omega
  · rintro rfl
    have hj := band_label_index heven hu hbound hl
    have := (Nat.mul_le_mul_right N (show 2 * j ≤ k by omega)).trans hkN
    rw [Nat.mul_assoc] at this
    omega

/-- Every term below the midpoint admits a label through k / 2.
Equality at a boundary is confined to a first-band endpoint. -/
theorem band_label_below {n k N u h x : ℕ} (hk : 3 ≤ k)
    (heven : n = 2 * h) (hN : u < N) (hkN : k * N ≤ n) (hu : 2 ≤ u)
    (hbound : n ≤ (k + 1) * u ∨ (k % 2 = 0 ∧ n ≤ (k + 1) * u + 2))
    (hx : BandLabel u N x) (hxh : x < h) :
    ∃ j : ℕ, j ≤ k / 2 ∧ j * u ≤ x ∧ x ≤ j * N ∧ (x ≠ u → j * u < x) ∧
      (x ≠ N → x < j * N) ∧ (x = u → j = 1) := by
  rcases hx with rfl | rfl | ⟨j, hl, hr⟩
  · exact ⟨1, by omega⟩
  · exact ⟨1, by omega⟩
  · refine ⟨j, band_label_index heven hu hbound (hl.trans hxh), hl.le, hr.le,
      fun _ => hl, fun _ => hr, ?_⟩
    intro he
    have hj : 0 < j := Nat.pos_of_ne_zero (by rintro rfl; omega)
    have := Nat.le_mul_of_pos_left u hj
    omega

end Erdos361.Reciprocal
