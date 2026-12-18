module

public import Erdos361.Reciprocal.Definitions
import Erdos361.Exact.BandHighLowerLabels
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# A complementary witness near each reciprocal

Select a lower index if it is an endpoint of the prefix or lies
strictly between matching multiples of the endpoints. Otherwise
select its complement. The midpoint is its own complement.
-/

@[expose] public section

namespace Erdos361.Reciprocal

/-- Reaching n requires total label at least k + 1. Except for u,
each term contributes at least one above its lower endpoint. Even
with two units to spare this would require two identical terms. -/
private theorem band_high_below {S : Finset ℕ} {n k N u h : ℕ}
    (hk : 3 ≤ k) (heven : n = 2 * h) (hN : u < N) (hkN : k * N ≤ n) (hu : 2 ≤ u)
    (hbound : n ≤ (k + 1) * u ∨ (k % 2 = 0 ∧ n ≤ (k + 1) * u + 2))
    (hS : ∀ x ∈ S, x < h ∧ BandLabel u N x) : (∑ x ∈ S, x) ≠ n := by
  intro hsum
  choose! j hj _ hright hl hr hfirst using fun x (hx : x ∈ S) =>
    band_label_below hk heven hN hkN hu hbound (hS x hx).2 (hS x hx).1
  have htotal : k + 1 ≤ ∑ x ∈ S, j x := by
    obtain ⟨x, hx, hne⟩ : ∃ x ∈ S, x ≠ N := by
      by_contra! he
      have hsub : S ⊆ {N} := fun y hy => Finset.mem_singleton.mpr (he y hy)
      have hle := Finset.sum_le_sum_of_subset (f := fun y => y) hsub
      rw [Finset.sum_singleton] at hle
      have := (Nat.mul_le_mul_right N hk).trans hkN
      omega
    have hlt := Finset.sum_lt_sum hright ⟨x, hx, hr x hx hne⟩
    rw [hsum, ← Finset.sum_mul] at hlt
    by_contra! hsmall
    exact hlt.not_ge ((Nat.mul_le_mul_right N (by omega)).trans hkN)
  let T := S.erase u
  have hleft (x : ℕ) (hx : x ∈ T) : j x * u + 1 ≤ x := by
    obtain ⟨hne, hxS⟩ := Finset.mem_erase.mp hx
    exact hl x hxS hne
  have hbudget : k ≤ ∑ x ∈ T, j x ∧ (∑ x ∈ T, x) ≤ (∑ x ∈ T, j x) * u + 2 := by
    have hroom : n ≤ (k + 1) * u + 2 := by omega
    by_cases hmem : u ∈ S
    · have hjT : (∑ x ∈ T, j x) + j u = ∑ x ∈ S, j x := Finset.sum_erase_add _ j hmem
      have hsT : (∑ x ∈ T, x) + u = n :=
        (Finset.sum_erase_add _ (fun x => x) hmem).trans hsum
      rw [hfirst _ hmem rfl] at hjT
      have hle : k ≤ ∑ x ∈ T, j x := by omega
      have := Nat.mul_le_mul_right u hle
      rw [Nat.succ_mul] at hroom
      exact ⟨hle, by omega⟩
    · rw [show T = S from Finset.erase_eq_of_notMem hmem]
      have := Nat.mul_le_mul_right u htotal
      omega
  have hc : T.card = 2 := by
    have hle := Finset.sum_le_sum hleft
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, smul_eq_mul, mul_one] at hle
    have htop := Finset.sum_le_sum (fun x (hx : x ∈ T) => hj x (Finset.mem_of_mem_erase hx))
    rw [Finset.sum_const, smul_eq_mul] at htop
    by_contra! hbad
    have := Nat.mul_le_mul_right (k / 2) (show T.card ≤ 1 by omega)
    omega
  obtain ⟨x, y, hne, hT⟩ := Finset.card_eq_two.mp hc
  have hx : x ∈ T := by simp [hT]
  have hy : y ∈ T := by simp [hT]
  rw [hT, Finset.sum_pair hne, Finset.sum_pair hne, Nat.add_mul] at hbudget
  have hxj := hj x (Finset.mem_of_mem_erase hx)
  have hyj := hj y (Finset.mem_of_mem_erase hy)
  have hxl := hleft x hx
  have hyl := hleft y hy
  rw [show j x = j y by omega] at hxl hbudget
  omega

/-- A sum reaching the target must use a term at or above the midpoint.
All other terms then lie below the midpoint, so their positive sum has
a label and cannot be the missing complement. -/
private theorem band_high_avoids {A : Finset ℕ} {n k N u h : ℕ}
    (hk : 3 ≤ k) (heven : n = 2 * h) (hN : u < N) (hkN : k * N ≤ n) (hu : 2 ≤ u)
    (hbound : n ≤ (k + 1) * u ∨ (k % 2 = 0 ∧ n ≤ (k + 1) * u + 2))
    (hA : ∀ x ∈ A, x < h ∧ BandLabel u N x ∨ h ≤ x ∧ x < n ∧ ¬ BandLabel u N (n - x)) :
    Avoids A n := by
  intro S hS hsum
  have hSA := Finset.mem_powerset.mp hS
  obtain ⟨x, hx, hxlo⟩ : ∃ x ∈ S, h ≤ x := by
    by_contra! hl
    exact band_high_below hk heven hN hkN hu hbound (fun x hx =>
      (hA x (hSA hx)).resolve_right (fun h => (hl x hx).not_ge h.1)) hsum
  obtain ⟨_, hxhi, hcomp⟩ := (hA x (hSA hx)).resolve_left (fun h => hxlo.not_gt h.1)
  have hrest : (∑ y ∈ S.erase x, y) + x = n :=
    (Finset.sum_erase_add _ (fun y => y) hx).trans hsum
  apply hcomp
  rw [show n - x = ∑ y ∈ S.erase x, y by omega]
  apply band_label_sum hN
  · intro y hy
    obtain ⟨hne, hyS⟩ := Finset.mem_erase.mp hy
    rcases hA y (hSA hyS) with ⟨_, hyl⟩ | ⟨hylo, _⟩
    · exact hyl
    have hle : y ≤ ∑ z ∈ S.erase x, z :=
      Finset.single_le_sum (f := fun z => z) (fun _ _ => Nat.zero_le _) hy
    omega
  · by_contra! hempty
    rw [hempty, Finset.sum_empty] at hrest
    omega

/-- Keep the entire prefix [t,N] and one representative of each
remaining complementary pair. For even k the rounded threshold t
may fall below n / (k + 1) by at most two units in the target. -/
theorem band_high_lower_general {n k N t h : ℕ} (hk : 3 ≤ k)
    (heven : n = 2 * h) (hN : t < N) (hkN : k * N ≤ n) (ht : 2 ≤ t)
    (hbound : n ≤ (k + 1) * t ∨ (k % 2 = 0 ∧ n ≤ (k + 1) * t + 2)) :
    h - t + 1 ≤ intervalMaximumSize (n - N - 1) n := by
  classical
  have hthree := (Nat.mul_le_mul_right N hk).trans hkN
  let Y := Finset.Icc t h
  let pick (y : ℕ) := if BandLabel t N y then y else n - y
  have hprefix (y : ℕ) (hlo : t ≤ y) (hhi : y ≤ N) : BandLabel t N y := by
    rcases hlo.eq_or_lt with he | hl
    · exact Or.inl he.symm
    rcases hhi.eq_or_lt with he | hr
    · exact Or.inr (Or.inl he)
    exact Or.inr (Or.inr ⟨1, by simpa using hl, by simpa using hr⟩)
  have hpick (y : ℕ) (hy : y ∈ Y) :
      pick y ∈ Finset.Icc 1 (n - N - 1) ∧ min (pick y) (n - pick y) = y := by
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hy
    unfold pick
    rw [Finset.mem_Icc]
    split
    · omega
    · rename_i h
      have := mt (hprefix y hlo) h
      omega
  have hinj : Set.InjOn pick Y := by
    intro x hx y hy he
    rw [← (hpick x hx).2, ← (hpick y hy).2, he]
  have hcard : (Y.image pick).card = h - t + 1 := by
    rw [Finset.card_image_of_injOn hinj, Nat.card_Icc]
    omega
  rw [← hcard]
  apply le_intervalMaximumSize
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    exact (hpick y hy).1
  apply band_high_avoids hk heven hN hkN ht hbound
  intro x hx
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hy
  unfold pick
  split
  · rename_i hl
    exact Or.inl ⟨lt_of_le_of_ne hhi (band_label_excludes_half hk heven hN hkN ht hbound hl), hl⟩
  · rename_i hl
    rw [Nat.sub_sub_self (by omega : y ≤ n)]
    exact Or.inr ⟨by omega, by omega, hl⟩

/-- At an integral threshold u the interval witness starts exactly at u. -/
theorem band_high_lower {n k N u h : ℕ} (hk : 3 ≤ k)
    (hn : n = (k + 1) * u) (heven : n = 2 * h) (hN : u < N) (hkN : k * N ≤ n) :
    h - u + 1 ≤ intervalMaximumSize (n - N - 1) n := by
  have hu : 2 ≤ u := by
    have := Nat.mul_le_mul_left k hN
    rw [Nat.succ_mul] at hn
    rw [Nat.mul_succ] at this
    omega
  exact band_high_lower_general hk heven hN hkN hu (Or.inl hn.le)

end Erdos361.Reciprocal
