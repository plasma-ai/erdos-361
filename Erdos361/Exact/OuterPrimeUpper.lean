module

public import Erdos361.Exact.OuterPrimeAccounting
public import Erdos361.Exact.OuterPrimeProgression
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Charging excess terms on the prefix to distinct missing multiples -/

@[expose] public section

namespace Erdos361.Reciprocal.OuterPrime

variable {p n N t m a : ℕ} {A : Finset ℕ} (D : Data p n N t m a)
include D

/-- Reflect the indices about the top allowed index. The half-integral
case can give equality, which avoidance itself excludes. -/
private theorem sum_le {B : Finset ℕ} (hc : B.card = 2 * t)
    (hB : ∀ x ∈ B, p ∣ x + n ∧ x + n ≤ p * (m + t - 1 + a)) :
    (∑ x ∈ B, x) ≤ n := by
  let j := m + t - 1 + a
  let f (x : ℕ) := p * j - (x + n)
  have he (x : ℕ) (hx : x ∈ B) : f x + (x + n) = p * j :=
    Nat.sub_add_cancel (hB x hx).2
  have hi : Set.InjOn f B := by
    intro x hx y hy h
    have := he x hx
    have := he y hy
    omega
  have hs := spacing (p := p) hi (fun x hx => Nat.dvd_sub (dvd_mul_right _ j) (hB x hx).1) hc.ge
  have hsum := Finset.sum_congr (rfl : B = B) he
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
    smul_eq_mul, smul_eq_mul, hc] at hsum
  have ht := D.large
  have hj : j + 1 = m + t + a := by unfold j; omega
  have hn : p * n = n + 2 * t * n := by rw [D.odd]; ring
  have hgap : 2 * t * (p * j) + p * t ≤ p * n + p * (2 * t * t) := by
    rw [D.target]
    nlinarith only [congrArg (fun z => 2 * t * p * z) hj, Nat.mul_le_mul_left (p * t) D.bit]
  omega

private theorem deficit {B : Finset ℕ} (ha : Avoids A n)
    (hb : B ⊆ A) (hc : B.card = 2 * t)
    (hB : ∀ x ∈ B, ¬ p ∣ x ∧ p ∣ x + n ∧ n ≤ 2 * t * x + N ∧ x + n ≤ p * (m + t - 1 + a)) :
    (∑ b ∈ B, b) < n ∧ n - (∑ b ∈ B, b) ∈ multiplesInInterval N p \ A := by
  have hle := sum_le D hc (fun x hx => ⟨(hB x hx).2.1, (hB x hx).2.2.2⟩)
  have hlt := lt_of_le_of_ne hle (ha B (Finset.mem_powerset.mpr hb))
  have hlow := Finset.sum_le_sum (fun x hx => (hB x hx).2.2.1)
  rw [Finset.sum_const, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul,
    smul_eq_mul, hc, ← Nat.mul_add] at hlow
  have := D.large
  have hsize := Nat.le_of_mul_le_mul_left hlow (by omega : 0 < 2 * t)
  have hsum : p ∣ ∑ b ∈ B, (b + n) := Finset.dvd_sum fun b hb => (hB b hb).2.1
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, hc] at hsum
  have hdiv := deficit_dvd D hsum
  refine ⟨hlt, Finset.mem_sdiff.mpr ⟨mem_multiples D.prime.pos
    (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hdiv, ?_⟩⟩
  intro hy
  have hnot : n - (∑ b ∈ B, b) ∉ B := fun h => (hB _ h).1 hdiv
  apply ha (insert _ B) (Finset.mem_powerset.mpr (Finset.insert_subset hy hb))
  rw [Finset.sum_insert hnot, Nat.sub_add_cancel hle]

private theorem early {E : Finset ℕ} (ha : Avoids A n) (he : E ⊆ A)
    (hE : ∀ x ∈ E, ¬ p ∣ x ∧ p ∣ x + n ∧ n ≤ 2 * t * x + N ∧ x + n ≤ p * (m + t - 1 + a)) :
    E.card ≤ (multiplesInInterval N p \ A).card + (2 * t - 1) := by
  have := D.large
  by_cases hs : 2 * t - 1 ≤ E.card
  · obtain ⟨C, hC, hc⟩ := Finset.exists_subset_card_eq hs
    have hstep (x : ℕ) (hx : x ∈ E \ C) :
        x + (∑ c ∈ C, c) < n ∧ n - (x + ∑ c ∈ C, c) ∈ multiplesInInterval N p \ A := by
      obtain ⟨hmem, hnot⟩ := Finset.mem_sdiff.mp hx
      have hsub := Finset.insert_subset hmem hC
      have hcount : (insert x C).card = 2 * t := by
        rw [Finset.card_insert_of_notMem hnot, hc]
        omega
      simpa only [Finset.sum_insert hnot] using
        deficit D ha (hsub.trans he) hcount (fun y hy => hE y (hsub hy))
    let f (x : ℕ) := n - (x + ∑ c ∈ C, c)
    have hmaps : Set.MapsTo f (E \ C : Finset ℕ) (multiplesInInterval N p \ A : Finset ℕ) :=
      fun x hx => (hstep x hx).2
    have hinj : Set.InjOn f (E \ C : Finset ℕ) := by
      intro x hx y hy heq
      have hxlt := (hstep x hx).1
      have hylt := (hstep y hy).1
      dsimp [f] at heq
      omega
    have hle := Finset.card_le_card_of_injOn f hmaps hinj
    rw [Finset.card_sdiff_of_subset hC] at hle
    omega
  · omega

theorem upper (hA : A ⊆ Finset.Icc 1 N) (ha : Avoids A n)
    (hclass : ∀ x ∈ A, ¬ p ∣ x → p ∣ x + n ∧ N < 2 * x ∧ n ≤ 2 * t * x + N) :
    A.card ≤ outerPrimeLow p N n := by
  let j := m + t - 1 + a
  let T := A.filter (fun x => ¬ p ∣ x)
  let E := T.filter (fun x => x + n ≤ p * j)
  have hE : E.card ≤ (multiplesInInterval N p \ A).card + (2 * t - 1) := by
    apply early D ha ((Finset.filter_subset _ T).trans (Finset.filter_subset _ A))
    intro x hx
    obtain ⟨hxT, htop⟩ := Finset.mem_filter.mp hx
    obtain ⟨hxA, hxnd⟩ := Finset.mem_filter.mp hxT
    obtain ⟨hd, _, hlo⟩ := hclass x hxA hxnd
    exact ⟨hxnd, hd, hlo, htop⟩
  have hcount := accounting D j hA (fun x hx hd => (hclass x hx hd).1)
  have := D.bit
  have := D.large
  have := D.odd
  have := D.endpoints
  rw [outerPrimeLow, outerPrimeCount, D.round.1, D.round.2, show p / 2 = t by omega]
  have hj : j = m + t - 1 + a := rfl
  change A.card + _ ≤ _ + E.card at hcount
  omega

end Erdos361.Reciprocal.OuterPrime
