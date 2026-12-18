module

public import Erdos361.Exact.OuterPrimeChain
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith

/-! # The reflected upper bound on a prime ramp -/

@[expose] public section

namespace Erdos361.Reciprocal.OuterPrime

variable {p n N t m a : ℕ} {A : Finset ℕ} (D : Data p n N t m a)

private theorem unique_start {x z w i j : ℕ} (hz : x ≤ z) (hw : x ≤ w)
    (hz' : z < 2 * x) (hw' : w < 2 * x) (h : z + i * x = w + j * x) : z = w := by
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · have := Nat.mul_le_mul_right x (show i + 1 ≤ j from hlt)
    rw [Nat.succ_mul] at this
    omega
  · omega
  · have := Nat.mul_le_mul_right x (show j + 1 ≤ i from hgt)
    rw [Nat.succ_mul] at this
    omega

include D

/-- Assign the midpoint to the least term. Every other term starts
a chain, and no two chains meet since all starts are in [x,2x). -/
private theorem charges {E : Finset ℕ} (ha : Avoids A n)
    (hE : ∀ z ∈ E, z ∈ A ∧ z ≤ N ∧ p ∣ z + n ∧ N < 2 * z ∧
      n ≤ 2 * t * z + N ∧ z + n ≤ p * (m + a)) :
    E.card ≤ ((Finset.Ioc N (n / 2)).filter (fun y => y ∉ A ∧ n - y ∉ A)).card +
      (multiplesInInterval N p \ (A ∩ Finset.Icc 1 N)).card + 1 := by
  by_cases he : E.Nonempty
  · let x := E.min' he
    have hx : x ∈ E := E.min'_mem he
    obtain ⟨hxA, _, hxp, hxN, hxlo, _⟩ := hE x hx
    have site (z : ℕ) (hz : z ∈ E) :
        ∃ y : ℕ, ((z = x ∧ y = n / 2) ∨ (y < n / 2 ∧ ∃ i, y = z + i * x)) ∧
          N < y ∧ y ≤ n / 2 ∧ (y ∈ A → n ≤ 2 * y + N ∧ p ∣ y + t * n) ∧
          (y ∉ A → n - y ∉ A) := by
      have hmin : x ≤ z := E.min'_le z hz
      rcases hmin.eq_or_lt with rfl | hlt
      · have := D.half
        have := D.even
        have hd : p ∣ n / 2 + t * n := by
          refine ⟨n / 2, ?_⟩
          rw [D.odd, Nat.succ_mul, mul_comm 2 t, mul_assoc, Nat.mul_div_cancel' D.even, add_comm]
        exact ⟨n / 2, Or.inl ⟨rfl, rfl⟩, by omega, le_rfl, fun _ => ⟨by omega, hd⟩,
          fun h => by rwa [show n - n / 2 = n / 2 by omega]⟩
      obtain ⟨hzA, _, hzp, _, _, hzhi⟩ := hE z hz
      obtain ⟨y, hi, hlo, hhi, hs, hm⟩ := chain D ha hxA hzA hlt hxN hxlo hxp hzp hzhi
      exact ⟨y, Or.inr ⟨hhi, hi⟩, hlo, hhi.le, hs, hm⟩
    choose! f hf hlow hhigh hsel hmiss using site
    have hinj : Set.InjOn f E := by
      intro z hz w hw heq
      have hzmin : x ≤ z := E.min'_le z hz
      have hwmin : x ≤ w := E.min'_le w hw
      have := (hE z hz).2.1
      have := (hE w hw).2.1
      rcases hf z hz with ⟨rfl, h⟩ | ⟨h, i, hi⟩ <;>
        rcases hf w hw with ⟨rfl, h'⟩ | ⟨h', j, hj⟩
      · rfl
      · omega
      · omega
      · exact unique_start hzmin hwmin (by omega) (by omega) (hi.symm.trans (heq.trans hj))
    let Y := E.image f
    have hcard : Y.card = E.card := Finset.card_image_of_injOn hinj
    have hempty : Y \ A ⊆ (Finset.Ioc N (n / 2)).filter (fun y => y ∉ A ∧ n - y ∉ A) := by
      intro y hy
      obtain ⟨hyY, hnot⟩ := Finset.mem_sdiff.mp hy
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hyY
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hlow z hz, hhigh z hz⟩,
        hnot, hmiss z hz hnot⟩
    have hbound : (Y ∩ A).card ≤ (multiplesInInterval N p \ (A ∩ Finset.Icc 1 N)).card + 1 := by
      apply selected D ha
      intro y hy
      obtain ⟨hyY, hyA⟩ := Finset.mem_inter.mp hy
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hyY
      exact ⟨hyA, hlow z hz, hhigh z hz, hsel z hz hyA⟩
    have := Finset.card_le_card hempty
    have := Finset.card_sdiff_add_card_inter Y A
    omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp he]

theorem upper_high (hA : A ⊆ Finset.Icc 1 (n - N - 1)) (ha : Avoids A n)
    (hclass : ∀ x ∈ A ∩ Finset.Icc 1 N, ¬ p ∣ x → p ∣ x + n ∧ N < 2 * x ∧ n ≤ 2 * t * x + N) :
    A.card ≤ outerPrimeHigh p N n := by
  let C := A ∩ Finset.Icc 1 N
  let E := (C.filter (fun x => ¬ p ∣ x)).filter (fun x => x + n ≤ p * (m + a))
  have hE : ∀ x ∈ E, x ∈ A ∧ x ≤ N ∧ p ∣ x + n ∧ N < 2 * x ∧
      n ≤ 2 * t * x + N ∧ x + n ≤ p * (m + a) := by
    intro x hx
    obtain ⟨hxT, htop⟩ := Finset.mem_filter.mp hx
    obtain ⟨hxC, hxnd⟩ := Finset.mem_filter.mp hxT
    obtain ⟨hd, hn, hlo⟩ := hclass x hxC hxnd
    obtain ⟨hxA, hxN⟩ := Finset.mem_inter.mp hxC
    exact ⟨hxA, (Finset.mem_Icc.mp hxN).2, hd, hn, hlo, htop⟩
  have hlow := charges D ha hE
  have hcount : C.card + (multiplesInInterval N p \ C).card ≤
      N / p + ((N + n) / p - (m + a)) + E.card :=
    accounting D (m + a) Finset.inter_subset_right fun x hx hd => (hclass x hx hd).1
  have hpairs := outer_pairs D.half hA ha
  have := D.bit
  have := D.endpoints
  have := D.prime.pos
  rw [outerPrimeHigh, outerPrimeCount, D.round.1, D.round.2]
  unfold C at hcount
  omega

end Erdos361.Reciprocal.OuterPrime
