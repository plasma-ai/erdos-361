module

public import Erdos361.Exact.OuterPrimeClass
public import Erdos361.Exact.OuterPrimeUpper
public import Erdos361.Exact.OuterPrimeUpperHigh
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Both finite upper bounds from the number of missing multiples -/

@[expose] public section

namespace Erdos361.Reciprocal.OuterPrime

variable {p n N t m a k : ℕ} {A : Finset ℕ} (D : Data p n N t m a)
  (H : Margin p N m (n / k)) (hk : 0 < k) (ha : Avoids A n)
  (hh : k * p * p * (4 * p + 3) * ((multiplesInInterval N p \ A).card + 1) ≤ n)

include D hk ha hh in
private theorem complete {B : Finset ℕ} (hB : B ⊆ A \ multiplesInInterval N p)
    (he : ((∑ b ∈ B, b : ℕ) : ZMod p) = n) : n < (∑ b ∈ B, b) + n / k := by
  by_contra! h
  have hle : (∑ b ∈ B, b) ≤ n := (Nat.le_add_right _ _).trans h
  have hd := (Nat.modEq_iff_dvd' hle).mp ((ZMod.natCast_eq_natCast_iff _ _ _).mp he)
  apply forbid_deficit_of_multiples (k := p) D.prime.pos ha hB hd _ _ hle
  · refine le_trans ?_ (show n / k ≤ n - (∑ b ∈ B, b) by omega)
    apply (Nat.le_div_iff_mul_le hk).mpr
    let L := (multiplesInInterval N p \ A).card
    have hcost : 2 * (L + 2 * p) + 3 ≤ (4 * p + 3) * (L + 1) := by
      nlinarith [Nat.zero_le (p * L)]
    exact (Nat.mul_le_mul_right k (Nat.mul_le_mul_left p (Nat.mul_le_mul_left p hcost))).trans
      ((by ring : p * (p * ((4 * p + 3) * (L + 1))) * k = k * p * p * (4 * p + 3) * (L + 1)).le.trans hh)
  · have hp := D.prime.pos
    have ht := D.large
    have ho := D.odd
    have hs := D.size
    have hm : t ≤ m := by nlinarith
    have hreach : m ≤ p * (N / p) := by
      nlinarith [D.room, Nat.lt_mul_div_succ N hp]
    refine le_trans ?_ (Nat.mul_le_mul_left p hreach)
    nlinarith only [D.target, congrArg (· * m) ho, Nat.mul_le_mul_left t D.bit, hm]

include D H hk ha hh

private theorem competitive {F : Finset ℕ} (hf : F ⊆ A) (hF : F ⊆ Finset.Icc 1 N)
    (hc : outerPrimeCount p N n ≤ F.card) :
    ∀ x ∈ F, ¬ p ∣ x → p ∣ x + n ∧ N < 2 * x ∧ n ≤ 2 * t * x + N := by
  let C := F \ multiplesInInterval N p
  have hC : C ⊆ Finset.Icc 1 N := Finset.sdiff_subset.trans hF
  have hnd (x : ℕ) (hx : x ∈ C) : ¬ p ∣ x :=
    fun h => (Finset.mem_sdiff.mp hx).2 (mem_multiples D.prime.pos (hC hx) h)
  have hsize : (N + n) / p - m ≤ C.card := by
    have h : F.card ≤ C.card + (multiplesInInterval N p).card := Finset.card_le_card_sdiff_add_card
    rw [multiplesInInterval_card N D.prime.pos] at h
    rw [outerPrimeCount, D.round.1] at hc
    omega
  have hav := classify D H (fun B hB => complete D hk ha hh
    (hB.trans (Finset.sdiff_subset_sdiff hf (Finset.Subset.refl _)))) hC hnd hsize
  intro x hx hnot
  apply hav x
  refine Finset.mem_sdiff.mpr ⟨hx, ?_⟩
  intro he
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
  exact hnot (dvd_mul_right _ _)

theorem finite :
    (A ⊆ Finset.Icc 1 N → A.card ≤ outerPrimeLow p N n) ∧
    (A ⊆ Finset.Icc 1 (n - N - 1) → A.card ≤ outerPrimeHigh p N n) := by
  have := D.odd
  have := D.large
  have := D.bit
  constructor
  · intro hA
    by_contra! h
    apply h.not_ge
    apply upper D hA ha
    apply competitive D H hk ha hh (Finset.Subset.refl _) hA
    rw [outerPrimeLow, D.round.2] at h
    omega
  · intro hA
    by_contra! h
    apply h.not_ge
    apply upper_high D hA ha
    apply competitive D H hk ha hh Finset.inter_subset_left Finset.inter_subset_right
    have := outer_pairs D.half hA ha
    rw [outerPrimeHigh, D.round.2] at h
    omega

end Erdos361.Reciprocal.OuterPrime
