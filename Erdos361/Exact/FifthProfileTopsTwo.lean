module

public import Erdos361.Exact.FifthProfileData
import Erdos361.UpperBound.Shared.Triples

/-! # Primitive rows with at most two labels at the fifth join -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- A prefix of gcd one has a nonzero class. If there is only one
such class, its representative is coprime to the order. -/
theorem fifth_profile_tops_two {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {d : ℕ}
    (hg : FifthGcd U S (4 / 21)) (hd : d = 8 ∨ d = 9)
    (hrow : ∀ᶠ n in U, d ∣ leastPositive (S n) ∧ ¬ d ∣ n ∧
      (rowResidues (S n) d ⌊(4 / 21 : ℝ) * n⌋₊).card ≤ 2) : FifthProfileTwo U S := by
  classical
  have : NeZero d := ⟨by omega⟩
  obtain ⟨A, hA⟩ := Shared.exists_eventually_eq_of_finite U
    fun n => rowResidues (S n) d ⌊(4 / 21 : ℝ) * n⌋₊
  unfold FifthGcd at hg
  obtain ⟨n, hn, hAn, -, -, hc⟩ := (hg.and (hA.and hrow)).exists
  let X := prefixMembers (S n) ⌊(4 / 21 : ℝ) * n⌋₊
  have hmem (m : ℕ) (hm : m ∈ X) : (m : ZMod d) ∈ A := by
    rw [← hAn]
    exact natCast_mem_rowResidues (mem_prefixMembers.mp hm).2 (mem_prefixMembers.mp hm).1.2
  obtain ⟨x, hx, hdx⟩ : ∃ x ∈ X, ¬ d ∣ x := by
    by_contra! hall
    have h : d ∣ X.gcd id := Finset.dvd_gcd hall
    rw [show X.gcd id = 1 from hn] at h
    have := Nat.eq_one_of_dvd_one h
    omega
  have hne : (0 : ZMod d) ≠ (x : ZMod d) := fun h => hdx ((ZMod.natCast_eq_zero_iff _ _).mp h.symm)
  have heq : A = {0, (x : ZMod d)} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨by rw [← hAn]; exact zero_mem_rowResidues _ _ _, hmem x hx⟩
    · rw [Finset.card_pair hne, ← hAn]
      exact hc
  have hcop : Nat.Coprime x d := by
    have hdiv : Nat.gcd x d ∣ X.gcd id := by
      apply Finset.dvd_gcd
      intro m hm
      have hm' := hmem m hm
      rw [heq, Finset.mem_insert, Finset.mem_singleton] at hm'
      rcases hm' with h | h
      · exact (Nat.gcd_dvd_right x d).trans ((ZMod.natCast_eq_zero_iff _ _).mp h)
      · have hmod := ((ZMod.natCast_eq_natCast_iff _ _ _).mp h).of_dvd (Nat.gcd_dvd_right x d)
        exact Nat.modEq_zero_iff_dvd.mp (hmod.trans (Nat.modEq_zero_iff_dvd.mpr (Nat.gcd_dvd_left x d)))
    rw [show X.gcd id = 1 from hn] at hdiv
    exact Nat.eq_one_of_dvd_one hdiv
  refine ⟨d, x, hd, (ZMod.isUnit_iff_coprime x d).mpr hcop, ?_⟩
  exact (hrow.and hA).mono fun _ h => ⟨h.1.1, h.1.2.1, h.2.trans heq⟩

end Erdos361.Reciprocal
