module

public import Erdos361.Exact.OuterProfileData

/-! # Restricting a two-class support to the original cutoff -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- When the larger prefix lies in two classes, primitivity of the
smaller one ensures that its nonzero class survives the restriction. -/
theorem outer_two_return {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {s t : ℝ} {k : ℕ}
    (hg : OuterGcd U S s) (hst : s ≤ t) (h : OuterProfileTwo U S t k) :
    OuterProfileTwo U S s k := by
  obtain ⟨e, u, he, he', hu, hrow⟩ := h
  refine ⟨e, u, he, he', hu, ?_⟩
  filter_upwards [hg, hrow] with n hn ⟨hdx, hdn, hr⟩
  refine ⟨hdx, hdn, ?_⟩
  have hsub : rowResidues (S n) e ⌊s * n⌋₊ ⊆ {0, u} := by
    rw [← hr]
    exact rowResidues_mono _ _ (Nat.floor_mono (mul_le_mul_of_nonneg_right hst (Nat.cast_nonneg n)))
  obtain ⟨x, hx, hxe⟩ : ∃ x ∈ prefixMembers (S n) ⌊s * n⌋₊, ¬ e ∣ x := by
    by_contra! hall
    have hdiv : e ∣ (prefixMembers (S n) ⌊s * n⌋₊).gcd id := Finset.dvd_gcd hall
    rw [hn] at hdiv
    have := Nat.eq_one_of_dvd_one hdiv
    omega
  have hx' : (x : ZMod e) ∈ rowResidues (S n) e ⌊s * n⌋₊ :=
    natCast_mem_rowResidues (mem_prefixMembers.mp hx).2 (mem_prefixMembers.mp hx).1.2
  have hxu : (x : ZMod e) = u := by
    have hmem := hsub hx'
    rw [Finset.mem_insert, Finset.mem_singleton] at hmem
    exact hmem.resolve_left fun hzero => hxe ((ZMod.natCast_eq_zero_iff _ _).mp hzero)
  exact Finset.Subset.antisymm hsub (Finset.insert_subset (zero_mem_rowResidues _ _ _)
    (Finset.singleton_subset_iff.mpr (hxu ▸ hx')))

end Erdos361.Reciprocal
