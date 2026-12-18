module

public import Erdos361.UpperBound.Outer.Kneser
public import Erdos361.UpperBound.Outer.Rows

/-!
# Two occupied cosets in a residue row

The subgroup index gives a divisor of the period. All members of the
row outside the subgroup represent one congruence class at this divisor.
-/

@[expose] public section

open scoped Pointwise

namespace Erdos361.Reciprocal

/-- A row covered by at most two cosets gives a modulus missing the
target and at most one nonzero label for the entire prefix. -/
theorem zero_labels {S : AddSubmonoid ℕ} {n N x : ℕ} [NeZero x] {H : AddSubgroup (ZMod x)}
    (hn : (n : ZMod x) ∉ H) (hc : (rowResidues S x N + OpenMathAgents.subFin H).card ≤
      2 * Nat.card H) :
    ∃ d : ℕ, d ∣ x ∧ ¬ d ∣ n ∧ ∃ u : ℕ, ∀ m ∈ S, m ≤ N → d ∣ m ∨ m ≡ u [MOD d] := by
  have hdx : H.index ∣ x := by simpa [Nat.card_zmod] using H.index_dvd_card
  refine ⟨H.index, hdx, not_index_dvd_of_natCast_notMem hn, ?_⟩
  by_cases hex : ∃ u ∈ S, u ≤ N ∧ ¬ H.index ∣ u
  · obtain ⟨u, hu, huN, hdu⟩ := hex
    refine ⟨u, fun m hm hmN => or_iff_not_imp_left.mpr fun hdm => ?_⟩
    have hsub := sub_mem_of_card_add_subFin_le (zero_mem_rowResidues S x N) hc
      (natCast_mem_rowResidues hu huN) (natCast_mem_rowResidues hm hmN)
      (fun h => hdu ((natCast_mem_iff_index_dvd H u).mp h))
      (fun h => hdm ((natCast_mem_iff_index_dvd H m).mp h))
    have hint : (((u : ℤ) - (m : ℤ) : ℤ) : ZMod x) ∈ H := by
      push_cast
      exact hsub
    rw [intCast_mem_iff_index_dvd] at hint
    exact Nat.modEq_iff_dvd.mpr hint
  · refine ⟨0, fun m hm hmN => Or.inl ?_⟩
    exact of_not_not fun hdm => hex ⟨m, hm, hmN, hdm⟩

end Erdos361.Reciprocal
