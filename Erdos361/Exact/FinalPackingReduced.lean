module

public import Erdos361.Exact.FinalPackingArms
import all Erdos361.Certificates.Row24UpperPacking.ReducedSound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Reduction to the numerical upper packing arms

The three deficit bounds and the four five-slot bounds dominate the
physical report without any strict lower bound on the mass. Keep the
zero deficit and the period together when the unit branch requires it.
-/

@[expose] public section

namespace Erdos361.Reciprocal

open Row24 Certificates.Row24UpperPacking

variable {s a p d f : ℝ}

private theorem reduced_deficit (hW : 0 ≤ s - 4 * a) (hd : UpperPackingDeficit s a p d) :
    ∃ d', FinalDeficit s a p d' ∧ d ≤ d' := by
  rcases hd.le_frontier hW with h | h | h
  · exact ⟨0, Or.inl rfl, h⟩
  · refine ⟨_, Or.inr (Or.inl rfl), ?_⟩
    norm_num [upperPackingDeficitAt, repeatRank] at h
    exact h
  · refine ⟨_, Or.inr (Or.inr rfl), ?_⟩
    norm_num [upperPackingDeficitAt, repeatRank] at h
    exact h

private theorem reduced_upper (ha : 0 ≤ a)
    (hWg : 0 ≤ s - 4 * a - ((5 * s - 1) / 11 - (24 * s - 7) / 33))
    (hf : UpperPackingArm s a p ((24 * s - 7) / 33) ((5 * s - 1) / 11) f) :
    ∃ f', FinalArm s a p f' ∧ f ≤ f' := by
  obtain ⟨entry, hentry, hle, hcap⟩ := frontier_upper hf ha hWg
  simp only [frontierUppers, frontierRanks, List.map_cons, List.map_nil, List.mem_cons,
    List.not_mem_nil, or_false] at hentry
  rcases hentry with rfl | rfl | rfl | rfl
  · exact ⟨a, Or.inl rfl, by simpa [packingPoint] using hle⟩
  all_goals
    simp only [frontierArm, Option.toList_some, List.mem_singleton, forall_eq,
      Certificates.Row24Signed.Form.val_sub, Certificates.Row24Signed.Form.val_add,
      Certificates.Row24Signed.Form.val_smul, span_val, gap_val,
      Certificates.Row24Signed.val_least, Certificates.Row24Signed.val_mass] at hle hcap
    norm_num [armCoefficient, capCoefficient, packingPoint] at hle hcap
  · exact ⟨_, Or.inr (Or.inl ⟨rfl, by linarith only [hcap]⟩), by linarith only [hle]⟩
  · exact ⟨_, Or.inr (Or.inr (Or.inl ⟨rfl, by linarith only [hcap]⟩)), by linarith only [hle]⟩
  · exact ⟨_, Or.inr (Or.inr (Or.inr ⟨rfl, by linarith only [hcap]⟩)), by linarith only [hle]⟩

/-- The reduced arms dominate both physical bounds and preserve the restricted unit case. -/
theorem final_packing_reduced (ha : 0 ≤ a) (hW : 0 ≤ s - 4 * a)
    (hWg : 0 ≤ s - 4 * a - ((5 * s - 1) / 11 - (24 * s - 7) / 33))
    (hd : UpperPackingDeficit s a p d)
    (hf : UpperPackingArm s a p ((24 * s - 7) / 33) ((5 * s - 1) / 11) f) :
    ∃ d' f', FinalDeficit s a p d' ∧ FinalArm s a p f' ∧ d ≤ d' ∧ f ≤ f' ∧
      (d = 0 → f = a → d' = 0 ∧ f' = a) := by
  by_cases h : d = 0 ∧ f = a
  · exact ⟨d, f, Or.inl h.1, Or.inl h.2, le_rfl, le_rfl, fun _ _ => h⟩
  obtain ⟨d', hd', hdle⟩ := reduced_deficit hW hd
  obtain ⟨f', hf', hfle⟩ := reduced_upper ha hWg hf
  exact ⟨d', f', hd', hf', hdle, hfle, fun h₀ h₁ => (h ⟨h₀, h₁⟩).elim⟩

end Erdos361.Reciprocal
