module

public import Erdos361.Exact.FinalPackingBranches
public import Erdos361.Exact.FinalPackingReduced
import all Erdos361.Certificates.Row24UpperPacking.UpperJoin
import Erdos361.Certificates.Row24UpperPacking.UpperJoinData
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Reduction to numerical comparisons on the upper packing cells -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Row24 Certificates.Row24UpperPacking

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

/-- The chain for the chosen lower cell reaches the smaller of the two caps. -/
theorem final_packing_cell (haβ : a ≤ (24 * s - 7) / 33) (haMax : a ≤ 27 / 250)
    (habove : AboveX7 a s) : ∃ c ∈ cells, c.Contains a s := by
  obtain ⟨x, hx, hx₀, hx₁, hxa⟩ := habove
  rw [← upperJoins_source] at hx
  obtain ⟨⟨y, mode⟩, hmode, hy⟩ := List.mem_map.mp hx
  change y = x at hy
  subst y
  have hmem : (upperSlab x mode).region.Mem a s := by
    refine ⟨hx₀, hx₁, hxa.le, ?_⟩
    cases hb : mode.1
    · simpa [upperSlab, hb, Certificates.Row24Signed.Cell.upper,
        Certificates.Row24Signed.Line.val] using haMax
    · norm_num [upperSlab, hb, Certificates.Row24Signed.Cell.upper,
        Certificates.Row24Signed.Line.val]
      linarith
  obtain ⟨c, hc, hm⟩ :=
    Certificates.Row24Signed.Slab.coverCells (List.all_eq_true.mp upperJoins_ok _ hmode) hmem
  obtain ⟨cell, hcell, rfl⟩ := List.mem_map.mp hc
  exact ⟨cell, hcell, Cell.contains_of_signed hm⟩

/-- Any equality yields one of the six numerical branches with one of
three deficits and one of four upper arms. A restricted unit branch
retains its zero deficit and its original upper arm. -/
theorem final_packing_geometry (hP : StandingProfile U S P a) (hd : ∀ᶠ n in U, 420 ∣ n)
    (hs : 61 / 140 ≤ s) (hu : s < 4 / 9) (hb : a ≤ (24 * s - 7) / 33)
    (ht : a ≤ 27 / 250) (he : P s = (5 * s - 1) / 11) (hx : AboveX7 a s) :
    let p := P (s - 3 * a)
    let B := (5 * s - 1) / 11
    ∃ c ∈ cells, c.Contains a s ∧ ∃ b d f : ℝ,
      UpperPackingBranch s a B ((24 * s - 7) / 33) p
        (c.unitSurplus = true ∨ d = 0 ∧ f = a) (c.parity = false) b ∧
      FinalDeficit s a p d ∧ FinalArm s a p f ∧
      B ≤ 13 * p / 16 + 3 * (a + d) / 4 + 3 * f / 16 + packingTrimCost s a b := by
  obtain ⟨c, hc, hm⟩ := final_packing_cell hb ht hx
  obtain ⟨b, d, f, hbr, hd₁, hf, hscore⟩ :=
    final_packing_branches hP hd hs hu hb ht he hx hc hm
  have ha := final_packing_upper_scale hx
  obtain ⟨d', f', hd', hf', hdd, hff, hz⟩ :=
    final_packing_reduced (by linarith) (by linarith) (by linarith) hd₁ hf
  refine ⟨c, hc, hm, b, d', f', hbr.mapOptions ?_ id, hd', hf', ?_⟩
  · exact Or.imp_right fun h => hz h.1 h.2
  · linarith only [hscore, hdd, hff]

end Erdos361.Reciprocal
