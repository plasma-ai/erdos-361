module

public import Erdos361.Exact.ElevenRampDefs
import Erdos361.Exact.ElevenRampEdge
import Mathlib.Tactic.Linarith

/-!
# The first rank in a final segment

Each residue class can only move to the right if replaced by the
final segment of its progression with the same size.
-/

@[expose] public section

namespace Erdos361.Reciprocal

/-- Count the available sites in a progression beginning at x. -/
theorem eleven_top {X : Finset ℕ} {M x : ℕ} (hx : x ∈ X)
    (hX : ∀ u ∈ X, x ≤ u ∧ u ≤ M ∧ u ≡ x [MOD 11]) :
    X.card ≤ (M - x) / 11 + 1 := by
  have hpos := hX x hx
  rw [← Finset.card_range ((M - x) / 11 + 1)]
  refine Finset.card_le_card_of_injOn (fun u => (u - x) / 11) ?_ ?_
  · intro u hu
    obtain ⟨hx, hM, _⟩ := hX u hu
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.sub_le_sub_right hM _)))
  · intro u hu y hy he
    obtain ⟨hu, _, hum⟩ := hX u hu
    obtain ⟨hy, _, hym⟩ := hX y hy
    dsimp at he
    unfold Nat.ModEq at hum hym
    omega

/-- The bound for the least term and the exact count of vacant sites
above it, written in terms of the excess of the whole class. -/
theorem eleven_rank {v M j : ℕ} {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 M)
    (hj : j * v ≤ M) (h : 0 < (elevenClass A v j).card) :
    ∃ x a : ℕ, x ∈ elevenClass A v j ∧
      (∀ y ∈ elevenClass A v j, x ≤ y ∧ y ≤ M ∧ y ≡ x [MOD 11]) ∧
      a + 11 * (elevenClass A v j).card = x + 11 * ((M - x) / 11 + 1) ∧ x ≤ a ∧
      (a : ℤ) = (j * v : ℕ) + 11 * (1 - elevenExcess A v M j) := by
  let X := elevenClass A v j
  let x := X.min' (Finset.card_pos.mp h)
  have hx : x ∈ X := X.min'_mem _
  have hmod := (Finset.mem_filter.mp hx).2
  have hX : ∀ y ∈ X, x ≤ y ∧ y ≤ M ∧ y ≡ x [MOD 11] := by
    intro y hy
    obtain ⟨hyA, hym⟩ := Finset.mem_filter.mp hy
    exact ⟨X.min'_le y hy, (Finset.mem_Icc.mp (hA hyA)).2, hym.trans hmod.symm⟩
  have htop := eleven_top hx hX
  have hxM := (hX x hx).2.1
  let a := x + 11 * ((M - x) / 11 + 1) - 11 * X.card
  refine ⟨x, a, hx, hX, ?_, ?_, ?_⟩
  · change a + 11 * X.card = _
    unfold a
    omega
  · unfold a
    omega
  · change x ≡ j * v [MOD 11] at hmod
    unfold Nat.ModEq at hmod
    unfold elevenExcess
    change (a : ℤ) = (j * v : ℕ) + 11 * (1 - ((X.card : ℤ) - _))
    unfold a
    omega

end Erdos361.Reciprocal
