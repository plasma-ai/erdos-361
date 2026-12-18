module

public import Erdos361.Exact.FifthThirteenDefs
import Mathlib.Data.Finset.Max

/-!
# The first rank in a final segment

Each residue class can only move to the right if replaced by the
final segment of its progression with the same size.
-/

@[expose] public section

namespace Erdos361.Reciprocal

/-- Count the available sites in a progression beginning at x. -/
theorem fifth_thirteen_top {X : Finset ℕ} {M x : ℕ} (hx : x ∈ X)
    (hX : ∀ u ∈ X, x ≤ u ∧ u ≤ M ∧ u ≡ x [MOD 13]) :
    X.card ≤ (M - x) / 13 + 1 := by
  have hpos := hX x hx
  rw [← Finset.card_range ((M - x) / 13 + 1)]
  refine Finset.card_le_card_of_injOn (fun u => (u - x) / 13) ?_ ?_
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
theorem fifth_thirteen_rank {v M j : ℕ} {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 M)
    (hj : j * v ≤ M) (h : 0 < (fifthThirteenClass A v j).card) :
    ∃ x a : ℕ, x ∈ fifthThirteenClass A v j ∧
      (∀ y ∈ fifthThirteenClass A v j, x ≤ y ∧ y ≤ M ∧ y ≡ x [MOD 13]) ∧
      a + 13 * (fifthThirteenClass A v j).card = x + 13 * ((M - x) / 13 + 1) ∧ x ≤ a ∧
      (a : ℤ) = (j * v : ℕ) + 13 * (1 - fifthThirteenExcess A v M j) := by
  let X := fifthThirteenClass A v j
  let x := X.min' (Finset.card_pos.mp h)
  have hx : x ∈ X := X.min'_mem _
  have hmod := (Finset.mem_filter.mp hx).2
  have hX : ∀ y ∈ X, x ≤ y ∧ y ≤ M ∧ y ≡ x [MOD 13] := by
    intro y hy
    obtain ⟨hyA, hym⟩ := Finset.mem_filter.mp hy
    exact ⟨X.min'_le y hy, (Finset.mem_Icc.mp (hA hyA)).2, hym.trans hmod.symm⟩
  have htop := fifth_thirteen_top hx hX
  have hxM := (hX x hx).2.1
  let a := x + 13 * ((M - x) / 13 + 1) - 13 * X.card
  refine ⟨x, a, hx, hX, ?_, ?_, ?_⟩
  · change a + 13 * X.card = _
    unfold a
    omega
  · unfold a
    omega
  · change x ≡ j * v [MOD 13] at hmod
    unfold Nat.ModEq at hmod
    unfold fifthThirteenExcess
    change (a : ℤ) = (j * v : ℕ) + 13 * (1 - ((X.card : ℤ) - _))
    unfold a
    omega

end Erdos361.Reciprocal
