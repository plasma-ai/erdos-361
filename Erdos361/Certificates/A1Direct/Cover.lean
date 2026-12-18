module

public import Erdos361.Certificates.A1Direct.Sound
import Erdos361.Certificates.A1Direct.Blocks

/-!
# The direct classes of the doubled pair

`directBound`: at the index `e = 9` with target `3` and at `e = 13` with target `12`, every
branch `(C, Π)` of the doubled pair of anchor A1 has objective at most `μ = 3/55`. The blocks of
`Blocks` list every core of each index with the dual certificates of all its branches, and
`bound_of_blocks` applies them.
-/

@[expose] public section

namespace Erdos361.Certificates.A1Direct

/-- **The direct classes of the doubled pair.** At `e = 9` with target label `b = 3` and at
`e = 13` with `b = 12`, a set `C ∋ 0` of `(e - 1)/2` labels with `b ∉ C + C`, occupied nonzero
labels `Π` outside `b - C` and least heights `a₀ ≤ λ_r ≤ c` that satisfy the pure and mixed
height conditions give objective at most `μ = 3/55`. This is the statement of
`Erdos361.A1.DoubledDirect`. -/
theorem directBound : ∀ e ∈ ({9, 13} : Finset ℕ), ∀ (C L : Finset (ZMod e)) (lam : ZMod e → ℚ),
    (0 : ZMod e) ∈ C → 2 * C.card + 1 = e →
    (∀ c₁ ∈ C, ∀ c₂ ∈ C, c₁ + c₂ ≠ (if e = 9 then 3 else ((e - 1 : ℕ) : ZMod e))) →
    (0 : ZMod e) ∉ L → (∀ r ∈ L, (if e = 9 then 3 else ((e - 1 : ℕ) : ZMod e)) - r ∉ C) →
    (∀ r ∈ L, 327 / 5000 ≤ lam r ∧ lam r ≤ 67 / 220) →
    (∀ r ∈ L, ∀ h : ℕ, 1 ≤ h → h ≤ e → (if e = 9 then 3 else ((e - 1 : ℕ) : ZMod e)) - h * r ∈ C →
      1 / 2 + 327 / 5000 ≤ h * lam r) →
    (∀ r ∈ L, ∀ t ∈ L, r ≠ t → ∀ h k : ℕ, 1 ≤ h → 1 ≤ k → h + k ≤ 9 →
      (if e = 9 then 3 else ((e - 1 : ℕ) : ZMod e)) - h * r - k * t ∈ C →
      1 / 2 + 327 / 5000 ≤ h * lam r + k * lam t) →
    (67 / 220 - 327 / 5000 + ∑ r ∈ L, (67 / 220 - lam r)) / e ≤ 3 / 55 := by
  intro e he C L lam h0C hC hCC hL0 hLC hlam hpure hmixed
  -- `b ∉ C + C` and `Π ∩ (b - C) = ∅`, as disjointness from `b - C`.
  have hdC : Disjoint C (C.image fun c => (if e = 9 then 3 else ((e - 1 : ℕ) : ZMod e)) - c) :=
    Finset.disjoint_left.mpr fun x hx hx' => by
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hx'
      exact hCC c hc _ hx (add_sub_cancel _ _)
  have hdL : Disjoint L (C.image fun c => (if e = 9 then 3 else ((e - 1 : ℕ) : ZMod e)) - c) :=
    Finset.disjoint_left.mpr fun x hx hx' => by
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hx'
      exact hLC _ hx (by rwa [sub_sub_cancel])
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl
  · exact bound_of_blocks (bn := 3) (by decide) blocks9_cores blocks9_ok h0C hC hdC hdL hL0 hlam
      hpure hmixed
  · exact bound_of_blocks (bn := 12) (by decide) blocks13_cores blocks13_ok h0C hC hdC hdL hL0
      hlam hpure hmixed

end Erdos361.Certificates.A1Direct
