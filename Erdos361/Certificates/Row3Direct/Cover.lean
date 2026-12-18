module

public import Erdos361.Certificates.Row3Direct.Sound
import Erdos361.Certificates.Row3Direct.Blocks

/-!
# The direct class of the doubled pair of row 3

`directBound`: at the index `e = 9` with target `3`, every branch `(C, Π)` of the doubled pair of
row 3 on range D has objective at most `μ = 3/55`. The blocks of `Blocks` list every core of the
index with the dual certificates of all its branches, and `bound_of_blocks` applies them.
-/

@[expose] public section

namespace Erdos361.Certificates.Row3Direct

/-- **The direct class of the doubled pair of row 3.** At `e = 9` with target label `b = 3`, a
set `C ∋ 0` of four labels with `b ∉ C + C`, occupied nonzero labels `Π` outside `b - C` and least
heights `a₀ ≤ λ_r ≤ c` that satisfy the pure and mixed height conditions give objective at most
`μ = 3/55`, where `a₀ = 1099/20000`. This is the statement of `Erdos361.Row3.DoubledDirect`. -/
theorem directBound : ∀ (C L : Finset (ZMod 9)) (lam : ZMod 9 → ℚ),
    (0 : ZMod 9) ∈ C → 2 * C.card + 1 = 9 → (∀ c₁ ∈ C, ∀ c₂ ∈ C, c₁ + c₂ ≠ 3) →
    (0 : ZMod 9) ∉ L → (∀ r ∈ L, 3 - r ∉ C) →
    (∀ r ∈ L, 1099 / 20000 ≤ lam r ∧ lam r ≤ 67 / 220) →
    (∀ r ∈ L, ∀ h : ℕ, 1 ≤ h → h ≤ 9 → 3 - h * r ∈ C → 1 / 2 + 1099 / 20000 ≤ h * lam r) →
    (∀ r ∈ L, ∀ t ∈ L, r ≠ t → ∀ h k : ℕ, 1 ≤ h → 1 ≤ k → h + k ≤ 9 →
      3 - h * r - k * t ∈ C → 1 / 2 + 1099 / 20000 ≤ h * lam r + k * lam t) →
    (67 / 220 - 1099 / 20000 + ∑ r ∈ L, (67 / 220 - lam r)) / 9 ≤ 3 / 55 := by
  intro C L lam h0C hC hCC hL0 hLC hlam hpure hmixed
  -- `b ∉ C + C` and `Π ∩ (b - C) = ∅`, as disjointness from `b - C`.
  have hdC : Disjoint C (C.image fun c => 3 - c) :=
    Finset.disjoint_left.mpr fun x hx hx' => by
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hx'
      exact hCC c hc _ hx (add_sub_cancel _ _)
  have hdL : Disjoint L (C.image fun c => 3 - c) :=
    Finset.disjoint_left.mpr fun x hx hx' => by
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hx'
      exact hLC _ hx (by rwa [sub_sub_cancel])
  have := bound_of_blocks (e := 9) (bn := 3) (by decide) blocks9_cores blocks9_ok h0C hC hdC hdL
    hL0 hlam hpure hmixed
  exact_mod_cast this

end Erdos361.Certificates.Row3Direct
