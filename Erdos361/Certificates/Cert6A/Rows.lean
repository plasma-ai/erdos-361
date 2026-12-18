module

public import Erdos361.Certificates.Kernel
public import Erdos361.Certificates.Dual

/-! # Rank rows of the prime ramp certificate -/

@[expose] public section

namespace Erdos361.Certificates.Cert6A

/-- A rank word or a comparison of two ranks, with zero-based indices. -/
inductive Row where
  | word (ranks : List ℕ)
  | order (lo hi : ℕ)

/-- The positive coefficients of a row. -/
def Row.pos : Row → List ℕ
  | .word ranks => ranks
  | .order _ hi => [hi]

/-- The negative coefficients of a row. -/
def Row.neg : Row → List ℕ
  | .word _ => []
  | .order lo _ => [lo]

/-- The constant in a lower rank inequality. -/
def Row.rhs : Row → ℕ
  | .word _ => 1
  | .order _ _ => 0

/-- The two families of rank rows on a monotone, nonnegative rank vector. -/
def RankRows (p J : ℕ) (v : ℕ → ℝ) : Prop :=
  (∀ j < J, 0 ≤ v j) ∧ (∀ i j, i ≤ j → j < J → v i ≤ v j) ∧
  ∀ rs : List ℕ, rs ≠ [] → (∀ j ∈ rs, j < J) →
    p - 1 ≤ (rs.map Nat.succ).sum → 1 ≤ (rs.map v).sum

end Erdos361.Certificates.Cert6A
