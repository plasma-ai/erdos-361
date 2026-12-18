module

public import Erdos361.Certificates.Cert6C.Rows

/-! # Receiver rows of the row 6 pair cap

The saturated pair cap has cutoff `s = 37/84` and bound `3/28`. At order thirteen the receiver
rows use a half support `T` and a positive support `Q` normalized to the target `12`. At order
nine the target is `3`. The rows use the tails of the half support from `1/2`, the tail of label
zero from `1/3` and the deficit rows through label zero, for the shifted zero mass
`m 0 = μ 0 - (s - 1/3)`. -/

@[expose] public section

namespace Erdos361.Certificates.Row6PairCap

open Cert6C (complement)

/-- The order-thirteen receiver rows at the row 6 cutoff `37/84`. -/
structure ReceiverRows (e : ℕ) (T Q : List ℕ) (lo C : ℝ) (m : ℕ → ℝ) : Prop where
  nonneg : ∀ r, 0 ≤ m r
  cap : ∀ r, r ∈ 0 :: Q → m r ≤ 37 / 84 - lo
  tail : ∀ w : List ℕ, 1 ≤ w.length → w.length ≤ 8 → (∀ r ∈ w, r ∈ Q) →
    complement e w ∈ T → (w.map m).sum ≤ (w.length : ℝ) * (37 / 84) - 1 + C
  deficit : ∀ w : List ℕ, 1 ≤ w.length → w.length ≤ 8 → (∀ r ∈ w, r ∈ Q) →
    w.sum % e = e - 1 → m 0 + (w.map m).sum ≤ 37 / 84 +
      max 0 ((w.length : ℝ) * (37 / 84) - 1) + max 0 (C - 37 / 84)
  receiver : ∀ (r : ℕ) (w : List ℕ), 2 ≤ (r :: w).length → (r :: w).length ≤ 8 →
    (∀ t ∈ r :: w, t ∈ Q) → (r :: w).sum % e = e - 1 → r ∈ T →
    ((r :: w).map m).sum ≤ ((r :: w).length : ℝ) * (37 / 84) - 1 +
      max 0 (C - 37 / 84) + max 0 (1 - (((r :: w).length : ℝ) - 1) * (37 / 84) - lo)

/-- The complement of a word sum relative to the order-nine target `3`. -/
def nineComplement (w : List ℕ) : ℕ :=
  (3 + 9 - w.sum % 9) % 9

/-- The order-nine rows at the cutoff `37/84`, for the shifted zero mass. -/
structure NineRows (T Q : List ℕ) (m : ℕ → ℝ) : Prop where
  nonneg : ∀ r, 0 ≤ m r
  capZero : m 0 ≤ 1 / 3
  cap : ∀ r ∈ Q, m r ≤ 37 / 84
  tail : ∀ w : List ℕ, 1 ≤ w.length → w.length ≤ 8 → (∀ r ∈ w, r ∈ Q) →
    nineComplement w ∈ T → (w.map m).sum ≤ (w.length : ℝ) * (37 / 84) - 1 +
      (if nineComplement w = 0 then 1 / 3 else 1 / 2)
  deficit : ∀ w : List ℕ, 1 ≤ w.length → w.length ≤ 8 → (∀ r ∈ w, r ∈ Q) →
    nineComplement w = 0 → m 0 + (w.map m).sum ≤ 1 / 3 + max 0 ((w.length : ℝ) * (37 / 84) - 1)

end Erdos361.Certificates.Row6PairCap
