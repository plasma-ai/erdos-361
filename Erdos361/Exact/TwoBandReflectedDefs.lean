module

public import Erdos361.Exact.TenRoundHighDefs

/-!
# Complementary pairs above the two bands of order seven

Write n = 7V = 8U + 4r and t = V - U. Split each band at jU + ⌊t/2⌋.
Use margins D for the first two bands and 10D for the third.
-/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

def twoBandEmpty (A : Finset ℕ) (V l u : ℕ) : ℕ :=
  ((Icc l u).filter (fun y => y ∉ A ∧ 7 * V - y ∉ A)).card

/-- Selected sites beyond the prefix and empty pairs near the end of band two. -/
def twoBandG (A : Finset ℕ) (V N D : ℕ) : ℕ :=
  (A ∩ Icc (N + 1) (2 * V + D)).card + twoBandEmpty A V (N + 1) (2 * V + 10 * D)

/-- Empty pairs on the lower side of band three. -/
def twoBandH (A : Finset ℕ) (U V t D : ℕ) : ℕ :=
  twoBandEmpty A V (3 * U - 10 * D) (3 * U + t / 2)

/-- Empty pairs on the upper side of band three. -/
def twoBandK (A : Finset ℕ) (U V t D : ℕ) : ℕ :=
  twoBandEmpty A V (3 * U + t / 2 + 1) (3 * V + 10 * D)

/-- Omitting the midpoint costs one site. -/
def twoBandE (A : Finset ℕ) (V : ℕ) : ℕ :=
  if 7 * V / 2 ∈ A then 0 else 1

/-- Sums wholly below the midpoint cannot have their complements selected above it. -/
def twoBandSum (A : Finset ℕ) (V y : ℕ) : Prop :=
  ∃ S ⊆ A, (∀ x ∈ S, x ≤ 7 * V / 2) ∧ (∑ x ∈ S, x) = y

end Erdos361.Reciprocal
