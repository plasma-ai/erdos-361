module

public import Erdos361.Exact.TenLocal

/-!
# Bands and complementary pairs at seven tenths

The target is 110t and the prefix stops at 33t - 1. Split each
band at the point halfway through its first t sites.
-/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

def tenHighLo (A : Finset ℕ) (t D j : ℕ) : Finset ℕ :=
  A ∩ Icc (10 * j * t - D) (10 * j * t + t / 2)

def tenHighHi (A : Finset ℕ) (t D j : ℕ) : Finset ℕ :=
  A ∩ Ioc (10 * j * t + t / 2) (11 * j * t + D)

/-- Lower and upper counts relative to the unshifted bands. -/
def tenHighA (A : Finset ℕ) (t D j : ℕ) : ℤ :=
  ((tenHighLo A t D j).card : ℤ) - ↑(t / 2)

def tenHighB (A : Finset ℕ) (t D j : ℕ) : ℤ :=
  ((tenHighHi A t D j).card : ℤ) + ↑(t / 2) - ↑(j * t)

def tenHighEmpty (A : Finset ℕ) (t l u : ℕ) : ℕ :=
  ((Icc l u).filter (fun y => y ∉ A ∧ 110 * t - y ∉ A)).card

/-- Loss at the top of band three from selected terms beyond
the prefix and empty complementary pairs. -/
def tenHighG (A : Finset ℕ) (t D : ℕ) : ℕ :=
  (A ∩ Icc (33 * t) (33 * t + D)).card + tenHighEmpty A t (33 * t) (33 * t + 10 * D)

def tenHighSum (A : Finset ℕ) (t y : ℕ) : Prop :=
  ∃ S ⊆ A, (∀ x ∈ S, x ≤ 55 * t) ∧ (∑ x ∈ S, x) = y

end Erdos361.Reciprocal
