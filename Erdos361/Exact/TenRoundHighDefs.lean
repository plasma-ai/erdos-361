module

public import Erdos361.Exact.CriticalSeparation

/-!
# Bands at seven tenths for arbitrary residues modulo eleven

Write n = 10V = 11U + r and t = V - U. The prefix ends at 3V - 1.
Cut each band after its first t/2 sites, rounded down.
-/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

def tenRoundHighLo (A : Finset ℕ) (U t D j : ℕ) : Finset ℕ :=
  A ∩ Icc (j * U - D) (j * U + t / 2)

def tenRoundHighHi (A : Finset ℕ) (U V t D j : ℕ) : Finset ℕ :=
  A ∩ Ioc (j * U + t / 2) (j * V + D)

/-- Lower and upper counts relative to the unshifted bands. -/
def tenRoundHighA (A : Finset ℕ) (U t D j : ℕ) : ℤ :=
  ((tenRoundHighLo A U t D j).card : ℤ) - ↑(t / 2)

def tenRoundHighB (A : Finset ℕ) (U V t D j : ℕ) : ℤ :=
  ((tenRoundHighHi A U V t D j).card : ℤ) + ↑(t / 2) - ↑(j * t)

def tenRoundHighEmpty (A : Finset ℕ) (V l u : ℕ) : ℕ :=
  ((Icc l u).filter (fun y => y ∉ A ∧ 10 * V - y ∉ A)).card

def tenRoundHighG (A : Finset ℕ) (V D : ℕ) : ℕ :=
  (A ∩ Icc (3 * V) (3 * V + D)).card + tenRoundHighEmpty A V (3 * V) (3 * V + 10 * D)

def tenRoundHighSum (A : Finset ℕ) (V y : ℕ) : Prop :=
  ∃ S ⊆ A, (∀ x ∈ S, x ≤ 5 * V) ∧ (∑ x ∈ S, x) = y

end Erdos361.Reciprocal
