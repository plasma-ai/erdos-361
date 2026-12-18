module

public import Erdos361.Reciprocal.Lower

/-!
# Finite alternatives for the critical reciprocal branch

The numerical bounds measure missing terms of the proposed model.
No restriction is placed on how many other terms the set contains.
-/

@[expose] public section

namespace Erdos361.Reciprocal

/-- Three sufficient alternatives at the inclusive cutoff N = n / k. -/
inductive CriticalShape (k N n : ℕ) (A : Finset ℕ) : Prop where
  | interval
      (hroom : let H := N - n / (k + 1) - (A ∩ Finset.Ioc (n / (k + 1)) N).card
               let B := k * (k * (H + k) + 2)
               n / (k + 1) + (k + 1) * B + k * H + k * (k + 1) / 2 ≤ N)
  | multiples
      (hsize : 100 * k * k ≤ N / (k + 1))
      (hholes : 100 * k * (multiplesInInterval N (k + 1) \ A).card ≤ N / (k + 1))
  | mixed
      (hk : 3 ≤ k)
      (hcop : Nat.Coprime n (k + 2))
      (hN : (k + 1) * (k + 2) ≤ N)
      (hholes : 4 * (k + 1) * (k + 2) *
        (2 * k * (2 * ((multiplesInInterval N (k + 2) \ A).card + 4 * k) + 3)) ≤ N)
      (hnear : let H := (((Finset.Ioc (n / (k + 1)) N).filter (fun x => (k + 2) ∣ x + n)) \ A).card
               8 * (k + 1) * (k + 1) * (k + 2) * (H + k + 2) ≤ N)

end Erdos361.Reciprocal
