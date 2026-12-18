module

public import Erdos361.Definitions

public section

namespace Erdos361

/-- Pairing `x` with `n - x` below `n` bounds the size of an avoiding set.
The middle element of an even target occupies a single slot. -/
theorem avoiding_card_le_pair_bound {n m : ℕ} {A : Finset ℕ}
    (hn : 0 < n) (hnm : n ≤ m) (hA : A ⊆ Finset.Icc 1 m) (havoid : Avoids A n) :
    A.card ≤ m - (n + 1) / 2 := by
  have hnA : n ∉ A := by
    intro h
    have hsub : {n} ⊆ A := Finset.singleton_subset_iff.mpr h
    simpa using havoid {n} (Finset.mem_powerset.mpr hsub)
  have hpair {x y : ℕ} (hx : x ∈ A) (hy : y ∈ A) (hxy : x ≠ y) : x + y ≠ n := by
    have hsub : {x, y} ⊆ A := Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy)
    simpa [hxy] using havoid {x, y} (Finset.mem_powerset.mpr hsub)
  let slot (x : ℕ) := if x < n then min x (n - x) else x - (n + 1) / 2
  have hmaps : Set.MapsTo slot A (Finset.Icc 1 (m - (n + 1) / 2)) := by
    intro x hx
    have hx' := Finset.mem_Icc.mp (hA hx)
    have hxn : x ≠ n := fun heq => hnA (heq ▸ hx)
    change slot x ∈ Finset.Icc _ _
    rw [Finset.mem_Icc]
    dsimp [slot]
    split <;> omega
  have hinj : (A : Set ℕ).InjOn slot := by
    intro x hx y hy heq
    by_contra hne
    have hsum := hpair hx hy hne
    have hxn : x ≠ n := fun h => hnA (h ▸ hx)
    have hyn : y ≠ n := fun h => hnA (h ▸ hy)
    dsimp [slot] at heq
    split at heq <;> split at heq <;> omega
  simpa [Nat.card_Icc] using Finset.card_le_card_of_injOn slot hmaps hinj

end Erdos361
