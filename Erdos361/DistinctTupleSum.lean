module

public import Erdos361.Definitions

public section

namespace Erdos361

/-- A tuple in an avoiding set that sums to the forbidden target must repeat
an entry. Otherwise its image would be a subset with the same sum. -/
theorem not_injective_of_avoids_of_sum_eq {ι : Type*} [Fintype ι]
    {A : Finset ℕ} {n : ℕ} {x : ι → ℕ} (hA : Avoids A n) (hx : ∀ i, x i ∈ A)
    (hsum : ∑ i, x i = n) : ¬ Function.Injective x := by
  classical
  intro hinj
  have hsub : Finset.univ.image x ⊆ A := by
    intro a ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    exact hx i
  apply hA (Finset.univ.image x) (Finset.mem_powerset.mpr hsub)
  rwa [Finset.sum_image hinj.injOn]

end Erdos361
