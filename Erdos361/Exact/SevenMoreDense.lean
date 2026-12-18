module

public import Erdos361.Exact.SevenMoreControl
import Erdos361.Exact.SevenMoreNear
import Erdos361.Exact.SevenNear

/-! # Transferring density of the prefix multiples to both endpoints -/

@[expose] public section

open Finset

namespace Erdos361.Reciprocal

/-- If the prefix multiples are dense, seven cannot divide n.
The first six near representatives in the prefix also control
all selected sites above the prefix. -/
theorem seven_more_dense {A C : Finset ℕ} {N M n : ℕ}
    (h6 : 6 ∣ n) (hl : 7 * n ≤ 20 * N) (hu : 100 * (N + 1) ≤ 49 * n)
    (hM : M = N ∨ M = n - N - 1) (hA : A ⊆ Icc 1 M) (ha : Avoids A n)
    (hC : C ⊆ Icc 1 N) (hCA : C ⊆ A) (hsize : sevenMoreCount N n ≤ C.card)
    (hholes : 1000000 * ((multiplesInInterval N 7 \ C).card + 100) ≤ n) :
    ¬ 7 ∣ n ∧ SevenMoreShape M n A := by
  have hav : Avoids C n := fun B hB =>
    ha B (mem_powerset.mpr ((mem_powerset.mp hB).trans hCA))
  have h7 : ¬ 7 ∣ n := by
    have hd := seven_forbid (by omega : 20 * n ≤ 100 * N) hav hholes
      (empty_subset _) (by rw [sum_empty]; omega)
    rw [sum_empty] at hd
    omega
  refine ⟨h7, seven_more_shape h6 h7 hl hu hM hA ha ?_ ?_⟩
  · apply (seven_more_near h6 h7 hl hu hC hav hsize hholes).trans
    apply card_le_card
    exact filter_subset_filter _ (filter_subset_filter _ hCA)
  · have := card_le_card (sdiff_subset_sdiff (Subset.refl (multiplesInInterval N 7)) hCA)
    omega

end Erdos361.Reciprocal
