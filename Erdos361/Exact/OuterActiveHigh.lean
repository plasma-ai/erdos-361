module

public import Erdos361.Exact.OuterActiveRoom
import Erdos361.Exact.OuterActiveHighSplit
import Erdos361.Exact.OuterActiveLow

/-! # Reflected upper bound for a dense terminal interval -/

@[expose] public section

namespace Erdos361.Reciprocal

/-- The prefix bound controls the number of empty complementary pairs
and allows the reflected count down to the lower end of the active interval. -/
theorem outer_active_right {k n N u L : ℕ} {A : Finset ℕ}
    (hk : 6 ≤ k) (hn : n = (k + 1) * u) (heven : n = 2 * (n / 2)) (hkN : k * N ≤ n)
    (hA : A ⊆ Finset.Icc 1 (n - N - 1)) (ha : Avoids A n)
    (hroom : OuterActiveRoom k n N u L (Finset.Ioc u N \ A).card) :
    A.card ≤ n / 2 - u + 1 := by
  apply outer_active_high_split (by omega) hn heven hkN hA ha rfl rfl hroom.hwide hroom.hgap
  let C := A ∩ Finset.Icc 1 N
  have hC : Avoids C n := fun D hD =>
    ha D (Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hD).trans Finset.inter_subset_left))
  have hholes : Finset.Ioc u N \ C = Finset.Ioc u N \ A := by
    have hsub : Finset.Ioc u N ⊆ Finset.Icc 1 N := by
      intro y hy
      obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hy
      exact Finset.mem_Icc.mpr ⟨by omega, hhi⟩
    unfold C
    rw [Finset.sdiff_inter_distrib_right, Finset.sdiff_eq_empty_iff_subset.mpr hsub,
      Finset.union_empty]
  have hc : OuterActiveRoom k n N u L (Finset.Ioc u N \ C).card := by
    rwa [hholes]
  exact outer_active_left hk hn hkN Finset.inter_subset_right hC hc

end Erdos361.Reciprocal
