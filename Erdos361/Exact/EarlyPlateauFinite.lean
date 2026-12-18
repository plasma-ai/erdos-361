module

public import Erdos361.Exact.EarlyPlateauData
import Erdos361.Exact.FirstPlateauFinite
import Erdos361.Exact.SevenLower
import Erdos361.Exact.SevenLowerHigh
import Erdos361.Exact.SevenUpper
import Erdos361.Exact.SevenUpperHigh
import Erdos361.Exact.OuterPairs

/-! # Comparing the first plateau with the order-seven endpoint -/

@[expose] public section

open Finset
open scoped Classical

namespace Erdos361.Reciprocal

/-- At the join, both constructions compete in each column. In the
reflected column the outer pairs force a competitive prefix. -/
theorem early_plateau_finite {s : ℝ} {n N : ℕ} (hd : 60 ∣ n) (hn : 10 ^ 12 ≤ n)
    (hl : n / 4 ≤ N) (hu : 10 * N ≤ 3 * n)
    (hc : ∀ A ⊆ Icc 1 N, Avoids A n → n / 20 ≤ A.card → EarlyPlateauDense s N n A) :
    intervalMaximumSize N n =
      (if s = 31 / 120 ∧ ¬ 7 ∣ n then max (n / 20 + 4) (sevenCount N n + 3)
       else n / 20 + 4) ∧
    intervalMaximumSize (n - N - 1) n =
      (if s = 31 / 120 ∧ ¬ 7 ∣ n then
        max (n / 2 - N + n / 20 + 1) (n / 2 - N + sevenCount N n + 1)
       else n / 2 - N + n / 20 + 1) := by
  have hlo : 20 * n ≤ 100 * N := by omega
  have hhi : 100 * N ≤ 31 * n := by omega
  by_cases hj : s = 31 / 120 ∧ ¬ 7 ∣ n
  · rw [ite_eq_left hj, ite_eq_left hj]
    obtain ⟨hlo4, hhi4⟩ := first_plateau_lower hd hn hl hu
    have hlo7 := seven_lower hd hj.2 hlo hhi (by omega)
    have hhi7 := seven_lower_high hd hj.2 hlo hhi (by omega)
    unfold sevenCount
    constructor
    · refine le_antisymm (intervalMaximumSize_le ?_) (max_le hlo4 hlo7)
      intro A hA ha
      by_contra! h
      obtain ⟨h4, h7⟩ := max_lt_iff.mp h
      rcases hc _ hA ha (by omega) with hh | ⟨_, hh⟩
      · exact h4.not_ge (first_plateau_low_upper hd hn hl hu hA ha hh)
      · have hclass := seven_bounds hj.2 hlo hhi hA ha (by omega) hh
        exact h7.not_ge (seven_upper hd hj.2 hlo hhi (by omega) hA ha hclass)
    · refine le_antisymm (intervalMaximumSize_le ?_) (max_le hhi4 hhi7)
      intro A hA ha
      by_contra! h
      obtain ⟨h4, h7⟩ := max_lt_iff.mp h
      have hp := outer_pairs (N := N) (by omega) hA ha
      have hav : Avoids (A ∩ Icc 1 N) n := fun B hB =>
        ha B (mem_powerset.mpr ((mem_powerset.mp hB).trans inter_subset_left))
      rcases hc _ inter_subset_right hav (by omega) with hh | ⟨_, hh⟩
      · apply h4.not_ge (first_plateau_high_upper hd hn hl hu hA ha ?_)
        exact (Nat.mul_le_mul_left _ (card_le_card
          (sdiff_subset_sdiff (Subset.refl _) inter_subset_left))).trans hh
      · have hclass := seven_bounds hj.2 hlo hhi inter_subset_right hav (by omega) hh
        exact h7.not_ge (seven_upper_high hd hj.2 hlo hhi (by omega) hA ha hclass)
  · rw [ite_eq_right hj, ite_eq_right hj]
    refine first_plateau_finite hd hn hl hu ?_
    intro A hA ha hs
    rcases hc _ hA ha hs with hh | ⟨he, hh⟩
    · exact hh
    · exfalso
      refine hj ⟨he, fun h7 => ?_⟩
      have h := seven_forbid hlo ha hh (empty_subset _) (by simp)
      exact h (by simp [dvd_mul_of_dvd_right h7])

end Erdos361.Reciprocal
