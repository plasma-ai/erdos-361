module

public import Erdos361.Certificates.A10.P7Ranks.Sound
import Erdos361.Certificates.A10.P7Ranks.Data

/-! # The finite-order P7 rank cap -/

@[expose] public section

open scoped BigOperators

namespace Erdos361.Certificates.A10.P7Ranks

/-- The checked repeat-width cap holds for every odd quotient from seven through 69
that can omit a multiple of sixty. -/
theorem finite_bound {e m : ℕ} {z : ℕ → ℝ} (he : 7 ≤ e) (he' : e ≤ 69) (hodd : Odd e)
    (hno : ¬ e ∣ 60) (hRows : RankRows e m z) :
    (3 / 10 : ℝ) - 17 / 200 + (∑ j ∈ Finset.Icc 1 m, (3 / 10 - z j)) ≤ e * (293 / 5400) := by
  let i := (e - 7) / 2
  have hie : 7 + 2 * i = e := by obtain ⟨q, hq⟩ := hodd; dsimp [i]; omega
  have himem : i ∈ List.range 32 := List.mem_range.mpr (by omega)
  have hcell := List.all_eq_true.mp maxRanks_ok i himem
  change (Nat.beq (Nat.mod 60 (7 + 2 * i)) 0 || orderOK (7 + 2 * i) (maxRanks[i]?.getD 0)) = true at hcell
  rw [hie] at hcell
  apply orderOK_sound (by omega) hRows (M := maxRanks[i]?.getD 0)
  rcases Bool.or_eq_true_iff.mp hcell with hbad | hok
  · exact (hno (Nat.dvd_iff_mod_eq_zero.mpr (Nat.beq_eq.mp hbad))).elim
  · exact hok

end Erdos361.Certificates.A10.P7Ranks
