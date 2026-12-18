module

public import Erdos361.Exact.HalfExact
import Erdos361.Exact.BandCountLower
import Erdos361.Exact.BandCountPlateauLower
import Erdos361.Exact.BandHighLower
import Erdos361.Exact.OuterWitness
import Erdos361.Exact.ResidueLower

/-!
# Interval and order-eight witnesses between one sixth and one fifth

Both interval constructions are available throughout the band.
For the reflected plateau, trim the witness at the complementary
sixth by the difference between the two integer endpoints.
-/

@[expose] public section

namespace Erdos361.Reciprocal

/-- Reducing an integer cutoff by d removes at most d elements
from any avoiding set. -/
private theorem fifth_trim {M N n : ℕ} :
    intervalMaximumSize M n ≤ intervalMaximumSize N n + (M - N) := by
  apply intervalMaximumSize_le
  intro A hA ha
  have hlo : (A ∩ Finset.Icc 1 N).card ≤ intervalMaximumSize N n :=
    le_intervalMaximumSize Finset.inter_subset_right fun B hB =>
      ha B (Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hB).trans Finset.inter_subset_left))
  have hsub : A \ Finset.Icc 1 N ⊆ Finset.Ioc N M := by
    intro x hx
    obtain ⟨hxA, hxN⟩ := Finset.mem_sdiff.mp hx
    have := Finset.mem_Icc.mp (hA hxA)
    rw [Finset.mem_Icc] at hxN
    exact Finset.mem_Ioc.mpr ⟨by omega, this.2⟩
  have hhi := Finset.card_le_card hsub
  rw [Nat.card_Ioc] at hhi
  have := Finset.card_sdiff_add_card_inter A (Finset.Icc 1 N)
  omega

/-- Both plateau witnesses start from the order-six construction. -/
theorem fifth_plateau_lower {N n : ℕ} (hd : 420 ∣ n) (hn : 100000000 ≤ n)
    (hl : n / 6 ≤ N) (hu : 5 * N ≤ n) :
    n / 42 + 7 ≤ intervalMaximumSize N n ∧
    n / 2 - N + n / 42 + 1 ≤ intervalMaximumSize (n - N - 1) n := by
  have hlow := band_plateau_lower (k := 6) (u := n / 7) (n := n)
    (by decide) (by omega) (by omega) hl (by omega)
  have hhigh := band_high_lower (k := 6) (n := n) (N := n / 6) (u := n / 7) (h := n / 2)
    (by decide) (by omega) (by omega) (by omega) (by omega)
  have htrim := fifth_trim (n := n) (N := n - N - 1) (M := n - n / 6 - 1)
  omega

/-- At order five the square-root correction fits strictly below
the upper interval, even at the left edge of the band. -/
theorem fifth_active_lower {N n : ℕ} (hd : 420 ∣ n)
    (hl : n / 6 < N) (hu : 5 * N ≤ n) :
    N - n / 6 + 3 + triangularInverse (n - 5 * N + 9) ≤ intervalMaximumSize N n ∧
    n / 2 - n / 6 + 1 ≤ intervalMaximumSize (n - N - 1) n := by
  let L := triangularInverse (n - 5 * N + 9)
  have htri : L * (L + 1) / 2 ≤ n - 5 * N + 9 := (triangularInverse_spec _).1
  have hL : L ≤ n / 6 - 3 := by
    by_contra! h
    have := Nat.mul_le_mul_left L (show 4 ≤ L + 1 by omega)
    omega
  have hlow := band_lower (k := 5) (n := n) (u := n / 6) (by decide) (by omega)
    (by omega) hl.le hu hL (by omega)
  refine ⟨?_, band_high_lower (k := 5) (by decide) (by omega) (by omega) hl hu⟩
  change N - n / 6 + 3 + L ≤ _
  omega

/-- The signed residue witness and the complementary pairs give
the two order-eight counts whenever eight does not divide n. -/
theorem fifth_eight_lower {N n : ℕ} (h8 : ¬ 8 ∣ n) (hn : 100000000 ≤ n)
    (hl : n / 6 ≤ N) (hu : 5 * N ≤ n) :
    N / 8 + 6 ≤ intervalMaximumSize N n ∧
    n / 2 - N + N / 8 ≤ intervalMaximumSize (n - N - 1) n := by
  have hlow := signed_residue_lower (by decide : 2 ≤ 8) h8 (by omega : 8 * 8 ≤ N)
  exact ⟨by omega, outer_witness h8 (by omega)⟩

end Erdos361.Reciprocal
