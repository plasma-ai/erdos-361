module

public import Erdos361.Certificates.Cert6A.Cover
import Erdos361.Certificates.Cert6A.Sound
import Erdos361.Certificates.T4PrimeRanks.Data17
import Erdos361.Certificates.T4PrimeRanks.Data19
import Erdos361.Certificates.T4PrimeRanks.Data23
import Erdos361.Certificates.T4PrimeRanks.Data29
import Erdos361.Certificates.T4PrimeRanks.Data31
import Erdos361.Certificates.T4PrimeRanks.Data37
import Erdos361.Certificates.T4PrimeRanks.Data41
import Erdos361.Certificates.T4PrimeRanks.Data43
import Erdos361.Certificates.T4PrimeRanks.Data47
import Mathlib.Tactic.NormNum

/-! # Certified triangular rank bounds at the primes from seventeen to forty-seven -/

@[expose] public section

open scoped BigOperators

namespace Erdos361.Certificates.T4PrimeRanks

open Cert6A

/-- The kernel numeral for the rank bound has the specified rational value. -/
private theorem rankBound_val {p J : ℕ} (hp : 1 < p) :
    (rankBound p J).val = triangular p J := by
  have hden : 0 < 2 * (p - 1) := by omega
  rw [rankBound, Nat.mul_eq, Nat.mul_eq, NQ.val_ofFrac _ hden, triangular]
  push_cast [Nat.cast_sub (by omega : 1 ≤ p)]
  rfl

/-- A zipped row table with complete rank coverage supplies the triangular bound. -/
private theorem lower_of_table {p J : ℕ} {rows : List (List WeightedRow)} {v : ℕ → ℝ}
    (hp : 1 < p) (hJ : J < p) (hlen : rows.length = p)
    (hrows : ((List.range p).zip rows).all (fun (j, rs) => dualOK p j rs) = true)
    (hv : RankRows p J v) : (triangular p J : ℝ) ≤ ∑ j ∈ Finset.range J, v j := by
  have hmem : (J, rows[J]'(hlen ▸ hJ)) ∈ (List.range p).zip rows := by
    rw [List.mem_iff_getElem]
    refine ⟨J, by simp [hlen, hJ], ?_⟩
    simp
  simpa only [rankBound_val hp] using dualOK_sound (List.all_eq_true.mp hrows _ hmem) hv

/-- The primes from 17 to 47 with checked rank duals. -/
def primes : Finset ℕ := {17, 19, 23, 29, 31, 37, 41, 43, 47}

/-- All possible prefix ranks at the checked primes satisfy the triangular lower bound. -/
theorem primeRamp {p J : ℕ} (hp : p ∈ primes) (hJ : J < p) {v : ℕ → ℝ}
    (hv : RankRows p J v) : (triangular p J : ℝ) ≤ ∑ j ∈ Finset.range J, v j := by
  simp only [primes, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lower_of_table (by norm_num) hJ (by decide +kernel) rows17_ok hv
  · exact lower_of_table (by norm_num) hJ (by decide +kernel) rows19_ok hv
  · exact lower_of_table (by norm_num) hJ (by decide +kernel) rows23_ok hv
  · exact lower_of_table (by norm_num) hJ (by decide +kernel) rows29_ok hv
  · exact lower_of_table (by norm_num) hJ (by decide +kernel) rows31_ok hv
  · exact lower_of_table (by norm_num) hJ (by decide +kernel) rows37_ok hv
  · exact lower_of_table (by norm_num) hJ (by decide +kernel) rows41_ok hv
  · exact lower_of_table (by norm_num) hJ (by decide +kernel) rows43_ok hv
  · exact lower_of_table (by norm_num) hJ (by decide +kernel) rows47_ok hv

end Erdos361.Certificates.T4PrimeRanks
