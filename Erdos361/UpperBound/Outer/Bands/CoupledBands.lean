module

public import Erdos361.UpperBound.Outer.Bands.CoupledComplete
public import Erdos361.Certificates.BandsCoupled.Band10
public import Erdos361.Certificates.BandsCoupled.Band11
public import Erdos361.Certificates.BandsCoupled.Band12
public import Erdos361.Certificates.BandsCoupled.Band13
public import Erdos361.Certificates.BandsCoupled.Band14
public import Erdos361.Certificates.BandsCoupled.Band15
public import Erdos361.Certificates.BandsCoupled.Band16
public import Erdos361.Certificates.BandsCoupled.Band17
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-! # The coupled bands from 10 to 17

Each coupled band holds by its certificate: the modulus is the least common multiple of the
indices up to `k + 1`, the trim lies above the compression threshold at the join, and every
top alternative has a passing branch.
-/

@[expose] public section

namespace Erdos361

open Certificates Certificates.BandsCoupled

/-- A target divisible by every index up to `k + 1` is divisible by their least common
multiple. -/
theorem lcm_dvd_of_forall_dvd {m k : ℕ} (hm : (Finset.Icc 1 (k + 1)).lcm id = m) {n : ℕ}
    (h : ∀ i, 0 < i → i ≤ k + 1 → i ∣ n) : m ∣ n := by
  rw [← hm]
  refine Finset.lcm_dvd fun i hi => ?_
  rw [Finset.mem_Icc] at hi
  exact h i hi.1 hi.2

/-- The upper bound on band 10. -/
theorem semigroupUpperOnBand_ten : SemigroupUpperOnBand 10 :=
  semigroupUpperOnBand_of_coupled (by norm_num) (by norm_num) (by norm_num)
    (fun _ => lcm_dvd_of_forall_dvd (by decide +kernel))
    (by rw [real_eq]; norm_num [NQ.den, bandJoin, bandBaseline]) band10_branches

/-- The upper bound on band 11. -/
theorem semigroupUpperOnBand_eleven : SemigroupUpperOnBand 11 :=
  semigroupUpperOnBand_of_coupled (by norm_num) (by norm_num) (by norm_num)
    (fun _ => lcm_dvd_of_forall_dvd (by decide +kernel))
    (by rw [real_eq]; norm_num [NQ.den, bandJoin, bandBaseline]) band11_branches

/-- The upper bound on band 12. -/
theorem semigroupUpperOnBand_twelve : SemigroupUpperOnBand 12 :=
  semigroupUpperOnBand_of_coupled (by norm_num) (by norm_num) (by norm_num)
    (fun _ => lcm_dvd_of_forall_dvd (by decide +kernel))
    (by rw [real_eq]; norm_num [NQ.den, bandJoin, bandBaseline]) band12_branches

/-- The upper bound on band 13. -/
theorem semigroupUpperOnBand_thirteen : SemigroupUpperOnBand 13 :=
  semigroupUpperOnBand_of_coupled (by norm_num) (by norm_num) (by norm_num)
    (fun _ => lcm_dvd_of_forall_dvd (by decide +kernel))
    (by rw [real_eq]; norm_num [NQ.den, bandJoin, bandBaseline]) band13_branches

/-- The upper bound on band 14. -/
theorem semigroupUpperOnBand_fourteen : SemigroupUpperOnBand 14 :=
  semigroupUpperOnBand_of_coupled (by norm_num) (by norm_num) (by norm_num)
    (fun _ => lcm_dvd_of_forall_dvd (by decide +kernel))
    (by rw [real_eq]; norm_num [NQ.den, bandJoin, bandBaseline]) band14_branches

/-- The upper bound on band 15. -/
theorem semigroupUpperOnBand_fifteen : SemigroupUpperOnBand 15 :=
  semigroupUpperOnBand_of_coupled (by norm_num) (by norm_num) (by norm_num)
    (fun _ => lcm_dvd_of_forall_dvd (by decide +kernel))
    (by rw [real_eq]; norm_num [NQ.den, bandJoin, bandBaseline]) band15_branches

/-- The upper bound on band 16. -/
theorem semigroupUpperOnBand_sixteen : SemigroupUpperOnBand 16 :=
  semigroupUpperOnBand_of_coupled (by norm_num) (by norm_num) (by norm_num)
    (fun _ => lcm_dvd_of_forall_dvd (by decide +kernel))
    (by rw [real_eq]; norm_num [NQ.den, bandJoin, bandBaseline]) band16_branches

/-- The upper bound on band 17. -/
theorem semigroupUpperOnBand_seventeen : SemigroupUpperOnBand 17 :=
  semigroupUpperOnBand_of_coupled (by norm_num) (by norm_num) (by norm_num)
    (fun _ => lcm_dvd_of_forall_dvd (by decide +kernel))
    (by rw [real_eq]; norm_num [NQ.den, bandJoin, bandBaseline]) band17_branches

/-- The upper bound on every coupled band. -/
theorem semigroupUpperOnBand_of_coupledBands {k : ℕ} (hk : 10 ≤ k) (hk' : k ≤ 17) :
    SemigroupUpperOnBand k := by
  interval_cases k
  · exact semigroupUpperOnBand_ten
  · exact semigroupUpperOnBand_eleven
  · exact semigroupUpperOnBand_twelve
  · exact semigroupUpperOnBand_thirteen
  · exact semigroupUpperOnBand_fourteen
  · exact semigroupUpperOnBand_fifteen
  · exact semigroupUpperOnBand_sixteen
  · exact semigroupUpperOnBand_seventeen

end Erdos361
