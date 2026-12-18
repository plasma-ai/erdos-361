module

public import Erdos361.Certificates.LowBandsDense.Band5Aperiodic
public import Erdos361.UpperBound.Outer.LowBands.Band5CoarseRows
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Size and coarse strip bounds in the preliminary Band 5 scan -/

@[expose] public section

namespace Erdos361

open Certificates.Band5Onset
open Certificates.LowBandsDense.Kernel Certificates.LowBandsDense.Band5ShiftedScan

/-- The physical onset rows supply the size and coarse bounds of the preliminary scan.
The other two fields use the individual and paired word comparisons of that scan. -/
theorem band5_preliminaryCaps_of_individual_and_pair {d b r : ℕ} {E : List ℕ}
    {a : ℝ} {m z : ℕ → ℝ} (hE : (0 :: E).Nodup)
    (hphys : Certificates.Band5Onset.Physical d b r (0 :: E) a m z)
    (hsingle : ∀ i ∈ 0 :: E, (massScale : ℝ) * m i ≤ individualUpper d b r (reach d E 1) (reach d E 3) i)
    (hpair : ∀ i ∈ 0 :: E, ∀ j ∈ 0 :: E, i ≠ j → (massScale : ℝ) * m i + (massScale : ℝ) * m j ≤
      pairUpper d b r (reach d E 1) (reach d E 3) i j
        (individualUpper d b r (reach d E 1) (reach d E 3) i)
        (individualUpper d b r (reach d E 1) (reach d E 3) j)) :
    PreliminaryCaps d b r E (fun i => (massScale : ℝ) * m i) := by
  refine ⟨?_, hsingle, hpair, ?_⟩
  · intro i hi
    have hbox := hphys.box i hi
    have hz := hphys.scale_nonneg.trans (hphys.onset i hi)
    norm_num [massScale, units, u] at hbox ⊢
    linarith
  intro e he he' hed hbd
  have he2 : 2 ≤ e := by
    by_contra! h
    have he1 : e = 1 := by omega
    subst e
    exact hbd (Nat.mod_one b)
  have hdiv := Nat.dvd_of_mod_eq_zero hed
  apply band5_coarseUpper_sound he hE hsingle
  intro q hq
  rw [List.sum_map_mul_left]
  split
  · have hsum := hphys.coarse e q he2 he' hdiv hbd hq
    have hbound := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ massScale)
    have htrim : (massScale : ℝ) * (u / 2 - a / 4) ≤ (units / 2 : ℕ) := by
      norm_num [massScale, units, u]
      linarith [hphys.scale_nonneg]
    rw [Nat.cast_mul]
    nlinarith [mul_le_mul_of_nonneg_left htrim (Nat.cast_nonneg (α := ℝ) (d / e))]
  · rename_i hno
    have habs : ∀ i ∈ 0 :: E, i % e ≠ (2 * q) % e := by
      intro i hi hh
      apply hno
      exact List.any_eq_true.mpr ⟨i, hi, beq_iff_eq.mpr hh⟩
    have hsum := hphys.coarseAbsent e q he2 he' hdiv hbd hq habs
    have hbound := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ massScale)
    have htrim : (massScale : ℝ) * (u / 4 + a / 4) ≤ (13 * units / 32 : ℕ) := by
      norm_num [massScale, units, u]
      linarith [hphys.scale_le]
    rw [Nat.cast_mul]
    nlinarith [mul_le_mul_of_nonneg_left htrim (Nat.cast_nonneg (α := ℝ) (d / e))]

end Erdos361
