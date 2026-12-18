module

public import Erdos361.Exact.IntervalLower
public import Erdos361.Exact.ResidueLower
public import Erdos361.LargeParameter

/-!
# Davis's two formulas at reciprocal cutoffs

For k ≥ 2 the two constructions give lower bounds. The size requirement
here suffices to fit the witnesses. The upper bounds have their own
eventual thresholds, which are not supplied by this argument.
-/

@[expose] public section

namespace Erdos361.Reciprocal

/-- Adding the target itself never increases the maximum. -/
theorem one_cutoff {n : ℕ} (hn : 0 < n) :
    strictMaximumSize 1 n = n / 2 ∧ maximumSize 1 n = n / 2 := by
  have h : maximumSize 1 n = n / 2 := by
    rw [maximumSize_eq_of_one_le le_rfl hn, one_mul, Nat.floor_natCast]
    omega
  refine ⟨?_, h⟩
  have hpair := maximumSize_eq_intervalMaximumSize 1 n
  simp only [Nat.cast_one, div_one, Nat.div_one] at hpair
  rw [strictMaximumSize_eq_intervalMaximumSize, Nat.div_one, ← h, hpair]
  apply le_antisymm
  · apply intervalMaximumSize_le
    intro A hA hav
    exact le_intervalMaximumSize (fun x hx => by
      obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp (hA hx)
      exact Finset.mem_Icc.mpr ⟨hl, by omega⟩) hav
  · apply intervalMaximumSize_le
    intro A hA hav
    have hmiss : n ∉ A := by
      intro hmem
      exact hav {n} (Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hmem)) (by simp)
    apply le_intervalMaximumSize _ hav
    intro x hx
    have hne : x ≠ n := fun hxn => hmiss (hxn ▸ hx)
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp (hA hx)
    exact Finset.mem_Icc.mpr ⟨hl, by omega⟩

/-- The proposed value, with E the strict or inclusive endpoint. When k is
below the least nondivisor, k divides n and the endpoint terms cancel. -/
noncomputable def davisValue (k n E : ℕ) : ℕ :=
  if k = 1 then n / 2
  else if leastNondivisor n ≤ k then E / leastNondivisor n + leastNondivisor n - 2
  else n / k - intervalFloor k n + k - 2

/-- A single sufficient threshold for both constructions at both endpoints. -/
theorem davis_lower {k n : ℕ} (hk : 0 < k)
    (hn : max (k * k * k + 1) (2 * k * (k + 1)) ≤ n) :
    davisValue k n ((n - 1) / k) ≤ strictMaximumSize k n ∧
    davisValue k n (n / k) ≤ maximumSize (1 / (k : ℚ)) n := by
  have hn0 : 0 < n := by omega
  by_cases hk1 : k = 1
  · subst k
    obtain ⟨hs, hi⟩ := one_cutoff hn0
    simp [davisValue, hs, hi]
  have hk2 : 2 ≤ k := by omega
  by_cases hq : leastNondivisor n ≤ k
  · have hle : leastNondivisor n * leastNondivisor n * k ≤ k * k * k :=
      Nat.mul_le_mul_right k (Nat.mul_le_mul hq hq)
    have lower (E : ℕ) (hE : k * k * k ≤ E) :
        davisValue k n (E / k) ≤ intervalMaximumSize (E / k) n := by
      rw [davisValue, ite_eq_right hk1, ite_eq_left hq]
      exact signed_residue_lower (two_le_leastNondivisor n) (leastNondivisor_not_dvd hn0)
        ((Nat.le_div_iff_mul_le hk).mpr (hle.trans hE))
    rw [strictMaximumSize_eq_intervalMaximumSize, maximumSize_eq_intervalMaximumSize]
    exact ⟨lower _ (by omega), lower _ (by omega)⟩
  · simp only [davisValue, ite_eq_right hk1, ite_eq_right hq]
    exact interval_lower_of_lt_leastNondivisor hk2 (by omega) (by omega)

end Erdos361.Reciprocal
