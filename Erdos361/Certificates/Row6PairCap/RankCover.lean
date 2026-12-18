module

public import Erdos361.Certificates.Row6PairCap.BoundedSound
public import Erdos361.Certificates.Row6PairCap.LargeSound
import Erdos361.Certificates.Row6PairCap.BoundedData
import Erdos361.Certificates.Row6PairCap.LargeData
import Erdos361.Certificates.Row6PairCap.RanksK0
import Mathlib.Tactic.NormNum

/-!
# The row 6 rank tables

The two rank tables of the row 6 pair cap at the cutoff `37/84`, for the classes of least scale
`1/25` and tail height `149/320`, and of least scale `0` and tail height `37/84`: the rank
receiver at the bounded orders and the integral envelope at the large orders.
-/

@[expose] public section

open MeasureTheory Set

namespace Erdos361.Certificates.Row6PairCap

private theorem val_lo : (((⟨1, 24⟩ : NQ).val : ℚ) : ℝ) = 1 / 25 := by
  norm_num [NQ.val, NQ.den]

private theorem val_tail : (((⟨149, 319⟩ : NQ).val : ℚ) : ℝ) = 149 / 320 := by
  norm_num [NQ.val, NQ.den]

/-- Every bounded order outside the divisors of `4620` has a checked rank index. -/
theorem boundedIndexK25 {e : ℕ} (he₀ : 17 ≤ e) (he₁ : e ≤ 199) (hodd : Odd e)
    (hmiss : ¬ e ∣ 4620) : ∃ i : Index, i.e = e ∧ IndexValid (1 / 25) (149 / 320) i := by
  have he : e ∈ indices.map Index.e := indices_e ▸ mem_indexRange he₀ he₁ hodd hmiss
  obtain ⟨i, hi, he⟩ := List.mem_map.mp he
  have hvalid := indexOK_sound (List.all_eq_true.mp indices_ok _ hi)
  rw [val_lo, val_tail] at hvalid
  exact ⟨i, he, hvalid⟩

/-- The large-order integral envelope stays below `3/28` on the whole rank interval. -/
theorem largeEnvelopeK25 {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 5 / 18) :
    (37 / 84 - (1 / 25 : ℝ)) / 201 +
      (∫ t in (0 : ℝ)..z, (37 / 84 - classRankStep 105 201 399 40 (1 / 25) (1 - 149 / 320) t)) +
      (5 / 9 - 2 * z) * (37 / 84 - (1 - 149 / 320) / 2) ≤ 3 / 28 := by
  have h := bandsOK_sound rankBands_ok (by rw [val_lo]; norm_num) (by rw [val_tail]; norm_num)
    (by rw [val_tail]; norm_num) hz hz'
  rwa [val_lo, val_tail] at h

private theorem val_zero : (((⟨0, 0⟩ : NQ).val : ℚ) : ℝ) = 0 := by
  norm_num [NQ.val, NQ.den]

private theorem val_cutoff : (((⟨37, 83⟩ : NQ).val : ℚ) : ℝ) = 37 / 84 := by
  norm_num [NQ.val, NQ.den]

/-- Every bounded order outside the divisors of `4620` has a checked rank index at the class
`(0, 37/84)`. -/
theorem boundedIndexK0 {e : ℕ} (he₀ : 17 ≤ e) (he₁ : e ≤ 199) (hodd : Odd e)
    (hmiss : ¬ e ∣ 4620) : ∃ i : Index, i.e = e ∧ IndexValid 0 (37 / 84) i := by
  have he : e ∈ indices.map Index.e := indices_e ▸ mem_indexRange he₀ he₁ hodd hmiss
  obtain ⟨i, hi, he⟩ := List.mem_map.mp he
  have hvalid := indexOK_sound (List.all_eq_true.mp indicesK0_ok _ hi)
  rw [val_zero, val_cutoff] at hvalid
  exact ⟨i, he, hvalid⟩

/-- The large-order integral envelope at the class `(0, 37/84)` stays below `3/28` on the
whole rank interval. -/
theorem largeEnvelopeK0 {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 5 / 18) :
    (37 / 84 - (0 : ℝ)) / 201 +
      (∫ t in (0 : ℝ)..z, (37 / 84 - classRankStep 105 201 399 40 0 (1 - 37 / 84) t)) +
      (5 / 9 - 2 * z) * (37 / 84 - (1 - 37 / 84) / 2) ≤ 3 / 28 := by
  have h := bandsOK_sound rankBandsK0_ok (by rw [val_zero]; norm_num)
    (by rw [val_cutoff]; norm_num) (by rw [val_cutoff]; norm_num) hz hz'
  rwa [val_zero, val_cutoff] at h

end Erdos361.Certificates.Row6PairCap
