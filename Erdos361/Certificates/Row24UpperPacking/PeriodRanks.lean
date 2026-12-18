module

public import Erdos361.Certificates.Row24CapRanks.Sound
import Erdos361.Certificates.Cert6D.BoundedData
import Erdos361.Certificates.Cert6D.BoundedSound
import Erdos361.Certificates.Cert6D.LargeData
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Rank bounds for actual periods on the Row 24 upper ramp -/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators

namespace Erdos361.Certificates.Row24UpperPacking

open Cert6D Row24CapRanks

private def periodIndices : List Index :=
  [⟨9, 5, [5, 3, 2, 2]⟩, ⟨11, 6, [6, 3, 2, 2, 2]⟩, ⟨13, 7, [7, 4, 3, 2, 2, 2]⟩] ++ indices

private theorem periodIndices_left :
    periodIndices.all (indexOKAt ⟨61, 139⟩ ⟨3, 27⟩ ⟨2, 20⟩ ⟨17, 41⟩) = true := by
  decide +kernel

private theorem periodIndices_right :
    periodIndices.all (indexOKAt ⟨4, 8⟩ ⟨1, 8⟩ ⟨2, 20⟩ ⟨17, 41⟩) = true := by
  decide +kernel

private theorem periodBands_left :
    bandsOK ⟨61, 139⟩ ⟨3, 27⟩ ⟨2, 20⟩ ⟨17, 41⟩ (NQ.ofNat 0) (NQ.ofNat 0) rankBands = true := by
  decide +kernel

private theorem periodBands_right :
    bandsOK ⟨4, 8⟩ ⟨1, 8⟩ ⟨2, 20⟩ ⟨17, 41⟩ (NQ.ofNat 0) (NQ.ofNat 0) rankBands = true := by
  decide +kernel

/-- The bounded rank envelope at floor `2/21` and tail ceiling `17/42`. -/
theorem periodBoundedRanks {e : ℕ} (he₀ : 9 ≤ e) (he₁ : e ≤ 199) (hodd : Odd e)
    (hmiss : ¬ e ∣ 105) {s : ℝ} (hs₀ : 61 / 140 ≤ s) (hs₁ : s ≤ 4 / 9) :
    ∃ i : Index, i.e = e ∧ rankCount i.e + 1 ≤ i.q0 ∧
      (∀ j ∈ Finset.Icc 1 (rankCount i.e), 0 < i.arity j →
        ClassRepeatRankOK 105 i.e j (i.arity j)) ∧
      ClassPairedRanksOK 105 i.e (rankCount i.e) i.q0 ∧
      ∀ ν ≤ rankCount i.e, s - 2 / 21 + (∑ j ∈ Finset.Icc 1 (unpairedRankCount ν i.q0),
        (s - max (2 / 21) ((1 - 17 / 42) / (i.arity j : ℝ)))) +
        ((ν - unpairedRankCount ν i.q0 : ℕ) : ℝ) * (s - max (2 / 21) ((1 - 17 / 42) / 2)) ≤
          (i.e : ℝ) * ((5 * s - 1) / 11) := by
  have hmem : e ∈ periodIndices.map Index.e := by
    by_cases h : 17 ≤ e
    · unfold periodIndices
      rw [List.map_append]
      exact List.mem_append_right _ (indices_e ▸ mem_indexRange h he₁ hodd hmiss)
    · have hlt := Nat.lt_of_not_ge h
      interval_cases e <;> first
        | (norm_num [Nat.odd_iff] at hodd; done)
        | exact (hmiss (by decide)).elim
        | decide
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hmem
  obtain ⟨hq, hrepeat, hpair, hleft⟩ := indexOKAt_sound (List.all_eq_true.mp periodIndices_left i hi)
  obtain ⟨_, _, _, hright⟩ := indexOKAt_sound (List.all_eq_true.mp periodIndices_right i hi)
  refine ⟨i, rfl, hq, hrepeat, hpair, fun ν hν => ?_⟩
  have e₀ := hleft ν hν
  have e₁ := hright ν hν
  have hlo : (((⟨2, 20⟩ : NQ).val : ℚ) : ℝ) = 2 / 21 := by norm_num [NQ.val, NQ.den]
  have hC : (((⟨17, 41⟩ : NQ).val : ℚ) : ℝ) = 17 / 42 := by norm_num [NQ.val, NQ.den]
  rw [hlo, hC] at e₀ e₁
  norm_num [NQ.val, NQ.den] at e₀ e₁
  rw [max_eq_right (show (2 / 21 : ℝ) ≤ (1 - 17 / 42) / 2 by norm_num)]
  norm_num only [show (1 : ℝ) - 17 / 42 = 25 / 42 by norm_num]
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Nat.card_Icc,
    Nat.add_sub_cancel] at e₀ e₁ ⊢
  linarith [mul_nonneg (sub_nonneg.mpr e₀) (sub_nonneg.mpr hs₁),
    mul_nonneg (sub_nonneg.mpr e₁) (sub_nonneg.mpr hs₀)]

/-- The integral envelope on the ramp, from the checks at its two ends. -/
private theorem integral_le {lo C : NQ} {s a₀ c : ℝ} (hlo : (lo.val : ℝ) = a₀)
    (hC : (C.val : ℝ) = c) (hs₀ : 61 / 140 ≤ s) (hs₁ : s ≤ 4 / 9) (ha₀ : a₀ ≤ 61 / 140)
    (hc : c ≤ 1) (hp : (1 - c) / 2 ≤ 61 / 140)
    (h₀ : bandsOK ⟨61, 139⟩ ⟨3, 27⟩ lo C (NQ.ofNat 0) (NQ.ofNat 0) rankBands = true)
    (h₁ : bandsOK ⟨4, 8⟩ ⟨1, 8⟩ lo C (NQ.ofNat 0) (NQ.ofNat 0) rankBands = true)
    {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 5 / 18) :
    (s - a₀) / 201 + (∫ x in (0 : ℝ)..z, (s - classRankStep 105 201 399 40 a₀ (1 - c) x)) +
      (5 / 9 - 2 * z) * (s - (1 - c) / 2) ≤ (5 * s - 1) / 11 := by
  have hv₀ : (((⟨61, 139⟩ : NQ).val : ℚ) : ℝ) = 61 / 140 := by norm_num [NQ.val, NQ.den]
  have hv₁ : (((⟨4, 8⟩ : NQ).val : ℚ) : ℝ) = 4 / 9 := by norm_num [NQ.val, NQ.den]
  have ht₀ : (((⟨3, 27⟩ : NQ).val : ℚ) : ℝ) = 3 / 28 := by norm_num [NQ.val, NQ.den]
  have ht₁ : (((⟨1, 8⟩ : NQ).val : ℚ) : ℝ) = 1 / 9 := by norm_num [NQ.val, NQ.den]
  have e₀ := bandsOK_sound h₀ (by rw [hv₀, hlo]; exact ha₀) (by rw [hC]; exact hc)
    (by rw [hv₀, hC]; exact hp) hz hz'
  have e₁ := bandsOK_sound h₁ (by rw [hv₁, hlo]; linarith) (by rw [hC]; exact hc)
    (by rw [hv₁, hC]; linarith) hz hz'
  rw [hv₀, ht₀, hlo, hC] at e₀
  rw [hv₁, ht₁, hlo, hC] at e₁
  have hG : IntervalIntegrable (classRankStep 105 201 399 40 a₀ (1 - c)) volume 0 z :=
    (classRankStep_monotone 105 201 399 40 a₀ (1 - c)).intervalIntegrable
  rw [intervalIntegral.integral_sub intervalIntegrable_const hG, intervalIntegral.integral_const,
    smul_eq_mul] at e₀ e₁ ⊢
  linarith [mul_nonneg (sub_nonneg.mpr e₀) (sub_nonneg.mpr hs₁),
    mul_nonneg (sub_nonneg.mpr e₁) (sub_nonneg.mpr hs₀)]

/-- The large rank envelope at the actual-period floor and tail ceiling. -/
theorem periodLargeRanks {s : ℝ} (hs₀ : 61 / 140 ≤ s) (hs₁ : s ≤ 4 / 9) :
    ∀ z ∈ Icc (0 : ℝ) (5 / 18), (s - 2 / 21) / 201 +
      (∫ x in (0 : ℝ)..z, (s - classRankStep 105 201 399 40 (2 / 21) (1 - 17 / 42) x)) +
      (5 / 9 - 2 * z) * (s - (1 - 17 / 42) / 2) ≤ (5 * s - 1) / 11 := by
  intro z hz
  exact integral_le (lo := ⟨2, 20⟩) (C := ⟨17, 41⟩) (by norm_num [NQ.val, NQ.den])
    (by norm_num [NQ.val, NQ.den]) hs₀ hs₁ (by norm_num) (by norm_num) (by norm_num)
    periodBands_left periodBands_right hz.1 hz.2

end Erdos361.Certificates.Row24UpperPacking
