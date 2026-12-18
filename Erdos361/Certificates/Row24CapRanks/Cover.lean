module

public import Erdos361.Certificates.Cert6D.Bounded
public import Erdos361.UpperBound.General.RankBreakpoints
public import Erdos361.UpperBound.General.RankChoices
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Erdos361.Certificates.Cert6D.BoundedData
import Erdos361.Certificates.Cert6D.BoundedSound
import Erdos361.Certificates.Cert6D.LargeData
import Erdos361.Certificates.Row24CapRanks.DataA0
import Erdos361.Certificates.Row24CapRanks.DataA1
import Erdos361.Certificates.Row24CapRanks.DataB0
import Erdos361.Certificates.Row24CapRanks.DataB1
import Erdos361.Certificates.Row24CapRanks.DataC0
import Erdos361.Certificates.Row24CapRanks.DataC1
import Erdos361.Certificates.Row24CapRanks.Sound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The rank orders of the row 24 pair cap

On the ramp `61/140 ≤ s ≤ 4/9` and at each of the three cells `(c, a₀)` of tail ceiling and least
scale, `boundedRanks_bound` gives every odd order `17 ≤ e ≤ 199` outside the divisors of `105` a
rank witness from `Cert6D` whose envelope is at most `e (5s - 1)/11`, and
`largeRanks_bound` bounds the integral envelope of the orders `e ≥ 201` by `(5s - 1)/11`. Both
envelopes are affine in `s`, so the checks at the two ends cover the ramp.
-/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators

namespace Erdos361.Certificates.Row24CapRanks

open Cert6D

/-- The bounded-order envelope on the ramp, from the checks at its two ends. -/
private theorem envelope_le {i : Index} {lo C : NQ} {s a₀ c : ℝ} (hlo : (lo.val : ℝ) = a₀)
    (hC : (C.val : ℝ) = c) (hs₀ : 61 / 140 ≤ s) (hs₁ : s ≤ 4 / 9)
    (h₀ : rankOK ⟨61, 139⟩ ⟨3, 27⟩ lo C i = true) (h₁ : rankOK ⟨4, 8⟩ ⟨1, 8⟩ lo C i = true)
    {ν : ℕ} (hν : ν ≤ rankCount i.e) :
    s - a₀ + (∑ j ∈ Finset.Icc 1 (unpairedRankCount ν i.q0),
      (s - max a₀ ((1 - c) / (i.arity j : ℝ)))) +
      ((ν - unpairedRankCount ν i.q0 : ℕ) : ℝ) * (s - max a₀ ((1 - c) / 2)) ≤
        (i.e : ℝ) * ((5 * s - 1) / 11) := by
  have e₀ := rankOK_sound h₀ hν
  have e₁ := rankOK_sound h₁ hν
  rw [hlo, hC] at e₀ e₁
  norm_num [NQ.val, NQ.den] at e₀ e₁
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

/-- **The bounded rank orders of the row 24 pair cap.** On the ramp and at each cell, every odd
order `17 ≤ e ≤ 199` outside the divisors of `105` has a rank witness with the repeat and pair
conditions whose envelope is at most `e (5s - 1)/11` at every prefix size. -/
theorem boundedRanks_bound {e : ℕ} (he₀ : 17 ≤ e) (he₁ : e ≤ 199) (hodd : Odd e)
    (hmiss : ¬ e ∣ 105) {s c a₀ : ℝ} (hs₀ : 61 / 140 ≤ s) (hs₁ : s ≤ 4 / 9)
    (hcell : c = 23 / 50 ∧ a₀ = 1 / 400 ∨ c = 7 / 15 ∧ a₀ = 3 / 400 ∨
      c = 47 / 100 ∧ a₀ = 9 / 500) :
    ∃ i : Index, i.e = e ∧ rankCount i.e + 1 ≤ i.q0 ∧
      (∀ j ∈ Finset.Icc 1 (rankCount i.e), 0 < i.arity j →
        ClassRepeatRankOK 105 i.e j (i.arity j)) ∧
      ClassPairedRanksOK 105 i.e (rankCount i.e) i.q0 ∧
      ∀ ν ≤ rankCount i.e, s - a₀ + (∑ j ∈ Finset.Icc 1 (unpairedRankCount ν i.q0),
        (s - max a₀ ((1 - c) / (i.arity j : ℝ)))) +
        ((ν - unpairedRankCount ν i.q0 : ℕ) : ℝ) * (s - max a₀ ((1 - c) / 2)) ≤
          (i.e : ℝ) * ((5 * s - 1) / 11) := by
  have hmem : e ∈ indices.map Index.e := indices_e ▸ mem_indexRange he₀ he₁ hodd hmiss
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hmem
  have hv := indexOK_sound (List.all_eq_true.mp indices_ok_k1 i hi)
  refine ⟨i, rfl, hv.pairLower, hv.repeatOK, hv.pairOK, fun ν hν => ?_⟩
  rcases hcell with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact envelope_le (lo := ⟨1, 399⟩) (C := ⟨23, 49⟩) (by norm_num [NQ.val, NQ.den])
      (by norm_num [NQ.val, NQ.den]) hs₀ hs₁ (List.all_eq_true.mp indicesA0_ok i hi)
      (List.all_eq_true.mp indicesA1_ok i hi) hν
  · exact envelope_le (lo := ⟨3, 399⟩) (C := ⟨7, 14⟩) (by norm_num [NQ.val, NQ.den])
      (by norm_num [NQ.val, NQ.den]) hs₀ hs₁ (List.all_eq_true.mp indicesB0_ok i hi)
      (List.all_eq_true.mp indicesB1_ok i hi) hν
  · exact envelope_le (lo := ⟨9, 499⟩) (C := ⟨47, 99⟩) (by norm_num [NQ.val, NQ.den])
      (by norm_num [NQ.val, NQ.den]) hs₀ hs₁ (List.all_eq_true.mp indicesC0_ok i hi)
      (List.all_eq_true.mp indicesC1_ok i hi) hν

/-- **The large rank orders of the row 24 pair cap.** On the ramp and at each cell, the integral
envelope of the orders `e ≥ 201` is at most `(5s - 1)/11` on the whole normalized rank interval. -/
theorem largeRanks_bound {s c a₀ : ℝ} (hs₀ : 61 / 140 ≤ s) (hs₁ : s ≤ 4 / 9)
    (hcell : c = 23 / 50 ∧ a₀ = 1 / 400 ∨ c = 7 / 15 ∧ a₀ = 3 / 400 ∨
      c = 47 / 100 ∧ a₀ = 9 / 500) :
    ∀ z ∈ Icc (0 : ℝ) (5 / 18), (s - a₀) / 201 +
      (∫ x in (0 : ℝ)..z, (s - classRankStep 105 201 399 40 a₀ (1 - c) x)) +
      (5 / 9 - 2 * z) * (s - (1 - c) / 2) ≤ (5 * s - 1) / 11 := by
  intro z hz
  rcases hcell with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact integral_le (lo := ⟨1, 399⟩) (C := ⟨23, 49⟩) (by norm_num [NQ.val, NQ.den])
      (by norm_num [NQ.val, NQ.den]) hs₀ hs₁ (by norm_num) (by norm_num) (by norm_num)
      bandsA0_ok bandsA1_ok hz.1 hz.2
  · exact integral_le (lo := ⟨3, 399⟩) (C := ⟨7, 14⟩) (by norm_num [NQ.val, NQ.den])
      (by norm_num [NQ.val, NQ.den]) hs₀ hs₁ (by norm_num) (by norm_num) (by norm_num)
      bandsB0_ok bandsB1_ok hz.1 hz.2
  · exact integral_le (lo := ⟨9, 499⟩) (C := ⟨47, 99⟩) (by norm_num [NQ.val, NQ.den])
      (by norm_num [NQ.val, NQ.den]) hs₀ hs₁ (by norm_num) (by norm_num) (by norm_num)
      bandsC0_ok bandsC1_ok hz.1 hz.2

end Erdos361.Certificates.Row24CapRanks
