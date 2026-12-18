module

public import Erdos361.UpperBound.General.OriginalRankReceiver
public import Erdos361.Certificates.Row22Ranks.Classes
public import Erdos361.Certificates.Cert6D.Bounded

import Erdos361.Certificates.Cert6D.BoundedData
import Erdos361.Certificates.Cert6D.BoundedSound
import Erdos361.Certificates.Cert6D.LargeData
import Erdos361.Certificates.Cert6D.LargeSound
import Erdos361.Certificates.Row22Ranks.Bounded0
import Erdos361.Certificates.Row22Ranks.Bounded1
import Erdos361.Certificates.Row22Ranks.Bounded2
import Erdos361.Certificates.Row22Ranks.Bounded3
import Erdos361.Certificates.Row22Ranks.Bounded4
import Erdos361.Certificates.Row22Ranks.Bounded5
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The rank bounds at every cutoff on the Row 22 ramp -/

@[expose] public section

open MeasureTheory
open scoped BigOperators

namespace Erdos361.Certificates.Row22Ranks

open Cert6D

private theorem leftCutoff_val : (leftCutoff.val : ℝ) = 91 / 240 := by
  norm_num [leftCutoff, NQ.val, NQ.den]

private theorem leftTarget_val : (leftTarget.val : ℝ) = 1 / 12 := by
  norm_num [leftTarget, NQ.val, NQ.den]

private theorem rightCutoff_val : (rightCutoff.val : ℝ) = 27 / 70 := by
  norm_num [rightCutoff, NQ.val, NQ.den]

private theorem rightTarget_val : (rightTarget.val : ℝ) = 3 / 35 := by
  norm_num [rightTarget, NQ.val, NQ.den]

private theorem affine_le {A B C D s : ℝ} (hs₁ : 91 / 240 ≤ s) (hs₂ : s ≤ 27 / 70)
    (h₁ : A * (91 / 240) + B ≤ C * (91 / 240) + D)
    (h₂ : A * (27 / 70) + B ≤ C * (27 / 70) + D) : A * s + B ≤ C * s + D := by
  rcases le_total A C with h | h
  · nlinarith only [h₁, mul_nonneg (sub_nonneg.mpr hs₁) (sub_nonneg.mpr h)]
  · nlinarith only [h₂, mul_nonneg (sub_nonneg.mpr hs₂) (sub_nonneg.mpr h)]

private theorem leftIndices_ok {lo C : NQ} (hm : (lo, C) ∈ rankClasses) :
    indices.all (indexOKAt leftCutoff leftTarget lo C) = true := by
  simp only [indices, List.all_append,
    List.all_eq_true.mp left0_ok (lo, C) hm, List.all_eq_true.mp left1_ok (lo, C) hm,
    List.all_eq_true.mp left2_ok (lo, C) hm, List.all_eq_true.mp left3_ok (lo, C) hm,
    List.all_eq_true.mp left4_ok (lo, C) hm, List.all_eq_true.mp left5_ok (lo, C) hm,
    Bool.and_self]

private theorem rightIndices_ok {lo C : NQ} (hm : (lo, C) ∈ rankClasses) :
    indices.all (indexOKAt rightCutoff rightTarget lo C) = true := by
  simp only [indices, List.all_append,
    List.all_eq_true.mp right0_ok (lo, C) hm, List.all_eq_true.mp right1_ok (lo, C) hm,
    List.all_eq_true.mp right2_ok (lo, C) hm, List.all_eq_true.mp right3_ok (lo, C) hm,
    List.all_eq_true.mp right4_ok (lo, C) hm, List.all_eq_true.mp right5_ok (lo, C) hm,
    Bool.and_self]

/-- All bounded-order witnesses apply at every cutoff of the ramp. -/
theorem boundedEnvelope {lo C : NQ} (hm : (lo, C) ∈ rankClasses) {s : ℝ}
    (hs₁ : 91 / 240 ≤ s) (hs₂ : s ≤ 27 / 70) {e : ℕ} (he₀ : 17 ≤ e)
    (he₁ : e ≤ 199) (hodd : Odd e) (hmiss : ¬ e ∣ 105) :
    ∃ i : Index, i.e = e ∧ rankCount i.e + 1 ≤ i.q0 ∧
      (∀ j ∈ Finset.Icc 1 (rankCount i.e), 0 < i.arity j → ClassRepeatRankOK 105 i.e j (i.arity j)) ∧
      ClassPairedRanksOK 105 i.e (rankCount i.e) i.q0 ∧
      ∀ ν ≤ rankCount i.e, boundedRankReceiverEnvelope s lo.val C.val i.e ν i.q0 i.arity ≤
        (4 * s - 3 / 5) / 11 := by
  have hmem : e ∈ indices.map Index.e := indices_e ▸ mem_indexRange he₀ he₁ hodd hmiss
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hmem
  obtain ⟨hq, hrep, hpair, hL⟩ := indexOKAt_sound (List.all_eq_true.mp (leftIndices_ok hm) i hi)
  obtain ⟨_, _, _, hR⟩ := indexOKAt_sound (List.all_eq_true.mp (rightIndices_ok hm) i hi)
  refine ⟨i, rfl, hq, hrep, hpair, fun ν hν => ?_⟩
  let r := unpairedRankCount ν i.q0
  have hr : r ≤ ν := min_le_left _ _
  let g (t : ℝ) := t - lo.val + (∑ j ∈ Finset.Icc 1 r,
    (t - max (lo.val : ℝ) ((1 - C.val) / (i.arity j : ℝ)))) +
    ((ν - r : ℕ) : ℝ) * (t - max (lo.val : ℝ) ((1 - C.val) / 2))
  let B := -(lo.val : ℝ) -
    (∑ j ∈ Finset.Icc 1 r, max (lo.val : ℝ) ((1 - C.val) / (i.arity j : ℝ))) -
    ((ν - r : ℕ) : ℝ) * max (lo.val : ℝ) ((1 - C.val) / 2)
  have hg (t : ℝ) : g t = ((ν : ℝ) + 1) * t + B := by
    dsimp only [g, B]
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
    simp only [Nat.add_sub_cancel, Nat.cast_sub hr]
    ring
  have hL' : g (91 / 240) ≤ (i.e : ℝ) * ((4 * (91 / 240) - 3 / 5) / 11) := by
    have h := hL ν hν
    rw [leftCutoff_val, leftTarget_val] at h
    simpa only [g, r, show ((4 * (91 / 240) - 3 / 5) / 11 : ℝ) = 1 / 12 by norm_num] using h
  have hR' : g (27 / 70) ≤ (i.e : ℝ) * ((4 * (27 / 70) - 3 / 5) / 11) := by
    have h := hR ν hν
    rw [rightCutoff_val, rightTarget_val] at h
    simpa only [g, r, show ((4 * (27 / 70) - 3 / 5) / 11 : ℝ) = 3 / 35 by norm_num] using h
  rw [hg] at hL' hR'
  have hA := affine_le (A := (ν : ℝ) + 1) (B := B) (C := (i.e : ℝ) * (4 / 11))
    (D := -(i.e : ℝ) * (3 / 55)) hs₁ hs₂
    (by linarith only [hL']) (by linarith only [hR'])
  unfold boundedRankReceiverEnvelope
  apply (div_le_iff₀ (Nat.cast_pos.mpr (by omega : 0 < i.e))).mpr
  change g s ≤ (4 * s - 3 / 5) / 11 * i.e
  rw [hg]
  nlinarith only [hA]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem bandsLeft_ok : rankClasses.all (fun p =>
    bandsOKAt leftCutoff leftTarget p.1 p.2 (NQ.ofNat 0) (NQ.ofNat 0) rankBands) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem bandsRight_ok : rankClasses.all (fun p =>
    bandsOKAt rightCutoff rightTarget p.1 p.2 (NQ.ofNat 0) (NQ.ofNat 0) rankBands) = true := by
  decide +kernel

/-- The large-order integral envelope is affine in the cutoff with fixed tail and least scale. -/
theorem largeEnvelope {lo C : NQ} (hm : (lo, C) ∈ rankClasses) {s : ℝ}
    (hs₁ : 91 / 240 ≤ s) (hs₂ : s ≤ 27 / 70) (hlo : (lo.val : ℝ) ≤ 91 / 240)
    (hC : (C.val : ℝ) ≤ 1) (hp : (1 - (C.val : ℝ)) / 2 ≤ 91 / 240)
    {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 5 / 18) :
    (s - (lo.val : ℝ)) / 201 +
      (∫ t in (0 : ℝ)..z, (s - classRankStep 105 201 399 40 lo.val (1 - (C.val : ℝ)) t)) +
      (5 / 9 - 2 * z) * (s - (1 - (C.val : ℝ)) / 2) ≤ (4 * s - 3 / 5) / 11 := by
  have hL := bandsOKAt_sound (List.all_eq_true.mp bandsLeft_ok (lo, C) hm)
    (by simpa only [leftCutoff_val] using hlo) hC
    (by simpa only [leftCutoff_val] using hp) hz hz'
  have hlo' : (lo.val : ℝ) ≤ 27 / 70 := by linarith only [hlo]
  have hp' : (1 - (C.val : ℝ)) / 2 ≤ 27 / 70 := by linarith only [hp]
  have hR := bandsOKAt_sound (List.all_eq_true.mp bandsRight_ok (lo, C) hm)
    (by simpa only [rightCutoff_val] using hlo') hC
    (by simpa only [rightCutoff_val] using hp') hz hz'
  rw [leftCutoff_val, leftTarget_val] at hL
  rw [rightCutoff_val, rightTarget_val] at hR
  let G := classRankStep 105 201 399 40 lo.val (1 - (C.val : ℝ))
  let A := (1 / 201 : ℝ) + z + (5 / 9 - 2 * z)
  let B := -(lo.val : ℝ) / 201 - (∫ t in (0 : ℝ)..z, G t) -
    (5 / 9 - 2 * z) * ((1 - (C.val : ℝ)) / 2)
  have hG : Monotone G := classRankStep_monotone 105 201 399 40 _ _
  have hAffine (w : ℝ) :
      (w - (lo.val : ℝ)) / 201 + (∫ t in (0 : ℝ)..z, (w - G t)) +
        (5 / 9 - 2 * z) * (w - (1 - (C.val : ℝ)) / 2) = A * w + B := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const hG.intervalIntegrable,
      intervalIntegral.integral_const, smul_eq_mul]
    dsimp only [A, B]
    ring
  change (91 / 240 - (lo.val : ℝ)) / 201 + (∫ t in (0 : ℝ)..z, (91 / 240 - G t)) +
    (5 / 9 - 2 * z) * (91 / 240 - (1 - (C.val : ℝ)) / 2) ≤ 1 / 12 at hL
  change (27 / 70 - (lo.val : ℝ)) / 201 + (∫ t in (0 : ℝ)..z, (27 / 70 - G t)) +
    (5 / 9 - 2 * z) * (27 / 70 - (1 - (C.val : ℝ)) / 2) ≤ 3 / 35 at hR
  rw [hAffine] at hL hR
  change (s - (lo.val : ℝ)) / 201 + (∫ t in (0 : ℝ)..z, (s - G t)) +
    (5 / 9 - 2 * z) * (s - (1 - (C.val : ℝ)) / 2) ≤ (4 * s - 3 / 5) / 11
  rw [hAffine]
  have h := affine_le (A := A) (B := B) (C := 4 / 11) (D := -(3 / 55)) hs₁ hs₂
    (by linarith only [hL]) (by linarith only [hR])
  linarith only [h]

end Erdos361.Certificates.Row22Ranks
