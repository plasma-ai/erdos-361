module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Rows.T3.Shell
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Equality in the two reflection bounds at eleven twenty-fourths -/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

private theorem open_period (hP : StandingProfile U S P a) {u v : ℝ} (hu : 0 < u)
    (huv : u ≤ v) (hp : P u < P v) :
    ∃ (y : ℕ → ℕ) (Y : ℝ), u < Y ∧ Y < v ∧ IsActualPeriod U S y Y := by
  let δ := (P v - P u) / 3
  have hd : 0 < δ := by unfold δ; linarith
  have hle : u + δ ≤ v - δ := by
    unfold δ
    linarith [Shared.profile_sub_le hP.toIsProfile huv]
  have h₁ := Shared.profile_sub_le hP.toIsProfile (show u ≤ u + δ by linarith)
  have h₂ := Shared.profile_sub_le hP.toIsProfile (show v - δ ≤ v by linarith)
  obtain ⟨y, Y, hy, hy', hm, ht⟩ := T3.exists_member_of_lt hP (by linarith) hle
    (by unfold δ at *; linarith)
  exact ⟨y, Y, by linarith, by linarith, hm, ht, by linarith⟩

private theorem reflected_period (hP : StandingProfile U S P a) {y : ℕ → ℕ} {Y : ℝ}
    (hy : IsActualPeriod U S y Y) (j : ℕ) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    P v - P u + (P (1 - j * Y - u) - P (1 - j * Y - v)) ≤ v - u := by
  obtain ⟨ho, ht⟩ := omittedPeriodMultiple hP hy j
  have h := pairCountOmittedLimit hP.toIsProfile ho (c := (1 - j * Y) / 2) (by
    rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
    simpa only [Int.cast_sub, Int.cast_mul] using ht) hu huv
  rwa [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at h

/-- A full interval from eight to nine in units of twenty-fourths forces a hole
of width one for every member between five and eight. Only one such hole fits. -/
private theorem middle_empty (hP : StandingProfile U S P a)
    (hfull : 1 / 24 ≤ P (9 / 24) - P (1 / 3))
    (htop : 2 / 24 ≤ P (11 / 24) - P (1 / 3)) : P (1 / 3) ≤ P (5 / 24) := by
  have hmono := Shared.profile_monotone hP.toIsProfile
  have hsite := @Shared.profile_sub_le _ _ _ _ hP.toIsProfile
  have hole {y : ℕ → ℕ} {Y : ℝ} (hy : IsActualPeriod U S y Y)
      (hl : 5 / 24 < Y) (hr : Y < 1 / 3) :
      Y ≤ 7 / 24 ∧ P (16 / 24 - Y) ≤ P (15 / 24 - Y) := by
    have h := reflected_period hP hy 1 (u := 1 / 3) (v := 9 / 24) (by norm_num) (by norm_num)
    rw [Nat.cast_one, one_mul, show 1 - Y - 1 / 3 = 16 / 24 - Y by ring,
      show 1 - Y - 9 / 24 = 15 / 24 - Y by ring] at h
    refine ⟨?_, by linarith⟩
    by_contra! hY
    linarith [hmono (show 15 / 24 - Y ≤ 1 / 3 by linarith),
      hsite (show 16 / 24 - Y ≤ 9 / 24 by linarith)]
  by_contra! h
  have hc := (Shared.profileMonotoneLipschitz _ _ _ hP.toIsProfile).2.1.continuous
  obtain ⟨t, ⟨ht, ht'⟩, he⟩ := intermediate_value_Icc
    (show (5 : ℝ) / 24 ≤ 1 / 3 by norm_num) hc.continuousOn
    (show (P (5 / 24) + P (1 / 3)) / 2 ∈ Set.Icc _ _ from ⟨by linarith, by linarith⟩)
  obtain ⟨y, Y, hy, hy', hyP⟩ := open_period hP (by norm_num) ht (by linarith)
  obtain ⟨z, Z, hz, hz', hzP⟩ := open_period hP (by linarith) ht' (by linarith)
  obtain ⟨hY, hY'⟩ := hole hyP hy (by linarith)
  obtain ⟨hZ, hZ'⟩ := hole hzP (by linarith) hz'
  have h₁ := hsite (show 1 / 3 ≤ 15 / 24 - Z by linarith)
  have h₂ := hsite (show 16 / 24 - Y ≤ 11 / 24 by linarith)
  rcases le_total (15 / 24 - Y) (16 / 24 - Z) with hle | hle
  · linarith [hmono hle]
  · linarith [hsite hle]

/-- Equality forces a full lower interval containing five summands of the target. -/
theorem seven_high_equality (hP : StandingProfile U S P a) (ha : a = 1 / 6)
    (hm : 1 / 8 ≤ P (11 / 24)) (htop : 2 / 24 ≤ P (11 / 24) - P (1 / 3)) : False := by
  have hsite := @Shared.profile_sub_le _ _ _ _ hP.toIsProfile
  have h := reflectedShell_minimum hP (by linarith) 1 (t := 9 / 24) (s := 11 / 24)
    (by norm_num) (by norm_num)
  rw [ha] at h
  norm_num at h
  have hfull : 1 / 24 ≤ P (9 / 24) - P (1 / 3) := by linarith
  have hmid := middle_empty hP hfull htop
  have h₀ := Shared.profileZeroBelowScale _ _ _ _ hP.toIsProfile hP.scale (1 / 6) ha.ge
  have h₁ := hsite (show (1 : ℝ) / 3 ≤ 9 / 24 by norm_num)
  have hlow : 1 / 24 ≤ P (5 / 24) := by linarith
  have h₂ := hsite (show (1 : ℝ) / 6 ≤ 19 / 96 by norm_num)
  have h₃ := hsite (show (1 : ℝ) / 5 ≤ 5 / 24 by norm_num)
  obtain ⟨y, Y, hy, hy', hyP⟩ := open_period hP (u := 19 / 96) (v := 1 / 5)
    (by norm_num) (by norm_num) (by linarith)
  have hp := reflected_period hP hyP 3 (u := 1 / 6) (v := 5 / 24) (by norm_num) (by norm_num)
  norm_num at hp
  linarith [Shared.profile_monotone hP.toIsProfile (show 5 / 24 ≤ 1 - 3 * Y - 1 / 6 by linarith),
    hsite (show 1 / 6 ≤ 1 - 3 * Y - 5 / 24 by linarith)]

end Erdos361.Reciprocal
