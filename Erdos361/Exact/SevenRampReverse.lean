module

public import Erdos361.Exact.SevenRampData
public import Erdos361.Exact.SevenRampRegions
import Erdos361.UpperBound.Rows.T3.Hull
import Erdos361.UpperBound.Rows.T3.ReverseWindows
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Reversed windows on the order-seven ramp -/

@[expose] public section

namespace Erdos361.Reciprocal

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

/-- Replacing a negative cutoff by zero preserves the mass. The pair
then costs at most half a period by the cap with the other cutoff. -/
private theorem seven_ramp_signed (D : SevenRampData U S P a s) (hc : SevenRampCap P a s)
    {u v : ℝ} (hu : u ≤ s) (hv : v ≤ s) (hb : 2 * (u + v) ≤ 1 + a)
    (hcut : u + v - 3 * a / 2 ≤ s) :
    windowMass P a u + windowMass P a v ≤ a / 2 := by
  have hz (t : ℝ) : windowMass P a t = windowMass P a (max 0 t) := by
    rcases le_total 0 t with h | h
    · rw [max_eq_right h]
    unfold windowMass
    have hzero {z : ℝ} (hz : z ≤ 0) := profile_of_nonpos D.hP.toIsProfile hz
    rw [max_eq_left h, hzero h, hzero (sub_nonpos.mpr (h.trans D.ha.le)),
      hzero (le_refl 0), hzero (sub_nonpos.mpr D.ha.le)]
  rw [hz u, hz v]
  have hsum : max 0 u + max 0 v ≤ max s (u + v) := by
    have h₁ := le_max_left s (u + v)
    have h₂ := le_max_right s (u + v)
    rcases max_choice 0 u with h | h <;> rcases max_choice 0 v with h' | h' <;>
      rw [h, h'] <;> linarith [D.hl]
  apply hc _ _ (le_max_left _ _) (le_max_left _ _)
  · rcases max_choice s (u + v) with h | h <;> linarith [D.hu, D.ha]
  · rcases max_choice s (u + v) with h | h <;> linarith [D.ha]

/-- The two budgets depend only on the common sum of reversed cutoffs. -/
theorem seven_ramp_reverse (D : SevenRampData U S P a s) (hc : SevenRampCap P a s)
    {k : ℕ} {t : ℝ} (ht : t ≤ s) (hk : t ≤ (k + 1) * a)
    (hb : 4 * t ≤ 1 + (2 * k - 1) * a) (hcut : 2 * t ≤ s + (k + 1 / 2) * a) :
    P t ≤ k * a / 4 := by
  refine T3.profile_le_of_reversePairs D.hP hk fun i hi => ?_
  have hle (j : ℕ) : t - j * a ≤ s :=
    (sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) D.ha.le)).trans ht
  apply seven_ramp_signed D hc (hle _) (hle _) <;> rw [T3.reversePair_sum hi] <;> linarith

private theorem seven_ramp_end (D : SevenRampData U S P a s) (hc : SevenRampCap P a s)
    (k : ℕ) : rampEnd s a k ≤ s ∧ P (rampEnd s a k) ≤ k * a / 4 := by
  have he := le_refl (rampEnd s a k)
  conv_rhs at he => unfold rampEnd
  simp only [le_min_iff] at he
  obtain ⟨⟨ht, hk⟩, hb, hcut⟩ := he
  exact ⟨ht, seven_ramp_reverse D hc ht hk (by linarith) (by linarith)⟩

/-- Charge the remaining interval its width. -/
theorem seven_ramp_width (D : SevenRampData U S P a s) (hc : SevenRampCap P a s)
    {k : ℕ} (_hl : 3 ≤ k) (_hu : k ≤ 7) (h : RampWidth s a k) : False := by
  obtain ⟨ht, hp⟩ := seven_ramp_end D hc k
  unfold RampWidth rampMass at h
  linarith [D.hm, profile_sub_le D.hP.toIsProfile ht]

/-- Reflection in the omitted target minus twice the least member
bounds the mass left above the windows. -/
theorem seven_ramp_reflection (D : SevenRampData U S P a s) (hc : SevenRampCap P a s)
    {k : ℕ} (_hl : 2 ≤ k) (_hu : k ≤ 3) (h : RampReflection s a k) : False := by
  obtain ⟨ht, hp⟩ := seven_ramp_end D hc k
  have hx := leastPositive_actualPeriod D.hP D.ha
  have hf := T3.hull_le D.hP hx.mem D.hP.scale 2 2 (by decide) ht
    (by push_cast; linarith [D.has, D.hu])
  push_cast at hf
  rw [show (1 - 2 * a) / 2 = 1 / 2 - a by ring, max_comm] at hf
  unfold RampReflection rampMass at h
  linarith [D.hm]

end Erdos361.Reciprocal
