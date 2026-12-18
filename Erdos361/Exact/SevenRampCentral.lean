module

public import Erdos361.Exact.SevenRampData
public import Erdos361.Exact.SevenRampRegions
import Erdos361.UpperBound.Rows.T3.Hull
import Erdos361.UpperBound.Rows.T3.MixedTriple
import Erdos361.UpperBound.Rows.T3.Triples
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Central scales on the order-seven ramp -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Shared

/-- A mixed triple and two reversed pairs bound the mass except for
an initial segment and a shell controlled by the threefold sum bound. -/
theorem seven_ramp_central {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} (D : SevenRampData U S P a s) (hc : SevenRampCap P a s)
    (h : RampCentral s a) : False := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, hlt⟩ := h
  have ha := D.ha
  have hu := D.hu
  have hx := leastPositive_actualPeriod D.hP ha
  have hmix : 2 * windowMass P a s + windowMass P a (s - 3 * a) ≤ a := by
    have h := T3.mixedTriple_le_of_index (d := 30) (m := 7) (by norm_num) (by norm_num)
      (fun _ he hed he4 => T3.seven_le_of_not_dvd_30 he hed he4) D.hP
      (D.hS.mono fun _ hn => hn.1) ha (t := s) (k := 3)
      (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
    push_cast at h
    rw [max_eq_left (by linarith), zero_div, add_zero] at h
    exact h
  set p := (1 + a) / 2 - s with hp
  have hp₁ := hc (p + a) (s - a) (by linarith) (by linarith) (by linarith) (by linarith)
  have hp₂ := hc (s - 2 * a) (p + 2 * a) (by linarith) (by linarith)
    (by linarith) (by linarith)
  have hE := T3.hull_le D.hP hx.mem D.hP.scale 3 0 (by norm_num)
    (show p + 2 * a ≤ s - a by linarith) (by norm_num)
  rw [Nat.cast_zero, zero_mul, sub_zero, Nat.cast_ofNat] at hE
  have hz := profileZeroBelowScale U S P a D.hP.toIsProfile D.hP.scale
  have hz₁ : P p ≤ max 0 (p - a) := by
    rcases le_total p a with h | h
    · rw [hz p h]
      exact le_max_left _ _
    · apply le_trans _ (le_max_right _ _)
      linarith [profile_sub_le D.hP.toIsProfile h, hz a le_rfl]
  have hz₂ := hz (s - 4 * a) (by linarith)
  unfold rampMass at hlt
  unfold windowMass at hp₁ hp₂ hmix
  ring_nf at hp₁ hp₂ hmix hz₁ hz₂ hE hlt
  linarith only [hp₁, hp₂, hmix, hz₁, hz₂, hE, hlt, D.hm]

end Erdos361.Reciprocal
