module

public import Erdos361.Exact.SevenEndMidEquality
import Erdos361.UpperBound.Rows.T3.Hull
import Erdos361.UpperBound.Rows.T3.MixedTriple
import Erdos361.UpperBound.Rows.T3.Triples
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Intermediate scales under the half-pair bound -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- In the central range, the mixed triple and two half pairs leave
only a shell controlled by the threefold sum bound. -/
private theorem seven_mid_central {s : ℝ} (hP : StandingProfile U S P a)
    (h30 : ∀ᶠ n in U, 30 ∣ n) (hs : s = 11 / 24) (hm : 1 / 8 ≤ P s)
    (hc : WindowPairCap P a) (hl : 1 / 10 ≤ a) (hu : a ≤ 1 / 9) : False := by
  have ha : 0 < a := by linarith
  have hx := leastPositive_actualPeriod hP ha
  have hmix : 2 * windowMass P a s + windowMass P a (s - 3 * a) ≤ a := by
    have h := T3.mixedTriple_le_of_index (d := 30) (m := 7) (by norm_num) (by norm_num)
      (fun _ he hed he4 => T3.seven_le_of_not_dvd_30 he hed he4) hP h30 ha (t := s) (k := 3)
      (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
    push_cast at h
    rw [max_eq_left (by linarith), zero_div, add_zero] at h
    exact h
  have hp₁ := hc ((1 + a) / 2 - s + a) (s - a) (by linarith) (by linarith) (by linarith)
  have hp₂ := hc (s - 2 * a) ((1 + a) / 2 - s + 2 * a)
    (by linarith) (by linarith) (by linarith)
  have hE := T3.hull_le hP hx.mem hP.scale 3 0 (by norm_num)
    (show (1 + a) / 2 - s + 2 * a ≤ s - a by linarith) (by norm_num)
  rw [Nat.cast_zero, zero_mul, sub_zero, Nat.cast_ofNat] at hE
  have hz := profileZeroBelowScale U S P a hP.toIsProfile hP.scale
  have hz₁ := hz ((1 + a) / 2 - s) (by linarith)
  have hz₂ := hz (s - 4 * a) (by linarith)
  unfold windowMass at hp₁ hp₂ hmix
  rcases max_cases (1 / 3 - ((1 + a) / 2 - s + 2 * a)) (s - a - 1 / 3) with
    ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] at hE <;>
    ring_nf at hp₁ hp₂ hmix hz₁ hz₂ hE <;> linarith

/-- Reversing four through seven windows leaves only the central
range and the equality case at scale one twelfth. -/
theorem seven_mid_windows (hP : StandingProfile U S P a) (h30 : ∀ᶠ n in U, 30 ∣ n)
    (hm : 1 / 8 ≤ P (11 / 24)) (hl : 1 / 16 ≤ a) (hu : a ≤ 5 / 42)
    (hc : WindowPairCap P a) : False := by
  have hrev (k : ℕ) (hcover : 11 / 24 ≤ (k + 1) * a) (h₁ : k * a / 4 < 1 / 8)
      (h₂ : 11 / 24 - 1 / 4 - (k - 1 : ℝ) * a / 4 < 1 / 8) : False := by
    let t := min (11 / 24) ((1 + (2 * k - 1) * a) / 4)
    have ht : t ≤ 11 / 24 := min_le_left _ _
    have ht' : t ≤ (1 + (2 * k - 1) * a) / 4 := min_le_right _ _
    have h := reverseWindows hP.toIsProfile (by linarith) hc t k (by linarith) (by linarith)
    rw [sum_windowMass_range,
      profileZeroBelowScale U S P a hP.toIsProfile hP.scale (t - k * a) (by linarith),
      sub_zero] at h
    have hsub := profile_sub_le hP.toIsProfile ht
    rcases min_choice (11 / 24) ((1 + (2 * k - 1) * a) / 4) with hmin | hmin <;>
      change t = _ at hmin <;> linarith
  rcases le_or_gt a (1 / 15) with ha | ha
  · apply hrev 7 <;> push_cast <;> linarith
  rcases lt_trichotomy a (1 / 12) with hb | rfl | hb
  · apply hrev 6 <;> push_cast <;> linarith
  · exact seven_mid_equality hP hm hc
  rcases lt_or_ge a (1 / 10) with hd | hd
  · apply hrev 5 <;> push_cast <;> linarith
  rcases le_or_gt a (1 / 9) with he | he
  · exact seven_mid_central hP h30 rfl hm hc hd he
  · apply hrev 4 <;> push_cast <;> linarith

end Erdos361.Reciprocal
