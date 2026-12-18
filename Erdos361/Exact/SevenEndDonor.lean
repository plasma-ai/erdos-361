module

public import Erdos361.UpperBound.Shared.Basic
import Erdos361.Exact.SevenEndDonorProjection
import Erdos361.Exact.SevenEndDonorScales
import Erdos361.UpperBound.Rows.Row14.Donor
import Erdos361.UpperBound.Rows.Row14.DonorLight
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The donor range at eleven twenty-fourths

The short donor bound forces a full terminal interval. Projected
prefixes modulo the minimum then give five inequalities on the
three window masses, leaving only two exceptional scales.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- Below one sixth the projected windows force a full first interval
at the scale seven forty-eighths. -/
private theorem seven_end_windows (hP : StandingProfile U S P a)
    (hm : 1 / 8 ≤ P (11 / 24)) (hl : 5 / 42 ≤ a) (hu : a < 1 / 6)
    (htail : P (11 / 24) - P (13 / 29) = 11 / 24 - 13 / 29) : False := by
  let s : ℝ := 11 / 24
  let t := s - a
  let u := t - a
  have hs : 0 ≤ s := by norm_num [s]
  have ht : 0 ≤ t := by unfold t s; linarith
  have hu0 : 0 ≤ u := by unfold u t s; linarith
  have hword := @seven_end_projection U S P a hP (by linarith) s (13 / 29)
    (by norm_num) (by norm_num [s]) htail
  have h3 (v w : ℝ) (hv : 0 ≤ v) (hw : 0 ≤ w) (hb : s + v + w ≤ 1 + a) :
      windowMass P a s + windowMass P a v + windowMass P a w ≤ a := by
    have h := @hword 3 (by decide) ![s, v, w] 0 rfl
      (by intro i; fin_cases i <;> simp [hs, hv, hw])
      (by simpa [Fin.sum_univ_three] using hb)
    simpa [Fin.sum_univ_three] using h
  have h4 (v : ℝ) (hv : 0 ≤ v) (hb : s + v + u + u ≤ 1 + a) :
      windowMass P a s + windowMass P a v + windowMass P a u + windowMass P a u ≤ a := by
    have h := @hword 4 (by decide) ![s, v, u, u] 0 rfl
      (by intro i; fin_cases i <;> simp [hs, hv, hu0])
      (by simpa [Fin.sum_univ_four] using hb)
    simpa [Fin.sum_univ_four] using h
  have hz := Shared.profileZeroBelowScale U S P a hP.toIsProfile hP.scale
  have hsum : windowMass P a s + windowMass P a t + windowMass P a u = P (11 / 24) := by
    unfold windowMass
    rw [hz (u - a) (by unfold u t s; linarith)]
    unfold u t s
    ring
  have h012 := h3 t u ht hu0 (by unfold u t s; linarith)
  have ha : 1 / 8 ≤ a := by linarith
  have h011 := h3 t t ht ht (by unfold t s; linarith)
  have h002 := h3 s u hs hu0 (by unfold u t s; linarith)
  have h0222 := h4 u hu0 (by unfold u t s; linarith)
  have ha' : 5 / 36 ≤ a := by linarith
  have h0122 := h4 t ht (by unfold u t s; linarith)
  have ha'' : 7 / 48 ≤ a := by linarith
  have hlow : 1 / 6 - a ≤ P u := by
    have hq : 1 / 6 - a ≤ windowMass P a u := by linarith
    rwa [windowMass, hz (u - a) (by unfold u t s; linarith), sub_zero] at hq
  have hau : a ≤ u := by
    by_contra! h
    linarith [hz u h.le]
  have hcap := Shared.profile_sub_le hP.toIsProfile hau
  have heq : a = 7 / 48 := by
    have hu' : u = 11 / 24 - 2 * a := by unfold u t s; ring
    linarith [hz a le_rfl]
  have he : u = 1 / 6 := by unfold u t s; linarith
  rw [he] at hlow
  subst a
  exact seven_end_seven hP hm (by linarith)

/-- No minimum between five forty-seconds and one sixth attains
the order-seven bound at eleven twenty-fourths. -/
theorem seven_endpoint_donor (hP : StandingProfile U S P a)
    (hS : ∀ᶠ n in U, 30 ∣ n ∧ 0 < leastPositive (S n))
    (hm : 1 / 8 ≤ P (11 / 24)) (hl : 5 / 42 ≤ a) (hu : a ≤ 1 / 6) : False := by
  have h30 := hS.mono fun _ hn => hn.1
  have hentry : 1 / 7 ≤ a → P ((1 + 2 * a) / 3) ≤ (1 + 2 * a) / 3 - 1 / 3 := by
    intro ha
    have h := Row14.donorEntry hP h30 (by linarith) (by linarith)
    rw [Shared.profileZeroBelowScale U S P a hP.toIsProfile hP.scale _ (by linarith :
      (1 - 4 * a) / 3 ≤ a)] at h
    linarith
  rcases lt_or_eq_of_le hu with ha | rfl
  · apply seven_end_windows hP hm hl ha
    have hcap : P (13 / 29) ≤ 13 / 29 - 1 / 3 := by
      rcases le_total a (1 / 7) with h | h
      · exact Row14.profile_le_shellAt hP h30 (by norm_num) (by norm_num) (by linarith) h
          (by linarith) (by linarith)
      · linarith [hentry h, Shared.profile_sub_le hP.toIsProfile
          (show (1 + 2 * a) / 3 ≤ 13 / 29 by linarith)]
    linarith [Shared.profile_sub_le hP.toIsProfile (by norm_num : (13 : ℝ) / 29 ≤ 11 / 24)]
  · have ht := hentry (by norm_num)
    norm_num at ht
    exact seven_end_sixth hP h30 (by
      linarith [Shared.profile_sub_le hP.toIsProfile (by norm_num : (4 : ℝ) / 9 ≤ 11 / 24)])
      (by linarith)

end Erdos361.Reciprocal
