module

public import Erdos361.Exact.SevenRightData
import Erdos361.UpperBound.Rows.Row17.MediumUpperBand
import Erdos361.UpperBound.Rows.Row17.MediumUpperOuter
import Erdos361.UpperBound.Rows.Row17.MediumUpperProfiles
import Erdos361.UpperBound.Shared.Profile
import Erdos361.Certificates.Row17MediumUpper.GeometryCover
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Strictness above three eighths for medium minimum scales

For a clipped cutoff the missing mass in the shell is less than
one seventh of its length. The middle half of the reflected interval
is therefore empty, costing two sevenths of that same length.
-/

@[expose] public section

namespace Erdos361.Reciprocal

open Shared Row17
open Certificates (NQ)
open Certificates.Row17MediumUpper

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

/-- The reflected gap in the middle window costs more than the
available excess in the clipped shell. -/
private theorem seven_right_upper_shell (D : SevenRightData U S P a s) (hl : 1 / 10 ≤ a)
    {τ : ℝ} (ht : τ = (1 + 5 * a) / 4) (hτ : τ < s)
    (houter : P τ ≤ a / 2 + (P (τ - a) - P (τ - 2 * a)))
    (hbands : ∀ lo hi : ℝ, 0 ≤ lo → lo ≤ hi → hi ≤ τ - a →
      P hi - P lo ≤ (2 / 7) * (hi - lo)) : False := by
  let q := s - τ
  have hq : 0 < q := sub_pos.mpr hτ
  have h₂ : 0 ≤ τ - 2 * a := by linarith [D.hu]
  have hmid := hbands (τ - 2 * a) (τ - a) h₂ (by linarith) le_rfl
  have hmass : s - τ - q / 7 < P s - P τ := by
    unfold q
    linarith [D.hu, D.hm]
  have hflat := (upper_shell_excluded D.hP (by linarith) hτ.le hmass).2
  let x := 1 - 2 * s + q / 2
  let y := 1 - 2 * τ - q / 2
  have hlen : y - x = q := by unfold x y q; ring
  have hleft : τ - 2 * a ≤ x := by unfold x; linarith [D.hu]
  have hright : y ≤ τ - a := by unfold y; linarith
  have heq : P x = P y := hflat x y (by unfold x; linarith)
    (by unfold x q; linarith) (by unfold y q; linarith) (by unfold y; linarith)
  have hL := hbands (τ - 2 * a) x h₂ hleft (by linarith)
  have hR := hbands y (τ - a) (by linarith) hright le_rfl
  have hclip := profile_sub_le D.hP.toIsProfile hτ.le
  unfold q at hq hlen
  linarith [D.hu, D.hm]

/-- On the order-seven ramp above three eighths no minimum scale
between one tenth and one eighth can attain equality. -/
theorem seven_right_upper (D : SevenRightData U S P a s) (hl : 1 / 10 ≤ a)
    (hu : a ≤ 1 / 8) (hs : 3 / 8 < s) : False := by
  let τ := min s (trim a)
  have hP := D.hP
  have h60 := D.hS.mono fun _ hn => hn.1
  have hbud : WindowBudgets a τ := window_budgets ⟨hs.le, D.hu.le, hl, hu⟩
  have ht : τ ≤ s := min_le_left _ _
  have ht' : τ ≤ (1 + 5 * a) / 4 := min_le_right _ _
  have ha : 0 < a := by linarith
  have hτ : 3 * a ≤ τ := hbud.bottom_nonneg
  obtain ⟨C⟩ := exists_mediumCutoffs hP ha hτ (by linarith [D.hu])
    (by linarith) (by linarith)
  have hshort : max 0 (τ - (1 + a) / 3) ≤ (1 / 4) * a :=
    max_le (by linarith) (by linarith [hbud.shorten])
  have hrest : max 0 (τ - 3 * a) ≤ 3 * a / 4 := max_le (by linarith) hbud.bottom_le
  have hzero (u : ℝ) (h : u ≤ a) : P u = 0 :=
    profileZeroBelowScale U S P a hP.toIsProfile hP.scale u h
  have houter : P τ ≤ a / 2 + (P (τ - a) - P (τ - 2 * a)) := by
    have h := C.upper_outer_cap hP h60 hrest hshort
    simp only [windowMass, hzero _ (show τ - 2 * a - a ≤ a by linarith [hbud.bottom_le])] at h
    linarith
  have he : τ - a - a = τ - 2 * a := by ring
  rcases C.upper_middle_cap hP h60 with hbands | hquarter
  · rcases le_or_gt s (trim a) with h | h
    · have hτs : τ = s := min_eq_left h
      have hmid : windowMass P a (τ - a) ≤ middleRate false * a := by
        norm_num [windowMass, he, middleRate, middleRateQ, NQ.val, NQ.ofFrac, NQ.den]
        linarith [hbands (τ - 2 * a) (τ - a) (by linarith) (by linarith) le_rfl]
      have hmix := C.upper_mixed_cap hP h60 hshort false hmid
      norm_num [windowMass, he, mixedRate, mixedRateQ, NQ.val, NQ.ofFrac, NQ.den] at hmix
      have hbot := hbands a (τ - 2 * a) ha.le (by linarith) (by linarith)
      rw [hzero _ le_rfl, sub_zero] at hbot
      rw [hτs] at hbot hmix
      linarith [D.hm]
    · have htrim : τ = trim a := min_eq_right h.le
      exact seven_right_upper_shell D hl htrim (htrim.trans_lt h) houter hbands
  · have hlim : P τ ≤ 3 * a / 4 := by
      rw [windowMass, he] at hquarter
      linarith
    rcases le_total (trim a) s with h | h
    · have htrim : τ = (1 + 5 * a) / 4 := min_eq_right h
      linarith [profile_sub_le hP.toIsProfile ht, D.hm, D.hu]
    · have hτs : τ = s := min_eq_left h
      have hmid : windowMass P a (τ - a) ≤ middleRate true * a := by
        norm_num [middleRate, middleRateQ, NQ.val, NQ.ofFrac, NQ.den]
        linarith
      have hmix := C.upper_mixed_cap hP h60 hshort true hmid
      norm_num [windowMass, he, mixedRate, mixedRateQ, NQ.val, NQ.ofFrac, NQ.den] at hmix
      have hbot := centered_eightfold hP (lo := a) (hi := τ - 2 * a) (by linarith)
      rw [hzero _ le_rfl, sub_zero] at hbot
      rw [hτs] at hbot hmix hlim
      rcases le_max_iff.mp hbot with h | h <;> linarith [D.hm, D.hu]

end Erdos361.Reciprocal
