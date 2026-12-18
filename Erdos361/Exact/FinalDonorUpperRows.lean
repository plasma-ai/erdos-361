module

public import Erdos361.UpperBound.Rows.Row6.O2UpperRows
import Erdos361.UpperBound.General.TypedRows
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Erdos361.Exact.FinalPair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The Row 6 small-donor inequalities at equality -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Shared Row6

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

private theorem pairTrim (hP : StandingProfile U S P a) (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n)
    (hm : P (37 / 84) = 3 / 28) (ha : 1 / 25 ≤ a) (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    windowMass P a u + windowMass P a v ≤ a / 2 + max 0 (u + v - (1 + a) / 2) := by
  have hcap := final_leastWindowPairCap hP hclass hm ha
  have hx := leastPositive_actualPeriod hP (by linarith)
  obtain ⟨-, hLip, -⟩ := windowMassBounds (U : Filter ℕ) S P _ a hP.toIsProfile hx
  -- Trim the cutoffs down to the budget, at unit cost per unit of length.
  rcases le_or_gt (u + v) ((1 + a) / 2) with h | h
  · rw [max_eq_left (by linarith)]
    linarith [hcap u v hu hv (by linarith)]
  · set τ := u + v - (1 + a) / 2 with hτ
    have hmin0 : 0 ≤ min u τ := le_min hu (by linarith)
    have h₁ := hLip (u - min u τ) u (by linarith)
    have h₂ := hLip (v - (τ - min u τ)) v (by linarith [min_le_left u τ, min_le_right u τ])
    have h₃ := hcap (u - min u τ) (v - (τ - min u τ)) (by linarith [min_le_left u τ])
      (by rcases min_choice u τ with hm | hm <;> rw [hm] <;> linarith) (by linarith)
    rw [max_eq_right (by linarith)]
    linarith

theorem final_upper_rows (hP : StandingProfile U S P a) (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n)
    (ha : 1 / 25 ≤ a) (hm : P (37 / 84) = 3 / 28)
    (hp : P (37 / 84 - 3 * a) ≤ (37 / 84 - 4 * a) / 8) : O2UpperRows P a := by
  have ha₀ : 0 < a := by linarith
  have hx := leastPositive_actualPeriod hP ha₀
  have h420 := hclass.mono fun n hn => (by norm_num : 420 ∣ 4620).trans hn
  refine ⟨fun u v h => sub_nonpos.mpr (profile_monotone hP.toIsProfile h),
    fun u v h => profile_sub_le hP.toIsProfile h,
    fun u => neg_nonpos.mpr (profile_nonneg hP.toIsProfile u),
    ?_, fun u h => (profile_monotone hP.toIsProfile h).trans hp,
    pairTrim hP hclass hm ha, ?_, ?_⟩
  · intro u
    rcases le_or_gt u a with h | h
    · rw [profileZeroBelowScale (U : Filter ℕ) S P a hP.toIsProfile hP.scale u h]
      exact le_max_left _ _
    · have hz := profileZeroBelowScale (U : Filter ℕ) S P a hP.toIsProfile hP.scale a le_rfl
      have hsite := profile_sub_le hP.toIsProfile h.le
      rw [hz, sub_zero] at hsite
      exact hsite.trans (le_max_right _ _)
  · intro j u v hu huv hv
    have h := reflectRow hP.toIsProfile hP.omits hx (h := 1) le_rfl j
      (bot := u) (top := v) (b := 1 - j * a - v) (t := 1 - j * a - u) hu huv hv (by linarith)
    simp only [Nat.cast_one, one_mul] at h
    rw [show 1 - (v + j * a) - (1 - j * a - v) = 0 by ring,
      show 1 - j * a - u - 1 + (u + j * a) = 0 by ring] at h
    simp only [max_self, add_zero] at h
    linarith
  · intro j u v hj hu hu' hv hbud hbud'
    exact o2_repeatedSlotTriple hP h420 hx hj hu hu' hv hbud hbud' (min_le_left _ _)

end Erdos361.Reciprocal
