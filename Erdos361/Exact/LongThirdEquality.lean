module

public import Erdos361.Exact.LongThirdData
import Erdos361.Exact.SevenRampImage
import Erdos361.UpperBound.Anchors.A10.Donor
import Erdos361.UpperBound.Rows.Row17.MediumLowerGeometry
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The extended one-third plateau at minimum scales from one ninth to one eighth -/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

/-- The short prefix spans less than three times its mass. For every
possible step and parameter, a top above one eighth would put the
target inside the eightfold interval. -/
theorem long_third_eighth (hP : StandingProfile U S P (1 / 9))
    (h60 : ∀ᶠ n in U, 60 ∣ n) (hl : 1 / 3 < s) (hu : s < 3 / 8)
    (he : P (s - 2 / 9) = 1 / 72) : 1 / 72 ≤ P (1 / 8) := by
  have hp : 0 < P (s - 2 / 9) := by linarith
  obtain ⟨X⟩ := A10.exists_prefixDonor hP (by linarith [hl]) hp
  have hspan := X.span
  have hw : X.b - 1 / 9 < 3 * P (s - 2 / 9) := by linarith [X.b_le, hu]
  have hdk : X.d * X.k ≤ 2 := by
    by_contra! h
    have h₃ : (3 : ℝ) ≤ X.d * (X.k : ℝ) := by exact_mod_cast h
    linarith [mul_le_mul_of_nonneg_right h₃ hp.le]
  have hd := (Nat.le_mul_of_pos_right X.d X.k_pos).trans hdk
  have hk := (Nat.le_mul_of_pos_left X.k X.d_pos).trans hdk
  have hd₀ := X.d_pos
  have hk₀ := X.k_pos
  rw [← he, X.mass_eq]
  apply profile_monotone hP.toIsProfile
  by_contra! hb
  have hd₂ : X.d ∣ 2 := by interval_cases X.d <;> decide
  apply X.no_straddle_of_dvd hP (h := 8) (by omega) (hd₂.trans (by decide))
    (h60.mono fun _ hn => hd₂.trans ((by decide : 2 ∣ 60).trans hn))
  interval_cases hD : X.d <;> interval_cases hK : X.k <;>
    norm_num [A10.PrefixDonor.left, A10.PrefixDonor.right, hD, hK, he] at hspan ⊢ <;>
    constructor <;> linarith

/-- The pair and mixed bounds force equality in the bottom donor bound.
Tripling the resulting full prefix contradicts the gap above the cutoff. -/
theorem long_third_high (D : LongThirdData U S P a s) (hl : 1 / 9 ≤ a) (hu : a ≤ 1 / 8)
    (hc : WindowPairCap P a) (ht : 2 * windowMass P a s + windowMass P a (s - a) ≤ a) :
    False := by
  have hs := D.hl
  have hs' := D.hu
  have hpair := hc (s - a) (s - a) (by linarith) (by linarith) (by linarith)
  have h60 := D.hS.mono fun _ hn => (by decide : 60 ∣ 420).trans hn.1
  have hbot := Row17.lowerBottom_cap (t := s - 2 * a) D.hP h60 hu (by linarith) (by linarith)
  unfold windowMass at ht hpair
  rw [show s - a - a = s - 2 * a by linarith] at ht hpair
  have ha : a = 1 / 9 := by linarith [D.hm]
  subst a
  have he := long_third_eighth D.hP h60 hs hs' (by
    rw [show s - 2 / 9 = s - 2 * (1 / 9) by linarith]
    linarith [D.hm])
  have hz := profileZeroBelowScale U S P (1 / 9) D.hP.toIsProfile D.hP.scale _ le_rfl
  have hsub := profile_sub_le D.hP.toIsProfile (show 1 / 9 ≤ s / 3 by linarith)
  have hzero : ∀ᶠ n in U, 0 ∈ S n := Eventually.of_forall fun n => (S n).zero_mem
  have h₀ : Tendsto (fun n : ℕ => ((0 : ℕ) : ℝ) / n) U (𝓝 0) := by simp
  have him := seven_ramp_image (x := fun _ => 0) D.hP hzero h₀ (by norm_num : 0 < 3)
    (by linarith) (show s / 3 ≤ 1 / 8 by linarith)
  norm_num at him
  rw [show 3 * (s / 3) = s by linarith] at him
  linarith [D.hm, D.hb]

end Erdos361.Reciprocal
