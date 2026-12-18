module

public import Erdos361.Exact.ZeroLabel
import Erdos361.Exact.ZeroAffine
import Erdos361.Exact.SevenProfile
import Erdos361.Exact.ElevenProfile
import Erdos361.UpperBound.Rows.Row16.Main
import Erdos361.UpperBound.Rows.Row20.Main
import Erdos361.UpperBound.Rows.Row21.Main
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Zero minimum scale on the ramps through three tenths

Equality at an interior cutoff propagates to three tenths. The
classification there forces a full residue class at the original
cutoff. On the two order-eleven pieces the competing interval case
would give a stretch of unit slope, which forces too much mass.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {s : ℝ}

/-- At zero minimum scale every competitive prefix inside the
order-seven piece through three tenths fills the multiples of seven. -/
theorem zero_seven_profile (hP : StandingProfile U S P 0)
    (hS : ∀ᶠ n in U, 60 ∣ n ∧ 0 < leastPositive (S n))
    (hs₀ : 31 / 120 < s) (hs₁ : s < 19 / 60) (hm : (2 * s - 1 / 6) / 7 ≤ P s) :
    ∃ μ lam : ZMod 7 → ℝ, LabelProfile U S s 7 μ lam ∧ μ 0 = s := by
  have hx := hS.mono fun _ h => h.2
  have hbound (u : ℝ) (hl : 31 / 120 ≤ u) (hu : u ≤ 19 / 60) :
      P u ≤ 2 / 7 * u + -(1 / 42) := by
    have h := (Row16.scaled_all hl hu).profile_le hP hS le_rfl (by linarith)
    linarith
  have hmass : 2 / 7 * s + -(1 / 42) ≤ P s := by linarith
  have ht : 13 / 210 ≤ P (3 / 10) := by
    rcases le_total s (3 / 10) with hs | hs
    · have h := zero_affine_right hP hx (by norm_num) hs₀
        (fun u hu hv => hbound u hu (hv.trans hs₁.le)) hmass hs
      linarith
    · have h := zero_affine_left hP hx hs₁
        (fun u hu hv => hbound u (hs₀.le.trans hu) hv) hmass (by norm_num) hs
      linarith
  obtain ⟨μ, lam, hL, heq⟩ := seven_profile hP le_rfl hx (hS.mono fun _ h => h.1) ht
  have h := hL.mass 0
  rw [heq] at h
  exact zero_label_full hP hx (by decide) (by norm_num) h (by linarith)

private theorem zero_eleven_full (hP : StandingProfile U S P 0)
    (hS : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (hm : 3 / 55 ≤ P (3 / 10)) (hs : 0 ≤ s) :
    ∃ μ lam : ZMod 11 → ℝ, LabelProfile U S s 11 μ lam ∧ μ 0 = s := by
  have hx := hS.mono fun _ h => h.2
  obtain ⟨heq, hband | hfull⟩ := eleven_profile hP hS hm
  · have hbound (u : ℝ) (hu : 1 / 11 ≤ u) (_ : u ≤ 1 / 10) :
        P u ≤ 1 * u + (P (1 / 11) - 1 / 11) := by
      linarith [Shared.profile_sub_le hP.toIsProfile hu]
    have h := zero_affine_right hP hx (by norm_num) (by norm_num) hbound
      (by linarith) (by norm_num : (1 : ℝ) / 10 ≤ 3 / 10)
    linarith [Shared.profile_nonneg hP.toIsProfile (1 / 11)]
  · exact zero_label_full hP hx (by decide) (by norm_num : (0 : ℝ) < 3 / 10) hfull hs

/-- On the left order-eleven piece the supporting line reaches
three tenths from below. -/
theorem zero_eleven_left (hP : StandingProfile U S P 0)
    (hS : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (hs₀ : 83 / 280 < s) (hs₁ : s ≤ 3 / 10) (hm : (3 * s - 3 / 10) / 11 ≤ P s) :
    ∃ μ lam : ZMod 11 → ℝ, LabelProfile U S s 11 μ lam ∧ μ 0 = s := by
  have hbound (u : ℝ) (hl : 83 / 280 ≤ u) (hu : u ≤ s) :
      P u ≤ 3 / 11 * u + -(3 / 110) := by
    have h := (Row20.scaled_all hl (hu.trans hs₁)).profile_le hP hS le_rfl (by linarith)
    unfold Row20.ramp at h
    linarith
  have h := zero_affine_right hP (hS.mono fun _ hn => hn.2) (by norm_num) hs₀ hbound
    (by linarith) hs₁
  exact zero_eleven_full hP hS (by linarith) (by linarith)

/-- On the right order-eleven piece the supporting line reaches
three tenths from above. -/
theorem zero_eleven_right (hP : StandingProfile U S P 0)
    (hS : ∀ᶠ n in U, 420 ∣ n ∧ 0 < leastPositive (S n))
    (hs₀ : 3 / 10 ≤ s) (hs₁ : s < 43 / 140) (hm : (4 * s - 3 / 5) / 11 ≤ P s) :
    ∃ μ lam : ZMod 11 → ℝ, LabelProfile U S s 11 μ lam ∧ μ 0 = s := by
  have hbound (u : ℝ) (hl : s ≤ u) (hu : u ≤ 43 / 140) :
      P u ≤ 4 / 11 * u + -(3 / 55) := by
    have hrow := Row21.holds u (by norm_num; linarith) (by norm_num; linarith)
    have h := Shared.profileLeOfThreshold U S P 420 u _ hP.toIsProfile (by linarith)
      ((hS.mono fun _ hn => hn.1).and hP.omits) hrow
    norm_num at h
    linarith
  have h := zero_affine_left hP (hS.mono fun _ hn => hn.2) hs₁ hbound
    (by linarith) (by norm_num) hs₀
  exact zero_eleven_full hP hS (by linarith) (by linarith)

end Erdos361.Reciprocal
