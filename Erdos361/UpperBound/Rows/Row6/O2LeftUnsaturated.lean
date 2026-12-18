module

public import Erdos361.UpperBound.Rows.Row6.O2LeftPhase
import Erdos361.Certificates.Cert8A.Rows
import Erdos361.UpperBound.General.TypedRows
import Erdos361.UpperBound.Rows.Row6.O2HeavyDonor
import Erdos361.UpperBound.Rows.Row6.O2K3Growth
import Erdos361.UpperBound.Rows.Row6.PairCap
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The unsaturated left O2 bound

The fourteen rows for parameter four and threshold seven have
zero positive parts on the entire left band. The eighth block's left endpoint
and the donor mass floor give the final affine comparison.
-/

@[expose] public section

open Filter

namespace Erdos361.Row6

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- The KR4 dual closes the whole unsaturated left band. -/
theorem profile_le_o2_left_unsaturated (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n in U, 4620 ∣ n) (ha₁ : 4633 / 50000 ≤ a) (ha₂ : a ≤ 2 / 21)
    (D : O2Donor U S P a) (hd : D.d = 1) (hU : O2LeftUnsaturated D) : P (37 / 84) ≤ 3 / 28 := by
  refine le_of_not_gt fun hexcess => ?_
  generalize hs : (37 / 84 : ℝ) = s at hexcess
  let b := D.b
  let p := P (s - 3 * a)
  have ha : 0 < a := by linarith only [ha₁]
  have hbp : b ≤ s - 3 * a := by simpa only [b, ← hs] using D.b_le
  have hp : 3 / 28 - a < p := by simpa only [p, ← hs] using hU.floor
  have hp₀ : 0 < p := by linarith only [hp, ha₂]
  have hd' : D.toPrefixDonor.d = 1 := hd
  have hk' : D.toPrefixDonor.k = 4 := hU.parameter
  have hspan : 4 * p ≤ b - a := by
    have h := D.span
    rw [hd', hk'] at h
    norm_num at h
    simpa only [b, p, ← hs] using h
  have hb : a < b := by linarith only [hspan, hp₀]
  have hblock : 1 ≤ 8 * a + 8 * (b - a) - 20 * p := by
    have h := hU.eight_above
    norm_num [A10.PrefixDonor.left, hd', hk'] at h
    simpa only [b, p, ← hs] using h
  have h420 := hclass.mono fun _ hn => (by norm_num : 420 ∣ 4620).trans hn
  have hy := D.actualPeriod ha
  have hy₂ : IsActualPeriod U S (fun n => 2 * leastPositive (S n)) (2 * a) := by
    simpa using Certificates.Cert8A.actualPeriod_mul hP ha (show 1 ≤ (2 : ℕ) by norm_num)
  have hstep := D.smallStep hP (by rw [hd]; norm_num)
  have hcap := leastWindowPairCap hP hclass (by rwa [hs]) (by linarith only [ha₁])
  have r0 : P a ≤ 0 :=
    (profileZeroBelowScale (U : Filter ℕ) S P a hP.toIsProfile hP.scale a le_rfl).le
  have r1 : P b ≤ p := by simpa only [b, p, ← hs] using D.mass_eq.symm.le
  have r2 : P (s - 3 * a) ≤ p := le_rfl
  have r3 := profile_sub_le hP.toIsProfile (show a + b ≤ s - 2 * a by linarith only [hbp])
  have r4 := profile_sub_le hP.toIsProfile (show 3 * a + b ≤ s by linarith only [hbp])
  have r5 := growthLimit hP.toIsProfile hy (h := 1) le_rfl 1 (bot := a) (top := s - 2 * a - b)
    ha.le (by linarith only [hbp])
  have r6 := growthLimit hP.toIsProfile hy (h := 1) le_rfl 1 (bot := b) (top := s - a - b)
    (by linarith only [ha, hb]) (by linarith only [hbp, ha₁, hs])
  simp only [Nat.cast_one, one_mul] at r5 r6
  rw [show s - 2 * a - b + b = s - 2 * a by ring] at r5
  rw [show s - a - b + b = s - a by ring, show b + b = 2 * b by ring] at r6
  have r7 : -(P (2 * b) - P (2 * a)) ≤ -(3 * p) := by
    have hw : 2 * p ≤ b - a := by linarith only [hp₀, hspan]
    simpa only [b, p, ← hs] using neg_le_neg (o2_step_one_double_growth hP D hd
      (by simpa only [p, ← hs] using hp₀) (by simpa only [b, p, ← hs] using hw))
  have r8 := hcap (3 * a) (s - 2 * a) (by linarith only [ha])
    (by linarith only [ha₂, hs]) (by linarith only [ha₂, hs])
  have r9 := hcap (s - b) (s - 2 * a) (by linarith only [ha, hbp])
    (by linarith only [ha₂, hs]) (by linarith only [hp, hspan, ha₂, hs])
  have r10 := hcap (s - a) (2 * a) (by linarith only [ha₂, hs])
    (by linarith only [ha]) (by linarith only [ha₂, hs])
  simp only [windowMass] at r8 r9 r10
  rw [show 3 * a - a = 2 * a by ring, show s - 2 * a - a = s - 3 * a by ring] at r8
  rw [show s - b - a = s - a - b by ring, show s - 2 * a - a = s - 3 * a by ring] at r9
  rw [show s - a - a = s - 2 * a by ring, show 2 * a - a = a by ring] at r10
  have hb₁ : b < 1 := by linarith only [ha, hbp, hs]
  have r11 := o2_trimmed_triple_above_donor hP h420 ha (b := b) hb hb₁ hstep (Y := b) hy le_rfl
    (u := a + b) (v := 3 * a + b) (w := 3 * a + b)
    (by linarith only [ha, hb]) (by linarith only [ha, hb]) (by linarith only [ha, hb])
  have r12 := o2_trimmed_triple_above_donor hP h420 ha (b := b) hb hb₁ hstep (Y := b) hy le_rfl
    (u := a + b) (v := s) (w := s)
    (by linarith only [ha, hb]) (by linarith only [hs]) (by linarith only [hs])
  have r13 := o2_trimmed_triple_above_donor hP h420 ha (b := b) hb hb₁ hstep hy₂
    (by linarith only [ha₁, hbp, hs]) (u := s - b) (v := 3 * a + b) (w := 3 * a + b)
    (by linarith only [ha, hbp]) (by linarith only [ha, hb]) (by linarith only [ha, hb])
  rw [max_eq_left (by linarith only [hbp, ha₂, hs]), add_zero] at r11
  rw [max_eq_left (by linarith only [ha₂, hs]), add_zero] at r12
  rw [max_eq_left (by linarith only [hbp, ha₂, hs]), add_zero] at r13
  simp only [windowMass] at r11 r12 r13
  rw [show a + b - b = a by ring, show 3 * a + b - b = 3 * a by ring] at r11
  rw [show a + b - b = a by ring] at r12
  rw [show s - b - 2 * a = s - 2 * a - b by ring, show 3 * a + b - 2 * a = a + b by ring] at r13
  have hbound : P s ≤ -(28 / 15) * a + (7 / 10) * s + p / 10 - 13 * (b - a) / 30 := by
    linear_combination (3 / 5 : ℝ) * r0 + (1 / 10 : ℝ) * r1 + (3 / 10 : ℝ) * r2 +
      (1 / 30 : ℝ) * r3 + (2 / 3 : ℝ) * r4 + (7 / 30 : ℝ) * r5 + (1 / 10 : ℝ) * r6 +
      (1 / 10 : ℝ) * r7 + (1 / 5 : ℝ) * r8 + (1 / 10 : ℝ) * r9 + (1 / 10 : ℝ) * r10 +
      (1 / 10 : ℝ) * r11 + (1 / 6 : ℝ) * r12 + (7 / 30 : ℝ) * r13
  linarith only [hbound, hblock, hp, ha₁, hs, hexcess]

end Erdos361.Row6
