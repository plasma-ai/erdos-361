module

public import Erdos361.UpperBound.Rows.Row6.O2DonorData
import Erdos361.Certificates.Cert8A.Rows
import Erdos361.UpperBound.General.TypedRows
import Erdos361.UpperBound.Rows.Row6.Mid
import Erdos361.UpperBound.Rows.Row6.O2HeavyDonor
import Erdos361.UpperBound.Rows.Row6.O2K3Growth
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Physical rows for the middle O2 step-two duals -/

@[expose] public section

open Filter

namespace Erdos361.Row6

open Shared

/-- The profile inequalities used by the four step-two recipes. -/
structure O2StepTwoRows (P : ℝ → ℝ) (a p w : ℝ) : Prop where
  zero : ∀ t : ℝ, t ≤ a → P t ≤ 0
  donor : ∀ t : ℝ, P t ≤ p + max 0 (t - (37 / 84 - 3 * a))
  site : ∀ u v : ℝ, P v - P u ≤ max 0 (v - u)
  translate : ∀ Y u v : ℝ, (Y = a ∨ Y = a + w) → 0 ≤ u → u ≤ v →
    P v - P u ≤ P (v + Y) - P (u + Y)
  growthOne : P (2 * a) - P (2 * a + w) ≤ -p
  growthTwo : P (2 * a) - P (2 * a + 2 * w) ≤ -(p + w / 2)
  pair : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v →
    windowMass P a u + windowMass P a v ≤ a / 2 + max 0 (u + v - (1 + a) / 2)
  triple : ∀ Y u v z : ℝ, (Y = a + w ∨ Y = 2 * a) → 0 ≤ u → 0 ≤ v → 0 ≤ z →
    windowMass P Y u + windowMass P Y v + windowMass P Y z ≤ Y + max 0 (u + v + z - 1 - Y)

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- Translate by an actual donor member, and measure twofold growth in the step-two lattice. -/
theorem o2_step_two_rows (hP : StandingProfile U S P a) (hclass : ∀ᶠ n in U, 4620 ∣ n)
    (ha₁ : 13 / 133 ≤ a) (D : O2Donor U S P a) (hd : D.d = 2) (hk : D.k = 1)
    (hp : 0 < P (37 / 84 - 3 * a)) (hexcess : 3 / 28 < P (37 / 84)) :
    O2StepTwoRows P a (P (37 / 84 - 3 * a)) (D.b - a) := by
  have ha : 0 < a := by linarith only [ha₁]
  have hspan := D.span
  have hspanHi := D.span_hi
  norm_num [hd, hk] at hspan hspanHi
  have hb : a < D.b := by linarith only [hspan, hp]
  have hb₁ : D.b < 1 := by linarith only [D.b_le, ha]
  have h420 := hclass.mono fun _ hn => (by norm_num : 420 ∣ 4620).trans hn
  have hy := D.actualPeriod ha
  have hx := leastPositive_actualPeriod hP ha
  have hy₂ : IsActualPeriod U S (fun n => 2 * leastPositive (S n)) (2 * a) := by
    simpa using Certificates.Cert8A.actualPeriod_mul hP ha (show 1 ≤ (2 : ℕ) by norm_num)
  have hstep := D.smallStep hP (by rw [hd]; norm_num)
  have hzero (t : ℝ) (ht : t ≤ a) := profileZeroBelowScale (U : Filter ℕ) S P a hP.toIsProfile hP.scale t ht
  refine ⟨fun t ht => (hzero t ht).le, ?_, profile_sub_le_max hP.toIsProfile, ?_, ?_, ?_,
    pairTrim hP hclass hexcess (by linarith only [ha₁]), ?_⟩
  · intro t
    linarith only [profile_sub_le_max hP.toIsProfile (37 / 84 - 3 * a) t]
  · intro Y u v hY hu huv
    rcases hY with rfl | rfl
    · simpa only [Nat.cast_one, one_mul] using growthLimit hP.toIsProfile hx (h := 1) le_rfl 1 hu huv
    · rw [show a + (D.b - a) = D.b by ring]
      simpa only [Nat.cast_one, one_mul] using growthLimit hP.toIsProfile hy (h := 1) le_rfl 1 hu huv
  · have hg := growthLimit hP.toIsProfile hx (h := 1) le_rfl 1 ha.le D.b_ge
    simp only [Nat.cast_one, one_mul] at hg
    rw [← D.mass_eq, hzero a le_rfl, sub_zero,
      show D.b + a = 2 * a + (D.b - a) by ring, show a + a = 2 * a by ring] at hg
    linarith only [hg]
  · have hg := o2_step_two_double_growth hP D hd hp (sub_le_iff_le_add.mpr hspanHi)
    rw [show 2 * D.b = 2 * a + 2 * (D.b - a) by ring] at hg
    linarith only [hg]
  · intro Y u v z hY hu hv hz
    rcases hY with rfl | rfl
    · rw [show a + (D.b - a) = D.b by ring]
      exact o2_trimmed_triple_above_donor hP h420 ha hb hb₁ hstep hy le_rfl hu hv hz
    · exact o2_trimmed_triple_above_donor hP h420 ha hb hb₁ hstep hy₂
        (by linarith only [ha₁, D.b_le]) hu hv hz

end Erdos361.Row6
