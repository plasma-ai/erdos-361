module

public import Erdos361.Exact.EighthJoinData
public import Erdos361.Exact.EighthPlateauMidBounds
public import Erdos361.UpperBound.General.ShortDonor
public import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.General.TypedRows
import Erdos361.UpperBound.Rows.Row4.Donor
import Erdos361.UpperBound.Rows.Row4.LargeTripleStepOneRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Fivefold and sixfold reflections at the switch at 23/60

For a step-one prefix with Lev parameter two or three, the double
occupies at least three times the prefix mass in a single window.
The paired window bounds the prefix left by the fivefold reflection.
-/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s b : ℝ}

/-- Split the reflected prefix at the earlier of t and the cutoff
paired with twice the donor maximum. -/
private theorem eighth_join_mid_five (D : EighthJoinData U S P a)
    (hc : WindowPairCap P a) (hb : 0 ≤ b) (hy : 0 ≤ (1 + a) / 2 - 2 * b)
    (hd : 3 * P (s - 2 * a) ≤ windowMass P a (2 * b)) (t : ℝ) (ht : 0 ≤ t) :
    P (1 - 5 * b) ≤ a / 2 - 3 * P (s - 2 * a) + P (t - a) +
      max 0 (1 - 5 * b - t) + max 0 (1 - 5 * b - ((1 + a) / 2 - 2 * b)) := by
  let z := (1 + a) / 2 - 2 * b
  have hpair := hc (2 * b) (min t z) (by linarith) (le_min ht hy)
    (by linarith only [show min t z ≤ (1 + a) / 2 - 2 * b from min_le_right _ _])
  have hmono := profile_monotone D.hP.toIsProfile (sub_le_sub (min_le_left t z) (le_refl a))
  have hgap := profile_sub_le_max D.hP.toIsProfile (min t z) (1 - 5 * b)
  unfold windowMass at hd hpair
  change _ ≤ _ + max 0 (1 - 5 * b - z)
  rcases min_choice t z with h | h
  · rw [h] at hgap hpair hmono
    linarith only [hgap, hpair, hd, hmono, le_max_left 0 (1 - 5 * b - z)]
  · rw [h] at hgap hpair hmono
    linarith only [hgap, hpair, hd, hmono, le_max_left 0 (1 - 5 * b - t)]

/-- Two estimates for each reflected interval give the four
inequalities used in the step-one comparison. -/
theorem eighth_join_mid_donor (D : EighthJoinData U S P a)
    (hs : s = 23 / 60) (hl : 1 / 9 ≤ a) (hu : a ≤ 1 / 8) (hc : WindowPairCap P a)
    {b : ℝ} {j : ℕ} {y : ℕ → ℕ} (hj : j = 2 ∨ j = 3) (hb : b ≤ s - 2 * a)
    (hp : 0 < P (s - 2 * a)) (hw : j * P (s - 2 * a) ≤ b - a)
    (hw' : b - a ≤ (j + 1) * P (s - 2 * a))
    (hblim : Tendsto (fun n => (y n : ℝ) / n) U (𝓝 b))
    (hspan : Tendsto (fun n => ((y n - leastPositive (S n) : ℕ) : ℝ) / n) U (𝓝 (b - a)))
    (hev : ∀ᶠ n in U, y n ∈ prefixMembers (S n) ⌊(s - 2 * a) * n⌋₊ ∧
      differenceStep (prefixMembers (S n) ⌊(s - 2 * a) * n⌋₊) (leastPositive (S n)) = 1 ∧
      leastPositive (S n) ∈ prefixMembers (S n) ⌊(s - 2 * a) * n⌋₊ ∧
      prefixMembers (S n) ⌊(s - 2 * a) * n⌋₊ ⊆ Finset.Icc (leastPositive (S n)) (y n)) :
    EighthDonorBounds a s b (P (s - 2 * a)) (windowMass P a s) (windowMass P a (s - a)) j := by
  have hm : P s = 1 / 12 := by rw [hs, D.hm]
  have h₅ := Row4.profile_sub_le_of_stepOne_reflection_affine D.hP hp hblim hspan hev
    (show j ≤ 5 by omega) hw hw' le_rfl le_rfl
  have h₆ := Row4.profile_sub_le_of_stepOne_reflection_affine D.hP hp hblim hspan hev
    (show j ≤ 6 by omega) hw hw' le_rfl le_rfl
  norm_num at h₅ h₆
  have hR₅ := profile_sub_le_max D.hP.toIsProfile (1 - 5 * a) s
  have hR₆ := profile_sub_le_max D.hP.toIsProfile (1 - 6 * a) (s - a)
  rw [show s - (1 - 5 * a) = s - 1 + 5 * a by linarith] at hR₅
  rw [show s - a - (1 - 6 * a) = s - 1 + 5 * a by linarith] at hR₆
  have hzero := profileZeroBelowScale U S P a D.hP.toIsProfile D.hP.scale
  have hw₂ : 2 * P (s - 2 * a) ≤ b - a :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast (show 2 ≤ j by omega)) hp.le).trans hw
  have hdouble := Row4.donorDouble D.hP (by linarith only [hs, hu]) hp (d := 1) le_rfl
    hblim hspan (hev.mono fun _ h => ⟨h.2.2.1, h.1, h.2.2.2⟩) (hev.mono fun _ h => h.2.1)
  simp only [Nat.cast_one, div_one, min_eq_left (show 3 * P (s - 2 * a) ≤
    P (s - 2 * a) + (b - a) by linarith only [hw₂])] at hdouble
  have hd : 3 * P (s - 2 * a) ≤ windowMass P a (2 * b) := by
    unfold windowMass
    exact hdouble.trans (sub_le_sub_left (profile_monotone D.hP.toIsProfile
      (show 2 * b - a ≤ 2 * a by linarith only [hb, hs, hl])) _)
  have hbound := eighth_join_mid_five D hc (by linarith only [hw₂, hp, hl])
    (by linarith only [hs, hb, hl]) hd
  unfold EighthDonorBounds windowMass
  rw [show s - a - a = s - 2 * a by linarith]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := profile_sub_le_max D.hP.toIsProfile (s - 2 * a) (1 - 6 * b)
    linarith only [h₆, hR₆, h]
  · have h := profile_sub_le_max D.hP.toIsProfile ((1 + a) / 2 - s) (1 - 6 * b)
    rw [show 1 - 6 * b - ((1 + a) / 2 - s) = 1 - 6 * b - (1 + a) / 2 + s by linarith] at h
    have hpair := hc s ((1 + a) / 2 - s) (by linarith only [hs])
      (by linarith only [hs, hl]) (by linarith)
    unfold windowMass at hpair
    rw [hzero _ (show (1 + a) / 2 - s - a ≤ a by linarith only [hs, hl])] at hpair
    linarith only [h₆, hR₆, h, hpair]
  · have h := hbound (2 * a) (by linarith only [hl])
    rw [hzero _ (show 2 * a - a ≤ a by linarith)] at h
    linarith only [h₅, hR₅, h, hm]
  · have h := hbound (s - a) (by linarith only [hs, hu])
    rw [show s - a - a = s - 2 * a by linarith,
      show 1 - 5 * b - (s - a) = 1 - 5 * b - s + a by linarith] at h
    linarith only [h₅, hR₅, h, hm]

end Erdos361.Reciprocal
