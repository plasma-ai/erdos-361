module

public import Erdos361.UpperBound.General.JoinDonor
import Erdos361.UpperBound.General.JoinStrips
public import Erdos361.UpperBound.General.ShortDonor
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Shared.DonorPacking
import Erdos361.UpperBound.Shared.Hits
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

public import Erdos361.Exact.FifthsBridgeStrips

/-! # Reflection for the donor of type (1,2) -/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

theorem fifths_bridge_reflection (hP : StandingProfile U S P a)
    (h420 : ∀ᶠ n in U, 420 ∣ n) (hB : P (59 / 140) = 1 / 10) (ha₁ : 7 / 60 ≤ a)
    (ha₂ : a ≤ 37 / 280) {β : ℝ}
    (hβ : Tendsto (fun n => (((donor (S n) n).sup id : ℕ) : ℝ) / n) U (𝓝 β)) :
    ¬ DonorType U S 1 2 := by
  intro hType
  obtain ⟨-, hL, hp⟩ := fifths_bridge_join_entry hP h420 hB (by linarith) (by linarith) (by linarith)
  have hp₀ : 0 < P ((1 - 4 * a) / 3) := by linarith
  obtain ⟨-, -, hlo, hhi, hq⟩ :=
    donorType_bounds hP (by linarith) (by linarith) hp₀ hType hβ
  have hw (h : ℕ) (hh : 4 ≤ h) := donorWord_omitted hP (by linarith) (by linarith) hp₀
    hType hβ (h := h) (γ := 0) (by omega) (Eventually.of_forall fun n => (S n).zero_mem)
    (tendsto_const_nhds.congr fun n => by simp)
    (Eventually.of_forall fun _ => Subsingleton.elim _ _)
  have h8 := hw 8 (by norm_num)
  have h7 := hw 7 (by norm_num)
  push_cast at h8 h7 hlo hhi
  set p := P ((1 - 4 * a) / 3)
  -- `Z₈ > 1` forces `A₈ ≥ 1`, and `A₇ < 1` forces `Z₇ ≤ 1`.
  have hA8 : 1 ≤ 4 * a + 4 * β - 6 * p := by rcases h8 with h8 | h8 <;> linarith
  have hZ7 : 4 * a + 3 * β + 6 * p ≤ 1 := by rcases h7 with h7 | h7 <;> linarith
  -- The words of lengths six and five each force a gap in the profile.
  set x := 1 - 4 * a - 2 * β - 6 * p
  set u := 1 - 2 * a - 4 * β + 6 * p
  set v := 1 - 4 * a - β - 6 * p
  set w := 1 - a - 4 * β + 6 * p
  have hxu : x < u := by linarith
  have hvw : v < w := by linarith
  have hPu : P u = p := by
    have hc := (exclusion U S P x u hP.toIsProfile hP.omits (by
      intro z ζ hz₁ hz₂ hz hzζ
      have h6 := donorWord_omitted hP (by linarith) (by linarith) hp₀ hType hβ
        (h := 6) (by decide) hz hzζ (Eventually.of_forall fun _ => Subsingleton.elim _ _)
      push_cast at h6
      rcases h6 with h | h <;> linarith)).2
    exact hP.toIsProfile.eq_of_const hxu hc (Set.right_mem_Icc.mpr hxu.le)
      ⟨by linarith, by linarith⟩
  have hPv : P v = P w := by
    have hc := (exclusion U S P v w hP.toIsProfile hP.omits (by
      intro z ζ hz₁ hz₂ hz hzζ
      have h5 := donorWord_omitted hP (by linarith) (by linarith) hp₀ hType hβ
        (h := 5) (by decide) hz hzζ (Eventually.of_forall fun _ => Subsingleton.elim _ _)
      push_cast at h5
      rcases h5 with h | h <;> linarith)).2
    exact hP.toIsProfile.eq_of_const hvw hc (Set.left_mem_Icc.mpr hvw.le)
      (Set.right_mem_Icc.mpr hvw.le)
  -- The two reflected intervals contain all remaining mass through the cutoff.
  let α₀ := v + p - 1 / 10
  obtain ⟨α, hαdef, hupper⟩ := exists_between (show α₀ < min u (1 - 3 * a - 59 / 140) by
    unfold α₀
    exact lt_min (by linarith) (by linarith))
  unfold α₀ at hαdef
  obtain ⟨hα₁, hα₂⟩ := lt_min_iff.mp hupper
  set r := 1 - 3 * a with hrdef
  obtain ⟨homit, hlim⟩ := omittedPeriodMultiple hP
    (leastPositive_actualPeriod hP (by linarith)) 3
  have hpair : (P v - P α) + (P (r - α) - P (r - v)) ≤ v - α := by
    rw [show r = 2 * (r / 2) by ring]
    apply pairCountOmittedLimit hP.toIsProfile homit _ (by linarith) (by linarith)
    rw [show 2 * (r / 2) = r by ring]
    simpa only [Nat.cast_ofNat, Int.cast_sub, Int.cast_mul] using hlim
  have hα := profile_monotone hP.toIsProfile (show α ≤ u by linarith)
  have hs := profile_monotone hP.toIsProfile (show 59 / 140 ≤ r - α by linarith)
  have hw' := profile_monotone hP.toIsProfile (show r - v ≤ w by linarith)
  linarith

end Erdos361.Reciprocal
