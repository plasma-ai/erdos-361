module

public import Erdos361.UpperBound.General.JoinDonor
import Erdos361.UpperBound.General.JoinBlocks
import Erdos361.UpperBound.General.JoinParity
import Erdos361.UpperBound.General.JoinPeriods
import Erdos361.UpperBound.General.JoinStrips
import Erdos361.UpperBound.Shared.DonorPacking
import Erdos361.UpperBound.Shared.Lev
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

public import Erdos361.Exact.FifthsBridgeStrips
public import Erdos361.Exact.FifthsBridgeStrips
public import Erdos361.Exact.FifthsBridgeReflection
public import Erdos361.Exact.FifthsBridgeShoulder
public import Erdos361.Exact.FifthsBridgeClip
public import Erdos361.Exact.FifthsBridgeParity
public import Erdos361.Exact.FifthsBridgeTernary

/-! # Classification of the join at the switch -/

@[expose] public section

open Filter Topology

namespace Erdos361.Reciprocal

open Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

theorem fifths_bridge_join (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hB : P (59 / 140) = 1 / 10) (ha₁ : 7 / 60 ≤ a) (ha₂ : a < 37 / 280) :
    P (1 / 7) - P (1 / 8) = 1 / 56 := by
  have ha₀ : 0 < a := by linarith
  obtain ⟨-, hL, hp⟩ := fifths_bridge_join_entry hP h420 hB (by linarith) (by linarith) (by linarith)
  unfold shellVacancy at hL hp
  have hp₀ : 0 < P ((1 - 4 * a) / 3) := by linarith
  -- The donor's limiting maximum.
  obtain ⟨β, -, -, hβ⟩ := boundedTendsto U (fun n => (((donor (S n) n).sup id : ℕ) : ℝ) / n)
    0 1 (by
      filter_upwards [hP.le_atTop (eventually_gt_atTop 0)] with n hn
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      refine ⟨by positivity, (div_le_one hn').mpr ?_⟩
      have := donorSup_le_cutoff (S n) n
      unfold donorCutoff at this
      exact_mod_cast (show (donor (S n) n).sup id ≤ n by omega))
  -- The donor's eventual type.
  have hcard := donorCard_tendsto hP ha₀ (by linarith)
  have hext := donor_extrema hcard hp₀
  obtain ⟨d, j, ρ, -, -, -, -, hType, -⟩ := levLimitingBlock U (fun n => donor (S n) n)
    (fun n => leastPositive (S n)) (fun n => (donor (S n) n).sup id) _ a _ hP.le_atTop hext
    hcard hp₀ hP.scale (donorSpan_tendsto hP.scale hβ (hext.mono fun _ h => h.1))
  have ht : DonorType U S d j := hType.mono fun _ h => ⟨h.1, h.2.1⟩
  obtain ⟨hd, hj, hlo, -, hq⟩ := donorType_bounds hP ha₀ (by linarith) hp₀ ht hβ
  rcases le_or_gt 4 (d * j) with h4 | h4
  · have h4' : (4 : ℝ) ≤ d * j := by exact_mod_cast h4
    have := mul_le_mul_of_nonneg_right h4' hp₀.le
    exact (fifths_bridge_clip hP h420 hB ha₁ (by linarith) hβ h4 ht).elim
  have hd3 : d ≤ 3 := le_trans (Nat.le_mul_of_pos_right d hj) (by omega)
  have hj3 : j ≤ 3 := le_trans (Nat.le_mul_of_pos_left j hd) (by omega)
  interval_cases d <;> interval_cases j <;> simp only [Nat.reduceMul] at h4 <;> try omega
  · exact fifths_bridge_strips hP h420 hB ha₁ ha₂.le hβ ht
  · exact (fifths_bridge_reflection hP h420 hB ha₁ ha₂.le hβ ht).elim
  · exact (fifths_bridge_shoulder hP h420 hB ha₁ ha₂ hβ ht).elim
  · exact (fifths_bridge_parity hP h420 hB ha₁ ha₂ hβ ht).elim
  · exact (fifths_bridge_ternary hP h420 hB ha₁ ha₂ hβ ht).elim

end Erdos361.Reciprocal
