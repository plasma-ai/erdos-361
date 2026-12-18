module

import all Erdos361.Exact.FinalModEleven
public import Erdos361.UpperBound.General.Labels
public import Erdos361.UpperBound.Shared.Basic
public import Erdos361.UpperBound.Rows.T7.WindowLev
import Erdos361.UpperBound.General.LevConductor
import Erdos361.UpperBound.General.OrderEightConductor
import Erdos361.UpperBound.General.OrderNineConductor
import Erdos361.UpperBound.General.PhaseEnvelope
import Erdos361.UpperBound.General.PrimeConductorCertificate
import Erdos361.UpperBound.General.TerminalPairs
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Shared.Lev
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public import Erdos361.Exact.FifthsBridgePrime
import all Erdos361.UpperBound.Rows.Row23.Small

/-! # The first ramp at small minima, including scale zero -/

@[expose] public section

open Filter MeasureTheory Set Topology

namespace Erdos361.Reciprocal

open Row23

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

def FifthsBridgeExclusions (U : Ultrafilter ℕ) (S : ℕ → AddSubmonoid ℕ) (s : ℝ) : Prop :=
    (¬ LabelTail U S 8 0 (1 - 2 * s)) ∧ (¬ LabelTail U S 9 0 (2 / 7)) ∧
      (¬ LabelTail U S 11 0 (1 - 2 * s)) ∧ (¬ LabelTail U S 13 0 ((3 - 4 * s) / 11))

set_option maxHeartbeats 600000 in
theorem fifths_bridge_exclusions (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hs₀ : 21 / 50 ≤ s) (hs₁ : s ≤ 71 / 168) (heq : P s = (5 * s - 1) / 11)
    (h₁₁ : ¬ LabelTail U S 11 0 (1 - 2 * s)) : FifthsBridgeExclusions U S s := by
  have hB : (5 * s - 1) / 11 - 1 / 100000 < P s := by linarith
  refine ⟨fun htail => ?_, fun htail => ?_, h₁₁, ?_⟩
  · -- Order eight: the target label is `4`.
    obtain ⟨b, hb⟩ := eventually_targetLabel U 8
    have hb₀ := targetLabel_ne_zero hP hb (by linarith) htail
    have hbcast : (b.cast : ZMod 4) = 0 := by
      obtain ⟨n, hbn, hdn⟩ := (hb.and h420).exists
      rw [← hbn, ZMod.cast_natCast (by decide : 4 ∣ 8)]
      exact (ZMod.natCast_eq_zero_iff n 4).mpr ((by decide : 4 ∣ 420).trans hdn)
    have hcases : ∀ b : ZMod 8, b ≠ 0 → (b.cast : ZMod 4) = 0 → b = 4 := by
      decide +kernel
    obtain ⟨μ, lam, hL⟩ := exists_labelProfile U (S := S) (s := s) (by linarith) 8
    have h := profile_le_of_orderEightConductor Shared.sumsetGrowth hP hL (by linarith)
      (hb.mono fun _ hn => hn.trans (hcases b hb₀ hbcast)) (by linarith) (by linarith) le_rfl
      htail
    linarith
  · -- Order nine: the zero label has a tail from `2/7`.
    obtain ⟨b, hb⟩ := eventually_targetLabel U 9
    have hb₀ := targetLabel_ne_zero hP hb (by linarith) htail
    have hbcast : (b.cast : ZMod 3) = 0 := by
      obtain ⟨n, hbn, hdn⟩ := (hb.and h420).exists
      rw [← hbn, ZMod.cast_natCast (by decide : 3 ∣ 9)]
      exact (ZMod.natCast_eq_zero_iff n 3).mpr ((by decide : 3 ∣ 420).trans hdn)
    have hcases : ∀ b : ZMod 9, b ≠ 0 → (b.cast : ZMod 3) = 0 → b = 3 ∨ b = 6 := by
      decide +kernel
    obtain ⟨μ, lam, hL⟩ := exists_labelProfile U (S := S) (s := s) (by linarith) 9
    refine hB.not_ge (profile_le_of_orderNineConductor Shared.sumsetGrowth hP hL (by linarith)
      (by linarith) hb (hcases b hb₀ hbcast) (by linarith) (by linarith) (by linarith) htail ?_)
    intro H k hkH
    rw [max_eq_right (show (0 : ℝ) ≤ 2 * s - 1 + 2 / 7 by linarith)]
    have hH : H ≤ 3 := by omega
    have hk : k ≤ 3 := by omega
    interval_cases H <;> interval_cases k <;>
      first | omega | (norm_num [orderNineWeightFloor]; linarith)
  · let _ : Fact (Nat.Prime 13) := ⟨by decide⟩
    intro h
    obtain ⟨μ, lam, hL⟩ := exists_labelProfile U (S := S) (s := s) (by linarith) 13
    have := (fifths_bridge_prime hP (Or.inr rfl) hL hs₀ hs₁ heq (by linarith)
      (by linarith) (fun _ => le_rfl) h).1
    omega

/-- The common Lev cost bounds the prefix at every height on the full ramp. -/
theorem fifths_bridge_lev {t : ℝ} (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (_hs₀ : 21 / 50 ≤ s) (hs₁ : s ≤ 71 / 168) (hex : FifthsBridgeExclusions U S s) :
    P t ≤ T7.windowLev t := by
  obtain ⟨h₈, h₉, h₁₁, h₁₃⟩ := hex
  apply T7.profile_le_windowLev_of_conductors hP h420
  intro d hd hd₁₅ hdiv
  interval_cases d <;> norm_num at hdiv
  · exact ⟨1 - 2 * s, by linarith, by norm_num; linarith, h₈⟩
  · exact ⟨2 / 7, by norm_num, by norm_num, h₉⟩
  · exact ⟨1 - 2 * s, by linarith, by norm_num; linarith, h₁₁⟩
  · exact ⟨(3 - 4 * s) / 11, by linarith, by norm_num; linarith, h₁₃⟩

/-- The short prefix through `1/2 - s` is bounded by the step-one Lev threshold. -/
private theorem fifths_bridge_prefix_le (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hs₀ : 21 / 50 ≤ s) (hs₁ : s ≤ 71 / 168) (hex : FifthsBridgeExclusions U S s) :
    P (1 / 2 - s) ≤ (2 * (1 / 2 - s) - 1 / 13) / 14 := by
  obtain ⟨h₈, h₉, h₁₁, h₁₃⟩ := hex
  apply profile_le_of_levConductors (D := 15) Shared.levLimitingBlock hP (by linarith)
    (by norm_num; linarith)
  intro d hd hd₁₅
  by_cases hdvd : d ∣ 420
  · have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
    refine ⟨1, 12, by norm_num; linarith, by norm_num; linarith, ?_,
      Or.inl ⟨rfl, h420.mono fun _ h => hdvd.trans h⟩⟩
    norm_num
    exact div_le_self (by linarith) hd'
  · interval_cases d <;> norm_num at hdvd
    · exact ⟨1 - 2 * s, 2, by norm_num; linarith, by norm_num; linarith,
        by norm_num; linarith, Or.inr h₈⟩
    · exact ⟨2 / 7, 3, by norm_num; linarith, by norm_num; linarith,
        by norm_num; linarith, Or.inr h₉⟩
    · exact ⟨1 - 2 * s, 2, by norm_num; linarith, by norm_num; linarith,
        by norm_num; linarith, Or.inr h₁₁⟩
    · exact ⟨(3 - 4 * s) / 11, 1, by norm_num; linarith, by norm_num; linarith,
        by norm_num; linarith, Or.inr h₁₃⟩

theorem fifths_bridge_small (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (ha₁ : a ≤ 1 / 400) (hs₀ : 21 / 50 ≤ s) (hs₁ : s ≤ 71 / 168)
    (heq : P s = (5 * s - 1) / 11) (hex : FifthsBridgeExclusions U S s) : False := by
  have h₉ := hex.2.1
  have hprefix := fifths_bridge_prefix_le hP h420 hs₀ hs₁ hex
  have hx := eventually_leastPositive_of_profile_pos hP.toIsProfile (show 0 < P s by linarith)
  have hpair := eventually_terminalPairCaps_ultrafilter (hx.mono fun _ hn => hn.2)
    (hx.mono fun _ hn => hn.1) hP.omits h420 h₉
  have hterminal := profile_le_of_terminalPairRows (χ := Row23.terminalPairCap) hP
    (s := s) (by linarith) (by linarith) hx
    (intervalIntegrable_const.add (Row23.terminalPairStep_integrable hs₀)) (by
      filter_upwards [hpair] with n hn u hu
      rw [Row23.terminalPairCap_eq]
      exact hn u (by linarith [hu.1]) hu.2)
  rw [Row23.integral_terminalPairCap hs₀] at hterminal
  linarith

end Erdos361.Reciprocal
