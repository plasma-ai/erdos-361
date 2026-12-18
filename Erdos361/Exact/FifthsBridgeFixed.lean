module

public import Erdos361.UpperBound.General.Labels
public import Erdos361.UpperBound.Rows.T7.WindowLev
public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.General.LevConductor
import Erdos361.UpperBound.General.OrderEightConductor
import Erdos361.UpperBound.General.OrderNineConductor
import Erdos361.UpperBound.General.PhaseEnvelope
import Erdos361.UpperBound.General.PrimeConductorCertificate
import Erdos361.UpperBound.General.SaturatedPairOrderNine
import Erdos361.UpperBound.General.TerminalPairs
import Erdos361.UpperBound.General.Windows
import Erdos361.UpperBound.Shared.Lev
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public import Erdos361.Exact.FifthsBridgePrime
import all Erdos361.UpperBound.Rows.Row5.Small

/-! # Excluding the three short conductors at the fixed switch -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Row5

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

theorem fifths_bridge_fixed_exclusions (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (heq : P (59 / 140) = 1 / 10) :
    (¬ LabelTail U S 8 0 (11 / 70)) ∧ (¬ LabelTail U S 9 0 (2 / 7)) ∧
      (¬ LabelTail U S 13 0 (3 / 35)) := by
  have hB : 99999 / 1000000 < P (59 / 140) := by linarith
  refine ⟨fun htail => ?_, fun htail => ?_, ?_⟩
  · -- Order eight: the target label is `4`.
    obtain ⟨b, hb⟩ := eventually_targetLabel U 8
    have hb₀ := targetLabel_ne_zero hP hb (by linarith) htail
    have hbcast : (b.cast : ZMod 4) = 0 := by
      obtain ⟨n, hbn, hdn⟩ := (hb.and h420).exists
      rw [← hbn, ZMod.cast_natCast (by decide : 4 ∣ 8)]
      exact (ZMod.natCast_eq_zero_iff n 4).mpr ((by decide : 4 ∣ 420).trans hdn)
    have hcases : ∀ b : ZMod 8, b ≠ 0 → (b.cast : ZMod 4) = 0 → b = 4 := by
      decide +kernel
    obtain ⟨μ, lam, hL⟩ := exists_labelProfile U (S := S) (s := 59 / 140) (by linarith) 8
    have h := profile_le_of_orderEightConductor Shared.sumsetGrowth hP hL (by linarith)
      (hb.mono fun _ hn => hn.trans (hcases b hb₀ hbcast)) (by norm_num) (by norm_num) (by norm_num)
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
    obtain ⟨μ, lam, hL⟩ := exists_labelProfile U (S := S) (s := 59 / 140) (by linarith) 9
    refine hB.not_ge (profile_le_of_orderNineConductor Shared.sumsetGrowth hP hL (by linarith)
      (by linarith) hb (hcases b hb₀ hbcast) (by linarith) (by linarith) (by linarith) htail ?_)
    intro H k hkH
    rw [max_eq_right (show (0 : ℝ) ≤ 2 * (59 / 140) - 1 + 2 / 7 by linarith)]
    have hH : H ≤ 3 := by omega
    have hk : k ≤ 3 := by omega
    interval_cases H <;> interval_cases k <;> first | omega | norm_num [orderNineWeightFloor]
  · let _ : Fact (Nat.Prime 13) := ⟨by decide⟩
    intro h
    obtain ⟨μ, lam, hL⟩ := exists_labelProfile U (S := S) (s := 59 / 140) (by norm_num) 13
    have := (fifths_bridge_prime_bound hP (Or.inr rfl) hL (by norm_num) (by norm_num)
      (by omega) (by norm_num) (by norm_num)
      (fun _ => ⟨3 / 35, by norm_num, le_rfl, by norm_num, by linarith⟩) h).1
    omega

theorem fifths_bridge_fixed_lev {t : ℝ} (hP : StandingProfile U S P a) (h4620 : ∀ᶠ n in U, 4620 ∣ n)
    (hex : P (59 / 140) = 1 / 10) : P t ≤ T7.windowLev t := by
  have h420 := h4620.mono fun _ hn => (by decide : 420 ∣ 4620).trans hn
  obtain ⟨h₈, h₉, h₁₃⟩ := fifths_bridge_fixed_exclusions hP h420 hex
  apply T7.profile_le_windowLev_of_conductors hP h4620
  intro d hd hd₁₅ hdiv
  interval_cases d <;> norm_num at hdiv
  · exact ⟨11 / 70, by norm_num, by norm_num, h₈⟩
  · exact ⟨2 / 7, by norm_num, by norm_num, h₉⟩
  · exact ⟨3 / 35, by norm_num, by norm_num, h₁₃⟩

end Erdos361.Reciprocal
