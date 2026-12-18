module

public import Erdos361.UpperBound.Rows.Row21.BridgeHoles
public import Erdos361.UpperBound.Rows.Row21.LeftGrowth
import Erdos361.Certificates.Row26Left.GrowthDonorData
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The translated donor after unbounded doubling in the Row 21 bridge -/

@[expose] public section

open Filter

namespace Erdos361.Row21

open Shared Certificates Certificates.LevBranches

private def bridgeBox : Box where
  s0 := NQ.ofFrac 3 10
  s1 := NQ.ofFrac 7 23
  a0 := NQ.ofFrac 4 75
  a1 := NQ.ofFrac 7 115
  clip := [row (nat 6) (nat 0) (neg 15) (nat 0) (nat 1),
    row (neg 1) (nat 0) (nat 5) (nat 0) (nat 0)]
  rate := SQ.ofNQ (NQ.ofFrac 7 8)
  slope := SQ.ofNQ (NQ.ofFrac 4 11)
  intercept := SQ.negate (SQ.ofNQ (NQ.ofFrac 3 55))
  top0 := nat 0
  topS := nat 1
  topA := neg 4
  divisor := 420
  hmax := 18
  stepped := true
  dropEight := false

private theorem bridge_extra : bridgeBox.extraOK = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem bridge_steps : ∀ d ∈ List.range' 1 15,
    (List.range' 1 (15 / d)).all (Row26Left.unitGrowthFamily bridgeBox d) = true := by
  intro d hd
  obtain ⟨h₁, h₂⟩ := List.mem_range'_1.mp hd
  interval_cases d <;> decide +kernel

/-- The whole bridge polygon leaves the unit-step bracket at arities 16 and 17.
The reflected holes of that same donor then force the row bound. -/
theorem bridgePrefix : BridgePrefix := by
  intro U S P a s hP hD hs₀ hs₁ ha₀ ha₁ hex
  by_contra! hscore
  let t := s - 4 * a
  have ht : 0 ≤ t := by dsimp [t]; linarith
  have hp : 0 < P t := by
    unfold bound at hscore
    change _ < 7 * a / 8 + P t at hscore
    linarith only [hscore, hs₀, ha₁]
  obtain ⟨b, d, k, ρ, hd, hk, hb, hlo, hhi, hfill⟩ := Row26.growth_donor_fill hP ht hp
  have hlev (h : ℕ) (hh : 2 * k ≤ h) (hdD : d ∣ bridgeBox.divisor) (hdh : d ∣ h) :
      1 ≤ levL d k h b a (P t) ∨ levU d k h b a (P t) ≤ 1 := by
    by_contra! h
    have hbad := hfill _ hh 1 1 h.1 h.2
    obtain ⟨n, hfill, hnD, hn⟩ := (hbad.and (hD.and hP.omits)).exists
    apply hn (hfill n ?_ (by simp) (by simp))
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr (hdD.trans hnD),
      (ZMod.natCast_eq_zero_iff _ _).mpr hdh, zero_mul]
  have htop : bridgeBox.top s a = t := by
    norm_num [bridgeBox, Box.top, val_nat, val_neg, t]
    ring
  have hbase : ∀ r ∈ bridgeBox.base, r.Holds ![s, b, a, P t] := by
    intro r hr
    have ha₀' : (4 / 75 : ℝ) ≤ a := by linarith
    have ha₁' : a ≤ (7 / 115 : ℝ) := by linarith
    have hscore' : (4 * s - 3 / 5) / 11 < 7 * a / 8 + P t := hscore
    simp only [bridgeBox, Box.base, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [row_holds, val_nat, val_neg, SQ.val_negate, SQ.val_ofNQ, NQ.val_ofFrac] <;>
      first | exact ⟨by linarith, by linarith⟩ | linarith
  obtain ⟨rfl, rfl, hU, hL⟩ := Row26.unit_bracket_of_checked_box bridgeBox (fun _ => rfl)
    bridge_extra bridge_steps (by linarith) (by norm_num [bridgeBox]; linarith) hp.le hd hk
    (by simpa only [htop] using hb) hlo hhi hlev hbase
  have hfill' : Row26.LeftUnitFills U S a b (P t) := by
    intro h hh α β hα hβ
    filter_upwards [hfill h (by omega) α β hα hβ] with n hn z hz₁ hz₂
    exact hn z (Subsingleton.elim _ _) hz₁ hz₂
  exact hex.not_ge (bridge_holes hP hfill' hs₀ hs₁ hb (by simpa using hlo) hU hL hscore)

end Erdos361.Row21
