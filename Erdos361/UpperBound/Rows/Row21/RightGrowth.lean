module

public import Erdos361.UpperBound.Rows.Row21.LeftGrowth
public import Erdos361.UpperBound.Rows.T5b.Lev
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Row 21 growth to the right of `7/23` -/

@[expose] public section

open Filter

namespace Erdos361.Row21

open Shared Certificates Certificates.LevBranches

private def rightBridgeBox : Box where
  s0 := NQ.ofFrac 7 23
  s1 := NQ.ofFrac 43 140
  a0 := NQ.ofFrac 19 345
  a1 := NQ.ofFrac 43 700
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

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem rightBridge_checks : rightBridgeBox.extraOK = true ∧
    ∀ d ∈ List.range' 1 15, rightBridgeBox.stepOK d = true := by
  refine ⟨by decide +kernel, fun d hd => ?_⟩
  obtain ⟨h₁, h₂⟩ := List.mem_range'_1.mp hd
  interval_cases d <;> decide +kernel

private theorem rightBridge_prefix {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {s a : ℝ} (hP : StandingProfile U S P a) (hD : ∀ᶠ n in U, 420 ∣ n)
    (hs₀ : 7 / 23 ≤ s) (hs₁ : s ≤ 43 / 140) (ha₀ : (6 * s - 1) / 15 ≤ a)
    (ha₁ : a ≤ s / 5) : 7 * a / 8 + P (s - 4 * a) ≤ bound s := by
  have htop : rightBridgeBox.top s a = s - 4 * a := by
    norm_num [rightBridgeBox, Box.top, val_nat, val_neg]
    ring
  have h := T5b.levScore rightBridge_checks.1 rightBridge_checks.2
    (by norm_num [rightBridgeBox, NQ.val_ofFrac]) rfl hP hD
    (by simpa [rightBridgeBox, NQ.val_ofFrac] using hs₀)
    (by simpa [rightBridgeBox, NQ.val_ofFrac] using hs₁)
    (by norm_num [rightBridgeBox, NQ.val_ofFrac]; linarith)
    (by norm_num [rightBridgeBox, NQ.val_ofFrac]; linarith)
    (by
      intro r hr b p
      simp only [rightBridgeBox, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> norm_num [row_holds, val_nat, val_neg] <;> linarith)
    (by rw [htop]; linarith) (by intro h; contradiction)
  rw [htop] at h
  norm_num [rightBridgeBox, SQ.val_ofNQ, SQ.val_negate, NQ.val_ofFrac] at h
  unfold bound
  linarith only [h]

/-- From the bridge to `63/1000`, the doubled windows and the short donor close the comparison. -/
theorem rightGrowth_profile {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}
    (hP : StandingProfile U S P a) (hD : ∀ᶠ n in U, 420 ∣ n) (hs₀ : 7 / 23 ≤ s)
    (hs₁ : s ≤ 43 / 140) (ha₀ : (6 * s - 1) / 15 ≤ a) (ha₁ : a ≤ 63 / 1000)
    (hd : WindowPairCapUpTo P a s) : P s ≤ bound s := by
  rcases le_total a (s / 5) with ha | ha
  · exact bridge_profile hP hD (by linarith) hs₁ le_rfl ha₀ ha hd
      (rightBridge_prefix hP hD hs₀ hs₁ ha₀ ha)
  · exact growthStrip_profile hP hD (by linarith) le_rfl ha (by linarith)
      (by unfold bound; linarith) hd

end Erdos361.Row21
