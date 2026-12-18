module

public import Erdos361.UpperBound.Rows.Row21.Basic
import all Erdos361.UpperBound.Rows.Row21.RightGrowth
import Erdos361.Exact.ElevenSideLevStrict
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The strict prefix comparison on the right of seven twenty-thirds -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Row21 Certificates Certificates.LevBranches

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem right_bridge_checks : rightBridgeBox.strictBox.extraOK = true ∧
    ∀ d ∈ List.range' 1 15, rightBridgeBox.strictBox.stepOK d = true := by
  refine ⟨by decide +kernel, fun d hd => ?_⟩
  obtain ⟨h₁, h₂⟩ := List.mem_range'_1.mp hd
  interval_cases d <;> decide +kernel

theorem eleven_side_right_bridge {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {s a : ℝ} (hP : StandingProfile U S P a) (hD : ∀ᶠ n in U, 420 ∣ n)
    (hs₀ : 7 / 23 ≤ s) (hs₁ : s ≤ 43 / 140) (ha₀ : (6 * s - 1) / 15 ≤ a)
    (ha₁ : a ≤ s / 5) : 7 * a / 8 + P (s - 4 * a) < bound s := by
  have htop : rightBridgeBox.top s a = s - 4 * a := by
    norm_num [rightBridgeBox, Box.top, val_nat, val_neg]
    ring
  have h := T5b.levScoreStrict (B := rightBridgeBox) right_bridge_checks.1 right_bridge_checks.2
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

end Erdos361.Reciprocal
