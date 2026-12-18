module

public import Erdos361.UpperBound.Rows.Row21.Basic
import Erdos361.Exact.ElevenSideLevStrict
import all Erdos361.UpperBound.Rows.Row21.RightPrefixScores
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Strict translated prefix comparisons on the right of seven twenty-thirds -/

@[expose] public section

open Filter

namespace Erdos361.Row21

open Shared Certificates Certificates.LevBranches

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem tenthRight_strict_checks : tenthRightBox.strictBox.extraOK = true ∧
    ∀ d ∈ List.range' 1 15, tenthRightBox.strictBox.stepOK d = true := by
  refine ⟨by decide +kernel, fun d hd => ?_⟩
  obtain ⟨h₁, h₂⟩ := List.mem_range'_1.mp hd
  interval_cases d <;> decide +kernel

/-- The strict translated short-prefix comparison for the `tenthRight` region. -/
theorem tenthRight_prefix_lt {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {s a : ℝ} (hP : StandingProfile U S P a) (hD : ∀ᶠ n in U, 420 ∣ n)
    (hs₀ : 7 / 23 ≤ s) (hs₁ : s ≤ 43 / 140)
    (ha₀ : 7 / 253 ≤ a) (ha₁ : a ≤ 43 / 1400)
    (hclip₀ : a ≤ s / 10) (hclip₁ : 940 * a ≤ 210 * s - 37) :
    (5 / 4 + 4 / 11) * a + P (s - 7 * a) < bound s := by
  have htop : tenthRightBox.top s a = s - 7 * a := by
    norm_num [tenthRightBox, Box.top, SQ.val_ofNQ, SQ.val_negate, NQ.val_ofFrac, val_nat]
    ring
  have h := T5b.levScoreStrict tenthRight_strict_checks.1 tenthRight_strict_checks.2
    (by norm_num [tenthRightBox, NQ.val_ofFrac]) rfl hP hD
    (by simpa [tenthRightBox, NQ.val_ofFrac] using hs₀)
    (by simpa [tenthRightBox, NQ.val_ofFrac] using hs₁)
    (by simpa [tenthRightBox, NQ.val_ofFrac] using ha₀)
    (by simpa [tenthRightBox, NQ.val_ofFrac] using ha₁)
    (by
      intro r hr b p
      simp only [tenthRightBox, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;>
        norm_num [row_holds, val_nat, val_neg, SQ.val_ofNQ, SQ.val_negate, NQ.val_ofFrac] <;> linarith)
    (by rw [htop]; linarith)
    (fun _ => by rw [htop]; linarith)
  rw [htop] at h
  norm_num [tenthRightBox, SQ.val_ofNQ, SQ.val_negate, NQ.val_ofFrac] at h
  unfold bound
  linarith only [h]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ninthRight_strict_checks : ninthRightBox.strictBox.extraOK = true ∧
    ∀ d ∈ List.range' 1 15, ninthRightBox.strictBox.stepOK d = true := by
  refine ⟨by decide +kernel, fun d hd => ?_⟩
  obtain ⟨h₁, h₂⟩ := List.mem_range'_1.mp hd
  interval_cases d <;> decide +kernel

/-- The strict translated short-prefix comparison for the `ninthRight` region. -/
theorem ninthRight_prefix_lt {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {s a : ℝ} (hP : StandingProfile U S P a) (hD : ∀ᶠ n in U, 420 ∣ n)
    (hs₀ : 7 / 23 ≤ s) (hs₁ : s ≤ 43 / 140)
    (ha₀ : 142 / 4485 ≤ a) (ha₁ : a ≤ 59 / 1750)
    (hclip₀ : 8 * s - 39 * a ≤ 6 / 5) (hclip₁ : 25 * a ≤ 6 * s - 1) :
    (15 / 11) * a + P (s - 6 * a) < bound s := by
  have htop : ninthRightBox.top s a = s - 6 * a := by
    norm_num [ninthRightBox, Box.top, SQ.val_ofNQ, SQ.val_negate, NQ.val_ofFrac, val_nat]
    ring
  have h := T5b.levScoreStrict ninthRight_strict_checks.1 ninthRight_strict_checks.2
    (by norm_num [ninthRightBox, NQ.val_ofFrac]) rfl hP hD
    (by simpa [ninthRightBox, NQ.val_ofFrac] using hs₀)
    (by simpa [ninthRightBox, NQ.val_ofFrac] using hs₁)
    (by simpa [ninthRightBox, NQ.val_ofFrac] using ha₀)
    (by simpa [ninthRightBox, NQ.val_ofFrac] using ha₁)
    (by
      intro r hr b p
      simp only [ninthRightBox, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;>
        norm_num [row_holds, val_nat, val_neg, SQ.val_ofNQ, SQ.val_negate, NQ.val_ofFrac] <;> linarith)
    (by rw [htop]; linarith)
    (fun _ => by rw [htop]; linarith)
  rw [htop] at h
  norm_num [ninthRightBox, SQ.val_ofNQ, SQ.val_negate, NQ.val_ofFrac] at h
  unfold bound
  linarith only [h]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ninthTrimRight_strict_checks : ninthTrimRightBox.strictBox.extraOK = true ∧
    ∀ d ∈ List.range' 1 15, ninthTrimRightBox.strictBox.stepOK d = true := by
  refine ⟨by decide +kernel, fun d hd => ?_⟩
  obtain ⟨h₁, h₂⟩ := List.mem_range'_1.mp hd
  interval_cases d <;> decide +kernel

/-- The strict translated short-prefix comparison for the `ninthTrimRight` region. -/
theorem ninthTrimRight_prefix_lt {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {s a : ℝ} (hP : StandingProfile U S P a) (hD : ∀ᶠ n in U, 420 ∣ n)
    (hs₀ : 7 / 23 ≤ s) (hs₁ : s ≤ 43 / 140)
    (ha₀ : 142 / 4485 ≤ a) (ha₁ : a ≤ 59 / 1750)
    (hclip₀ : 8 * s - 39 * a ≤ 6 / 5) (hclip₁ : 25 * a ≤ 6 * s - 1) :
    (15 / 11) * a + (s - 1 / 4 - 7 * a / 4) + P (s - 6 * a) < bound s := by
  have htop : ninthTrimRightBox.top s a = s - 6 * a := by
    norm_num [ninthTrimRightBox, Box.top, SQ.val_ofNQ, SQ.val_negate, NQ.val_ofFrac, val_nat]
    ring
  have h := T5b.levScoreStrict ninthTrimRight_strict_checks.1 ninthTrimRight_strict_checks.2
    (by norm_num [ninthTrimRightBox, NQ.val_ofFrac]) rfl hP hD
    (by simpa [ninthTrimRightBox, NQ.val_ofFrac] using hs₀)
    (by simpa [ninthTrimRightBox, NQ.val_ofFrac] using hs₁)
    (by simpa [ninthTrimRightBox, NQ.val_ofFrac] using ha₀)
    (by simpa [ninthTrimRightBox, NQ.val_ofFrac] using ha₁)
    (by
      intro r hr b p
      simp only [ninthTrimRightBox, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;>
        norm_num [row_holds, val_nat, val_neg, SQ.val_ofNQ, SQ.val_negate, NQ.val_ofFrac] <;> linarith)
    (by rw [htop]; linarith)
    (fun _ => by rw [htop]; linarith)
  rw [htop] at h
  norm_num [ninthTrimRightBox, SQ.val_ofNQ, SQ.val_negate, NQ.val_ofFrac] at h
  unfold bound
  linarith only [h]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem sixRight_strict_checks : sixRightBox.strictBox.extraOK = true ∧
    ∀ d ∈ List.range' 1 15, sixRightBox.strictBox.stepOK d = true := by
  refine ⟨by decide +kernel, fun d hd => ?_⟩
  obtain ⟨h₁, h₂⟩ := List.mem_range'_1.mp hd
  interval_cases d <;> decide +kernel

/-- The strict translated short-prefix comparison for the `sixRight` region. -/
theorem sixRight_prefix_lt {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {s a : ℝ} (hP : StandingProfile U S P a) (hD : ∀ᶠ n in U, 420 ∣ n)
    (hs₀ : 7 / 23 ≤ s) (hs₁ : s ≤ 43 / 140)
    (ha₀ : 33 / 1000 ≤ a) (ha₁ : a ≤ 41 / 1000)
    (hclip₀ : 6 * s - 25 * a ≤ 1) (hclip₁ : 4 * s - 7 * a ≤ 1) :
    (1 + 2 / 11) * a + P (s - 5 * a) < bound s := by
  have htop : sixRightBox.top s a = s - 5 * a := by
    norm_num [sixRightBox, Box.top, SQ.val_ofNQ, SQ.val_negate, NQ.val_ofFrac, val_nat]
    ring
  have h := T5b.levScoreStrict sixRight_strict_checks.1 sixRight_strict_checks.2
    (by norm_num [sixRightBox, NQ.val_ofFrac]) rfl hP hD
    (by simpa [sixRightBox, NQ.val_ofFrac] using hs₀)
    (by simpa [sixRightBox, NQ.val_ofFrac] using hs₁)
    (by simpa [sixRightBox, NQ.val_ofFrac] using ha₀)
    (by simpa [sixRightBox, NQ.val_ofFrac] using ha₁)
    (by
      intro r hr b p
      simp only [sixRightBox, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · norm_num [row_holds, val_nat, val_neg]
        linarith only [hclip₀]
      · norm_num [row_holds, val_nat, val_neg]
        linarith only [hclip₁])
    (by rw [htop]; linarith)
    (by intro h; contradiction)
  rw [htop] at h
  norm_num [sixRightBox, SQ.val_ofNQ, SQ.val_negate, NQ.val_ofFrac] at h
  unfold bound
  linarith only [h]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem sevenRight_strict_checks : sevenRightBox.strictBox.extraOK = true ∧
    ∀ d ∈ List.range' 1 15, sevenRightBox.strictBox.stepOK d = true := by
  refine ⟨by decide +kernel, fun d hd => ?_⟩
  obtain ⟨h₁, h₂⟩ := List.mem_range'_1.mp hd
  interval_cases d <;> decide +kernel

/-- The strict translated short-prefix comparison for the `sevenRight` region. -/
theorem sevenRight_prefix_lt {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {s a : ℝ} (hP : StandingProfile U S P a) (hD : ∀ᶠ n in U, 420 ∣ n)
    (hs₀ : 7 / 23 ≤ s) (hs₁ : s ≤ 43 / 140)
    (ha₀ : 41 / 1000 ≤ a) (ha₁ : a ≤ 433 / 10000)
    (hclip₀ : 4 * s - 7 * a ≤ 1) :
    (7 / 6) * a + P (s - 5 * a) < bound s := by
  have htop : sevenRightBox.top s a = s - 5 * a := by
    norm_num [sevenRightBox, Box.top, SQ.val_ofNQ, SQ.val_negate, NQ.val_ofFrac, val_nat]
    ring
  have h := T5b.levScoreStrict sevenRight_strict_checks.1 sevenRight_strict_checks.2
    (by norm_num [sevenRightBox, NQ.val_ofFrac]) rfl hP hD
    (by simpa [sevenRightBox, NQ.val_ofFrac] using hs₀)
    (by simpa [sevenRightBox, NQ.val_ofFrac] using hs₁)
    (by simpa [sevenRightBox, NQ.val_ofFrac] using ha₀)
    (by simpa [sevenRightBox, NQ.val_ofFrac] using ha₁)
    (by
      intro r hr b p
      simp only [sevenRightBox, List.mem_cons, List.not_mem_nil, or_false] at hr
      subst r
      norm_num [row_holds, val_nat, val_neg]
      linarith only [hclip₀])
    (by rw [htop]; linarith)
    (by intro h; contradiction)
  rw [htop] at h
  norm_num [sevenRightBox, SQ.val_ofNQ, SQ.val_negate, NQ.val_ofFrac] at h
  unfold bound
  linarith only [h]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem sevenSixTrimRight_strict_checks : sevenSixTrimRightBox.strictBox.extraOK = true ∧
    ∀ d ∈ List.range' 1 15, sevenSixTrimRightBox.strictBox.stepOK d = true := by
  refine ⟨by decide +kernel, fun d hd => ?_⟩
  obtain ⟨h₁, h₂⟩ := List.mem_range'_1.mp hd
  interval_cases d <;> decide +kernel

/-- The strict translated short-prefix comparison for the `sevenSixTrimRight` region. -/
theorem sevenSixTrimRight_prefix_lt {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {s a : ℝ} (hP : StandingProfile U S P a) (hD : ∀ᶠ n in U, 420 ∣ n)
    (hs₀ : 7 / 23 ≤ s) (hs₁ : s ≤ 43 / 140)
    (ha₀ : 433 / 10000 ≤ a) (ha₁ : a ≤ 1 / 23)
    (hclip₀ : 19 * a ≤ 6 * s - 1) :
    (3 / 4 + 2 / 11 + 1 / 6) * a + (s - 1 / 6 - 19 * a / 6) + P (1 / 6 - 11 * a / 6) < bound s := by
  have htop : sevenSixTrimRightBox.top s a = 1 / 6 - 11 * a / 6 := by
    norm_num [sevenSixTrimRightBox, Box.top, SQ.val_ofNQ, SQ.val_negate, NQ.val_ofFrac]
    ring
  have h := T5b.levScoreStrict sevenSixTrimRight_strict_checks.1 sevenSixTrimRight_strict_checks.2
    (by norm_num [sevenSixTrimRightBox, NQ.val_ofFrac]) rfl hP hD
    (by simpa [sevenSixTrimRightBox, NQ.val_ofFrac] using hs₀)
    (by simpa [sevenSixTrimRightBox, NQ.val_ofFrac] using hs₁)
    (by simpa [sevenSixTrimRightBox, NQ.val_ofFrac] using ha₀)
    (by simpa [sevenSixTrimRightBox, NQ.val_ofFrac] using ha₁)
    (by
      intro r hr b p
      simp only [sevenSixTrimRightBox, List.mem_cons, List.not_mem_nil, or_false] at hr
      subst r
      norm_num [row_holds, val_nat, val_neg, SQ.val_ofNQ, SQ.val_negate, NQ.val_ofFrac]
      linarith only [hclip₀])
    (by rw [htop]; linarith)
    (by intro h; contradiction)
  rw [htop] at h
  norm_num [sevenSixTrimRightBox, SQ.val_ofNQ, SQ.val_negate, NQ.val_ofFrac] at h
  unfold bound
  linarith only [h]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem sevenDoubleTrimRight_strict_checks : sevenDoubleTrimRightBox.strictBox.extraOK = true ∧
    ∀ d ∈ List.range' 1 15, sevenDoubleTrimRightBox.strictBox.stepOK d = true := by
  refine ⟨by decide +kernel, fun d hd => ?_⟩
  obtain ⟨h₁, h₂⟩ := List.mem_range'_1.mp hd
  interval_cases d <;> decide +kernel

/-- The strict translated short-prefix comparison for the `sevenDoubleTrimRight` region. -/
theorem sevenDoubleTrimRight_prefix_lt {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {s a : ℝ} (hP : StandingProfile U S P a) (hD : ∀ᶠ n in U, 420 ∣ n)
    (hs₀ : 7 / 23 ≤ s) (hs₁ : s ≤ 43 / 140)
    (ha₀ : 1 / 23 ≤ a) (ha₁ : a ≤ 8 / 175)
    (hclip₀ : 5 * a ≤ 4 * s - 1) :
    (3 / 4 + 2 / 11 + 1 / 6) * a + (s - 1 / 4 - 5 * a / 4) + P (1 / 4 - 15 * a / 4) < bound s := by
  have htop : sevenDoubleTrimRightBox.top s a = 1 / 4 - 15 * a / 4 := by
    norm_num [sevenDoubleTrimRightBox, Box.top, SQ.val_ofNQ, SQ.val_negate, NQ.val_ofFrac]
    ring
  have h := T5b.levScoreStrict sevenDoubleTrimRight_strict_checks.1 sevenDoubleTrimRight_strict_checks.2
    (by norm_num [sevenDoubleTrimRightBox, NQ.val_ofFrac]) rfl hP hD
    (by simpa [sevenDoubleTrimRightBox, NQ.val_ofFrac] using hs₀)
    (by simpa [sevenDoubleTrimRightBox, NQ.val_ofFrac] using hs₁)
    (by simpa [sevenDoubleTrimRightBox, NQ.val_ofFrac] using ha₀)
    (by simpa [sevenDoubleTrimRightBox, NQ.val_ofFrac] using ha₁)
    (by
      intro r hr b p
      simp only [sevenDoubleTrimRightBox, List.mem_cons, List.not_mem_nil, or_false] at hr
      subst r
      norm_num [row_holds, val_nat, val_neg, SQ.val_ofNQ, SQ.val_negate, NQ.val_ofFrac]
      linarith)
    (by rw [htop]; linarith)
    (by intro h; contradiction)
  rw [htop] at h
  norm_num [sevenDoubleTrimRightBox, SQ.val_ofNQ, SQ.val_negate, NQ.val_ofFrac] at h
  unfold bound
  linarith only [h]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem fourWindowRight_strict_checks : fourWindowRightBox.strictBox.extraOK = true ∧
    ∀ d ∈ List.range' 1 15, fourWindowRightBox.strictBox.stepOK d = true := by
  refine ⟨by decide +kernel, fun d hd => ?_⟩
  obtain ⟨h₁, h₂⟩ := List.mem_range'_1.mp hd
  interval_cases d <;> decide +kernel

/-- The strict translated short-prefix comparison for the `fourWindowRight` region. -/
theorem fourWindowRight_prefix_lt {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {s a : ℝ} (hP : StandingProfile U S P a) (hD : ∀ᶠ n in U, 420 ∣ n)
    (hs₀ : 7 / 23 ≤ s) (hs₁ : s ≤ 43 / 140)
    (ha₀ : 1 / 23 ≤ a) (ha₁ : a ≤ 59 / 1050)
    (hclip₀ : a ≤ (6 * s - 1) / 15) (hclip₁ : (4 * s - 1) / 5 ≤ a) :
    (3 / 4 + 2 / 11) * a + P (s - 4 * a) < bound s := by
  have htop : fourWindowRightBox.top s a = s - 4 * a := by
    norm_num [fourWindowRightBox, Box.top, SQ.val_ofNQ, SQ.val_negate, NQ.val_ofFrac, val_nat]
    ring
  have h := T5b.levScoreStrict fourWindowRight_strict_checks.1 fourWindowRight_strict_checks.2
    (by norm_num [fourWindowRightBox, NQ.val_ofFrac]) rfl hP hD
    (by simpa [fourWindowRightBox, NQ.val_ofFrac] using hs₀)
    (by simpa [fourWindowRightBox, NQ.val_ofFrac] using hs₁)
    (by simpa [fourWindowRightBox, NQ.val_ofFrac] using ha₀)
    (by simpa [fourWindowRightBox, NQ.val_ofFrac] using ha₁)
    (by
      intro r hr b p
      simp only [fourWindowRightBox, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;>
        norm_num [row_holds, val_nat, val_neg, SQ.val_ofNQ, SQ.val_negate, NQ.val_ofFrac] <;> linarith)
    (by rw [htop]; linarith)
    (by intro h; contradiction)
  rw [htop] at h
  norm_num [fourWindowRightBox, SQ.val_ofNQ, SQ.val_negate, NQ.val_ofFrac] at h
  unfold bound
  linarith only [h]

end Erdos361.Row21
