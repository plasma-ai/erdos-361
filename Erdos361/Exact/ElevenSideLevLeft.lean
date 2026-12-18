module

public import Erdos361.UpperBound.Rows.Row21.Basic
import Erdos361.Exact.ElevenSideLevStrict
import all Erdos361.UpperBound.Rows.Row21.PrefixScores
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Strict translated prefix comparisons on the left of seven twenty-thirds -/

@[expose] public section

open Filter

namespace Erdos361.Row21

open Shared Certificates Certificates.LevBranches

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem mixedFlat_strict_checks : mixedFlatBox.strictBox.extraOK = true ∧
    ∀ d ∈ List.range' 1 15, mixedFlatBox.strictBox.stepOK d = true := by
  refine ⟨by decide +kernel, fun d hd => ?_⟩
  obtain ⟨h₁, h₂⟩ := List.mem_range'_1.mp hd
  interval_cases d <;> decide +kernel

/-- The strict translated prefix comparison for the `mixedFlat` region. -/
theorem mixedFlat_prefix_lt {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {s a : ℝ} (hP : StandingProfile U S P a) (hD : ∀ᶠ n in U, 420 ∣ n)
    (hs₀ : 3 / 10 ≤ s) (hs₁ : s ≤ 7 / 23)
    (ha₀ : 33 / 800 ≤ a) (ha₁ : a ≤ 1 / 23)
    : (3 / 4 + 7 / 25 + 1 / 12) * a + P (s - 5 * a) < bound s := by
  have htop : mixedFlatBox.top s a = s - 5 * a := by
    norm_num [mixedFlatBox, Box.top, SQ.val_ofNQ, SQ.val_negate, NQ.val_ofFrac]; ring
  have h := T5b.levScoreStrict mixedFlat_strict_checks.1 mixedFlat_strict_checks.2
    (by norm_num [mixedFlatBox, NQ.val_ofFrac]) rfl hP hD
    (by simpa [mixedFlatBox, NQ.val_ofFrac] using hs₀)
    (by simpa [mixedFlatBox, NQ.val_ofFrac] using hs₁)
    (by simpa [mixedFlatBox, NQ.val_ofFrac] using ha₀)
    (by simpa [mixedFlatBox, NQ.val_ofFrac] using ha₁)
    (by simp [mixedFlatBox])
    (by rw [htop]; linarith)
    (by intro h; contradiction)
  rw [htop] at h
  norm_num [mixedFlatBox, SQ.val_ofNQ, SQ.val_negate, NQ.val_ofFrac] at h
  unfold bound
  linarith only [h]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem mixedTrim_strict_checks : mixedTrimBox.strictBox.extraOK = true ∧
    ∀ d ∈ List.range' 1 15, mixedTrimBox.strictBox.stepOK d = true := by
  refine ⟨by decide +kernel, fun d hd => ?_⟩
  obtain ⟨h₁, h₂⟩ := List.mem_range'_1.mp hd
  interval_cases d <;> decide +kernel

/-- The strict translated prefix comparison for the `mixedTrim` region. -/
theorem mixedTrim_prefix_lt {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {s a : ℝ} (hP : StandingProfile U S P a) (hD : ∀ᶠ n in U, 420 ∣ n)
    (hs₀ : 3 / 10 ≤ s) (hs₁ : s ≤ 7 / 23)
    (ha₀ : 33 / 800 ≤ a) (ha₁ : a ≤ 1 / 23)
    : (3 / 4 + 7 / 25 + 1 / 12) * a + (s - 1 / 4 - 5 * a / 4) + P (s - 5 * a) < bound s := by
  have htop : mixedTrimBox.top s a = s - 5 * a := by
    norm_num [mixedTrimBox, Box.top, SQ.val_ofNQ, SQ.val_negate, NQ.val_ofFrac]; ring
  have h := T5b.levScoreStrict mixedTrim_strict_checks.1 mixedTrim_strict_checks.2
    (by norm_num [mixedTrimBox, NQ.val_ofFrac]) rfl hP hD
    (by simpa [mixedTrimBox, NQ.val_ofFrac] using hs₀)
    (by simpa [mixedTrimBox, NQ.val_ofFrac] using hs₁)
    (by simpa [mixedTrimBox, NQ.val_ofFrac] using ha₀)
    (by simpa [mixedTrimBox, NQ.val_ofFrac] using ha₁)
    (by simp [mixedTrimBox])
    (by rw [htop]; linarith)
    (by intro h; contradiction)
  rw [htop] at h
  norm_num [mixedTrimBox, SQ.val_ofNQ, SQ.val_negate, NQ.val_ofFrac] at h
  unfold bound
  linarith only [h]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem fourWindow_strict_checks : fourWindowBox.strictBox.extraOK = true ∧
    ∀ d ∈ List.range' 1 15, fourWindowBox.strictBox.stepOK d = true := by
  refine ⟨by decide +kernel, fun d hd => ?_⟩
  obtain ⟨h₁, h₂⟩ := List.mem_range'_1.mp hd
  interval_cases d <;> decide +kernel

/-- The strict translated prefix comparison for the `fourWindow` region. -/
theorem fourWindow_prefix_lt {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {s a : ℝ} (hP : StandingProfile U S P a) (hD : ∀ᶠ n in U, 420 ∣ n)
    (hs₀ : 3 / 10 ≤ s) (hs₁ : s ≤ 7 / 23)
    (ha₀ : 1 / 23 ≤ a) (ha₁ : a ≤ 19 / 345)
    (hclip1 : -6 * s + 15 * a ≤ -1)
    : (3 / 4 + 2 / 11) * a + P (s - 4 * a) < bound s := by
  have htop : fourWindowBox.top s a = s - 4 * a := by
    norm_num [fourWindowBox, Box.top, SQ.val_ofNQ, SQ.val_negate, NQ.val_ofFrac]; ring
  have h := T5b.levScoreStrict fourWindow_strict_checks.1 fourWindow_strict_checks.2
    (by norm_num [fourWindowBox, NQ.val_ofFrac]) rfl hP hD
    (by simpa [fourWindowBox, NQ.val_ofFrac] using hs₀)
    (by simpa [fourWindowBox, NQ.val_ofFrac] using hs₁)
    (by simpa [fourWindowBox, NQ.val_ofFrac] using ha₀)
    (by simpa [fourWindowBox, NQ.val_ofFrac] using ha₁)
    (by
      intro r hr y p
      simp only [fourWindowBox, List.mem_cons, List.mem_nil_iff, or_false] at hr
      subst r;
        norm_num [row_holds, val_nat, NQ.val_ofFrac, SQ.val_ofNQ, SQ.val_negate]; linarith)
    (by rw [htop]; linarith)
    (by intro h; contradiction)
  rw [htop] at h
  norm_num [fourWindowBox, SQ.val_ofNQ, SQ.val_negate, NQ.val_ofFrac] at h
  unfold bound
  linarith only [h]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ninth_strict_checks : ninthBox.strictBox.extraOK = true ∧
    ∀ d ∈ List.range' 1 15, ninthBox.strictBox.stepOK d = true := by
  refine ⟨by decide +kernel, fun d hd => ?_⟩
  obtain ⟨h₁, h₂⟩ := List.mem_range'_1.mp hd
  interval_cases d <;> decide +kernel

/-- The strict translated prefix comparison for the `ninth` region. -/
theorem ninth_prefix_lt {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {s a : ℝ} (hP : StandingProfile U S P a) (hD : ∀ᶠ n in U, 420 ∣ n)
    (hs₀ : 3 / 10 ≤ s) (hs₁ : s ≤ 7 / 23)
    (ha₀ : 3 / 100 ≤ a) (ha₁ : a ≤ 7 / 207)
    (hclip1 : 12 * s - 59 * a ≤ 9 / 5) (hclip2 : -210 * s + 835 * a ≤ -37)
    : (15 / 11) * a + P (s - 6 * a) < bound s := by
  have htop : ninthBox.top s a = s - 6 * a := by
    norm_num [ninthBox, Box.top, SQ.val_ofNQ, SQ.val_negate, NQ.val_ofFrac]; ring
  have h := T5b.levScoreStrict ninth_strict_checks.1 ninth_strict_checks.2
    (by norm_num [ninthBox, NQ.val_ofFrac]) rfl hP hD
    (by simpa [ninthBox, NQ.val_ofFrac] using hs₀)
    (by simpa [ninthBox, NQ.val_ofFrac] using hs₁)
    (by simpa [ninthBox, NQ.val_ofFrac] using ha₀)
    (by simpa [ninthBox, NQ.val_ofFrac] using ha₁)
    (by
      intro r hr y p
      simp only [ninthBox, List.mem_cons, List.mem_nil_iff, or_false] at hr
      rcases hr with rfl | rfl <;>
        norm_num [row_holds, val_nat, NQ.val_ofFrac, SQ.val_ofNQ, SQ.val_negate] <;> linarith)
    (by rw [htop]; linarith)
    (fun _ => by rw [htop]; linarith)
  rw [htop] at h
  norm_num [ninthBox, SQ.val_ofNQ, SQ.val_negate, NQ.val_ofFrac] at h
  unfold bound
  linarith only [h]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem eighth_strict_checks : eighthBox.strictBox.extraOK = true ∧
    ∀ d ∈ List.range' 1 15, eighthBox.strictBox.stepOK d = true := by
  refine ⟨by decide +kernel, fun d hd => ?_⟩
  obtain ⟨h₁, h₂⟩ := List.mem_range'_1.mp hd
  interval_cases d <;> decide +kernel

/-- The strict translated prefix comparison for the `eighth` region. -/
theorem eighth_prefix_lt {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {s a : ℝ} (hP : StandingProfile U S P a) (hD : ∀ᶠ n in U, 420 ∣ n)
    (hs₀ : 3 / 10 ≤ s) (hs₁ : s ≤ 7 / 23)
    (ha₀ : 7 / 205 ≤ a) (ha₁ : a ≤ 7 / 184)
    (hclip1 : -210 * s + 730 * a ≤ -37)
    : (1 + 2 / 11 + 1 / 7) * a + P (s - 6 * a) < bound s := by
  have htop : eighthBox.top s a = s - 6 * a := by
    norm_num [eighthBox, Box.top, SQ.val_ofNQ, SQ.val_negate, NQ.val_ofFrac]; ring
  have h := T5b.levScoreStrict eighth_strict_checks.1 eighth_strict_checks.2
    (by norm_num [eighthBox, NQ.val_ofFrac]) rfl hP hD
    (by simpa [eighthBox, NQ.val_ofFrac] using hs₀)
    (by simpa [eighthBox, NQ.val_ofFrac] using hs₁)
    (by simpa [eighthBox, NQ.val_ofFrac] using ha₀)
    (by simpa [eighthBox, NQ.val_ofFrac] using ha₁)
    (by
      intro r hr y p
      simp only [eighthBox, List.mem_cons, List.mem_nil_iff, or_false] at hr
      subst r;
        norm_num [row_holds, val_nat, NQ.val_ofFrac, SQ.val_ofNQ, SQ.val_negate]; linarith)
    (by rw [htop]; linarith)
    (fun _ => by rw [htop]; linarith)
  rw [htop] at h
  norm_num [eighthBox, SQ.val_ofNQ, SQ.val_negate, NQ.val_ofFrac] at h
  unfold bound
  linarith only [h]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem seventhFlat_strict_checks : seventhFlatBox.strictBox.extraOK = true ∧
    ∀ d ∈ List.range' 1 15, seventhFlatBox.strictBox.stepOK d = true := by
  refine ⟨by decide +kernel, fun d hd => ?_⟩
  obtain ⟨h₁, h₂⟩ := List.mem_range'_1.mp hd
  interval_cases d <;> decide +kernel

/-- The strict translated prefix comparison for the `seventhFlat` region. -/
theorem seventhFlat_prefix_lt {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {s a : ℝ} (hP : StandingProfile U S P a) (hD : ∀ᶠ n in U, 420 ∣ n)
    (hs₀ : 3 / 10 ≤ s) (hs₁ : s ≤ 2409 / 8000)
    (ha₀ : 6 / 155 ≤ a) (ha₁ : a ≤ 39 / 1000)
    : (3 / 4 + 4 / 11) * a + P (s - 5 * a) < bound s := by
  have htop : seventhFlatBox.top s a = s - 5 * a := by
    norm_num [seventhFlatBox, Box.top, SQ.val_ofNQ, SQ.val_negate, NQ.val_ofFrac]; ring
  have h := T5b.levScoreStrict seventhFlat_strict_checks.1 seventhFlat_strict_checks.2
    (by norm_num [seventhFlatBox, NQ.val_ofFrac]) rfl hP hD
    (by simpa [seventhFlatBox, NQ.val_ofFrac] using hs₀)
    (by simpa [seventhFlatBox, NQ.val_ofFrac] using hs₁)
    (by simpa [seventhFlatBox, NQ.val_ofFrac] using ha₀)
    (by simpa [seventhFlatBox, NQ.val_ofFrac] using ha₁)
    (by simp [seventhFlatBox])
    (by rw [htop]; linarith)
    (fun _ => by rw [htop]; linarith)
  rw [htop] at h
  norm_num [seventhFlatBox, SQ.val_ofNQ, SQ.val_negate, NQ.val_ofFrac] at h
  unfold bound
  linarith only [h]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem seventhTrim_strict_checks : seventhTrimBox.strictBox.extraOK = true ∧
    ∀ d ∈ List.range' 1 15, seventhTrimBox.strictBox.stepOK d = true := by
  refine ⟨by decide +kernel, fun d hd => ?_⟩
  obtain ⟨h₁, h₂⟩ := List.mem_range'_1.mp hd
  interval_cases d <;> decide +kernel

/-- The strict translated prefix comparison for the `seventhTrim` region. -/
theorem seventhTrim_prefix_lt {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {s a : ℝ} (hP : StandingProfile U S P a) (hD : ∀ᶠ n in U, 420 ∣ n)
    (hs₀ : 3 / 10 ≤ s) (hs₁ : s ≤ 2409 / 8000)
    (ha₀ : 6 / 155 ≤ a) (ha₁ : a ≤ 39 / 1000)
    : (3 / 4 + 4 / 11) * a + (s - 1 / 4 - 5 * a / 4) + P (s - 5 * a) < bound s := by
  have htop : seventhTrimBox.top s a = s - 5 * a := by
    norm_num [seventhTrimBox, Box.top, SQ.val_ofNQ, SQ.val_negate, NQ.val_ofFrac]; ring
  have h := T5b.levScoreStrict seventhTrim_strict_checks.1 seventhTrim_strict_checks.2
    (by norm_num [seventhTrimBox, NQ.val_ofFrac]) rfl hP hD
    (by simpa [seventhTrimBox, NQ.val_ofFrac] using hs₀)
    (by simpa [seventhTrimBox, NQ.val_ofFrac] using hs₁)
    (by simpa [seventhTrimBox, NQ.val_ofFrac] using ha₀)
    (by simpa [seventhTrimBox, NQ.val_ofFrac] using ha₁)
    (by simp [seventhTrimBox])
    (by rw [htop]; linarith)
    (fun _ => by rw [htop]; linarith)
  rw [htop] at h
  norm_num [seventhTrimBox, SQ.val_ofNQ, SQ.val_negate, NQ.val_ofFrac] at h
  unfold bound
  linarith only [h]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem shiftedHighFlat_strict_checks : shiftedHighFlatBox.strictBox.extraOK = true ∧
    ∀ d ∈ List.range' 1 15, shiftedHighFlatBox.strictBox.stepOK d = true := by
  refine ⟨by decide +kernel, fun d hd => ?_⟩
  obtain ⟨h₁, h₂⟩ := List.mem_range'_1.mp hd
  interval_cases d <;> decide +kernel

/-- The strict translated prefix comparison for the `shiftedHighFlat` region. -/
theorem shiftedHighFlat_prefix_lt {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {s a : ℝ} (hP : StandingProfile U S P a) (hD : ∀ᶠ n in U, 420 ∣ n)
    (hs₀ : 3 / 10 ≤ s) (hs₁ : s ≤ 7 / 23)
    (ha₀ : 8 / 125 ≤ a) (ha₁ : a ≤ 327 / 5000)
    : s - 1 / 4 - 3 * a / 44 + P (1 / 2 - s - (3 / 2) * a) < bound s := by
  have htop : shiftedHighFlatBox.top s a = 1 / 2 - s - (3 / 2) * a := by
    norm_num [shiftedHighFlatBox, Box.top, SQ.val_ofNQ, SQ.val_negate, NQ.val_ofFrac]; ring
  have h := T5b.levScoreStrict shiftedHighFlat_strict_checks.1 shiftedHighFlat_strict_checks.2
    (by norm_num [shiftedHighFlatBox, NQ.val_ofFrac]) rfl hP hD
    (by simpa [shiftedHighFlatBox, NQ.val_ofFrac] using hs₀)
    (by simpa [shiftedHighFlatBox, NQ.val_ofFrac] using hs₁)
    (by simpa [shiftedHighFlatBox, NQ.val_ofFrac] using ha₀)
    (by simpa [shiftedHighFlatBox, NQ.val_ofFrac] using ha₁)
    (by simp [shiftedHighFlatBox])
    (by rw [htop]; linarith)
    (by intro h; contradiction)
  rw [htop] at h
  norm_num [shiftedHighFlatBox, SQ.val_ofNQ, SQ.val_negate, NQ.val_ofFrac] at h
  unfold bound
  linarith only [h]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem shiftedHighTrim_strict_checks : shiftedHighTrimBox.strictBox.extraOK = true ∧
    ∀ d ∈ List.range' 1 15, shiftedHighTrimBox.strictBox.stepOK d = true := by
  refine ⟨by decide +kernel, fun d hd => ?_⟩
  obtain ⟨h₁, h₂⟩ := List.mem_range'_1.mp hd
  interval_cases d <;> decide +kernel

/-- The strict translated prefix comparison for the `shiftedHighTrim` region. -/
theorem shiftedHighTrim_prefix_lt {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {s a : ℝ} (hP : StandingProfile U S P a) (hD : ∀ᶠ n in U, 420 ∣ n)
    (hs₀ : 3 / 10 ≤ s) (hs₁ : s ≤ 7 / 23)
    (ha₀ : 8 / 125 ≤ a) (ha₁ : a ≤ 327 / 5000)
    : s - 1 / 4 - 3 * a / 44 + (s - 2 * a - (1 + a) / 6) + P (1 / 2 - s - (3 / 2) * a) < bound s := by
  have htop : shiftedHighTrimBox.top s a = 1 / 2 - s - (3 / 2) * a := by
    norm_num [shiftedHighTrimBox, Box.top, SQ.val_ofNQ, SQ.val_negate, NQ.val_ofFrac]; ring
  have h := T5b.levScoreStrict shiftedHighTrim_strict_checks.1 shiftedHighTrim_strict_checks.2
    (by norm_num [shiftedHighTrimBox, NQ.val_ofFrac]) rfl hP hD
    (by simpa [shiftedHighTrimBox, NQ.val_ofFrac] using hs₀)
    (by simpa [shiftedHighTrimBox, NQ.val_ofFrac] using hs₁)
    (by simpa [shiftedHighTrimBox, NQ.val_ofFrac] using ha₀)
    (by simpa [shiftedHighTrimBox, NQ.val_ofFrac] using ha₁)
    (by simp [shiftedHighTrimBox])
    (by rw [htop]; linarith)
    (by intro h; contradiction)
  rw [htop] at h
  norm_num [shiftedHighTrimBox, SQ.val_ofNQ, SQ.val_negate, NQ.val_ofFrac] at h
  unfold bound
  linarith only [h]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem shiftedLowFlat_strict_checks : shiftedLowFlatBox.strictBox.extraOK = true ∧
    ∀ d ∈ List.range' 1 15, shiftedLowFlatBox.strictBox.stepOK d = true := by
  refine ⟨by decide +kernel, fun d hd => ?_⟩
  obtain ⟨h₁, h₂⟩ := List.mem_range'_1.mp hd
  interval_cases d <;> decide +kernel

/-- The strict translated prefix comparison for the `shiftedLowFlat` region. -/
theorem shiftedLowFlat_prefix_lt {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {s a : ℝ} (hP : StandingProfile U S P a) (hD : ∀ᶠ n in U, 420 ∣ n)
    (hs₀ : 3 / 10 ≤ s) (hs₁ : s ≤ 7 / 23)
    (ha₀ : 24 / 385 ≤ a) (ha₁ : a ≤ 327 / 5000)
    (hclip1 : (32 / 77) * s - a ≤ 24 / 385)
    : s - 1 / 4 - 3 * a / 44 + P (1 / 2 - s - (3 / 2) * a) < bound s := by
  have htop : shiftedLowFlatBox.top s a = 1 / 2 - s - (3 / 2) * a := by
    norm_num [shiftedLowFlatBox, Box.top, SQ.val_ofNQ, SQ.val_negate, NQ.val_ofFrac]; ring
  have h := T5b.levScoreStrict shiftedLowFlat_strict_checks.1 shiftedLowFlat_strict_checks.2
    (by norm_num [shiftedLowFlatBox, NQ.val_ofFrac]) rfl hP hD
    (by simpa [shiftedLowFlatBox, NQ.val_ofFrac] using hs₀)
    (by simpa [shiftedLowFlatBox, NQ.val_ofFrac] using hs₁)
    (by simpa [shiftedLowFlatBox, NQ.val_ofFrac] using ha₀)
    (by simpa [shiftedLowFlatBox, NQ.val_ofFrac] using ha₁)
    (by
      intro r hr y p
      simp only [shiftedLowFlatBox, List.mem_cons, List.mem_nil_iff, or_false] at hr
      subst r;
        norm_num [row_holds, val_nat, NQ.val_ofFrac, SQ.val_ofNQ, SQ.val_negate]; linarith)
    (by rw [htop]; linarith)
    (by intro h; contradiction)
  rw [htop] at h
  norm_num [shiftedLowFlatBox, SQ.val_ofNQ, SQ.val_negate, NQ.val_ofFrac] at h
  unfold bound
  linarith only [h]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem shiftedLowTrim_strict_checks : shiftedLowTrimBox.strictBox.extraOK = true ∧
    ∀ d ∈ List.range' 1 15, shiftedLowTrimBox.strictBox.stepOK d = true := by
  refine ⟨by decide +kernel, fun d hd => ?_⟩
  obtain ⟨h₁, h₂⟩ := List.mem_range'_1.mp hd
  interval_cases d <;> decide +kernel

/-- The strict translated prefix comparison for the `shiftedLowTrim` region. -/
theorem shiftedLowTrim_prefix_lt {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {s a : ℝ} (hP : StandingProfile U S P a) (hD : ∀ᶠ n in U, 420 ∣ n)
    (hs₀ : 3 / 10 ≤ s) (hs₁ : s ≤ 7 / 23)
    (ha₀ : 24 / 385 ≤ a) (ha₁ : a ≤ 327 / 5000)
    (hclip1 : (32 / 77) * s - a ≤ 24 / 385)
    : s - 1 / 4 - 3 * a / 44 + (s - 2 * a - (1 + a) / 6) + P (1 / 2 - s - (3 / 2) * a) < bound s := by
  have htop : shiftedLowTrimBox.top s a = 1 / 2 - s - (3 / 2) * a := by
    norm_num [shiftedLowTrimBox, Box.top, SQ.val_ofNQ, SQ.val_negate, NQ.val_ofFrac]; ring
  have h := T5b.levScoreStrict shiftedLowTrim_strict_checks.1 shiftedLowTrim_strict_checks.2
    (by norm_num [shiftedLowTrimBox, NQ.val_ofFrac]) rfl hP hD
    (by simpa [shiftedLowTrimBox, NQ.val_ofFrac] using hs₀)
    (by simpa [shiftedLowTrimBox, NQ.val_ofFrac] using hs₁)
    (by simpa [shiftedLowTrimBox, NQ.val_ofFrac] using ha₀)
    (by simpa [shiftedLowTrimBox, NQ.val_ofFrac] using ha₁)
    (by
      intro r hr y p
      simp only [shiftedLowTrimBox, List.mem_cons, List.mem_nil_iff, or_false] at hr
      subst r;
        norm_num [row_holds, val_nat, NQ.val_ofFrac, SQ.val_ofNQ, SQ.val_negate]; linarith)
    (by rw [htop]; linarith)
    (by intro h; contradiction)
  rw [htop] at h
  norm_num [shiftedLowTrimBox, SQ.val_ofNQ, SQ.val_negate, NQ.val_ofFrac] at h
  unfold bound
  linarith only [h]

end Erdos361.Row21
