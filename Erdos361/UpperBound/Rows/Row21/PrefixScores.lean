module

public import Erdos361.UpperBound.Rows.Row21.Basic
public import Erdos361.UpperBound.Rows.T5b.Lev
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Translated Lev scores for the left side of Row 21

The scale wedges, mixed shell, four-window shell and shifted strip each give a window score
plus a short prefix. The rows of `LevBranches` compare the whole affine region with the ramp.
The two branches of a positive-part trim use the same donor cutoff and separate affine scores.
-/

@[expose] public section

open Filter

namespace Erdos361.Row21

open Shared Certificates Certificates.LevBranches

private def mixedFlatBox : Box where
  s0 := NQ.ofFrac 3 10
  s1 := NQ.ofFrac 7 23
  a0 := NQ.ofFrac 33 800
  a1 := NQ.ofFrac 1 23
  clip := []
  rate := SQ.ofNQ (NQ.ofFrac 167 150)
  slope := SQ.ofNQ (NQ.ofFrac 4 11)
  intercept := SQ.negate (SQ.ofNQ (NQ.ofFrac 3 55))
  top0 := SQ.ofNQ (NQ.ofFrac 0 1)
  topS := SQ.ofNQ (NQ.ofFrac 1 1)
  topA := SQ.negate (SQ.ofNQ (NQ.ofFrac 5 1))
  divisor := 420
  hmax := 24
  stepped := true
  dropEight := false

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem mixedFlat_checks : mixedFlatBox.extraOK = true ∧
    ∀ d ∈ List.range' 1 15, mixedFlatBox.stepOK d = true := by
  refine ⟨by decide +kernel, fun d hd => ?_⟩
  obtain ⟨h₁, h₂⟩ := List.mem_range'_1.mp hd
  interval_cases d <;> decide +kernel

/-- The translated prefix comparison for the `mixedFlat` region. -/
theorem mixedFlat_prefix {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {s a : ℝ} (hP : StandingProfile U S P a) (hD : ∀ᶠ n in U, 420 ∣ n)
    (hs₀ : 3 / 10 ≤ s) (hs₁ : s ≤ 7 / 23)
    (ha₀ : 33 / 800 ≤ a) (ha₁ : a ≤ 1 / 23)
    : (3 / 4 + 7 / 25 + 1 / 12) * a + P (s - 5 * a) ≤ bound s := by
  have htop : mixedFlatBox.top s a = s - 5 * a := by
    norm_num [mixedFlatBox, Box.top, SQ.val_ofNQ, SQ.val_negate, NQ.val_ofFrac]; ring
  have h := T5b.levScore mixedFlat_checks.1 mixedFlat_checks.2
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

private def mixedTrimBox : Box where
  s0 := NQ.ofFrac 3 10
  s1 := NQ.ofFrac 7 23
  a0 := NQ.ofFrac 33 800
  a1 := NQ.ofFrac 1 23
  clip := []
  rate := SQ.negate (SQ.ofNQ (NQ.ofFrac 41 300))
  slope := SQ.negate (SQ.ofNQ (NQ.ofFrac 7 11))
  intercept := SQ.ofNQ (NQ.ofFrac 43 220)
  top0 := SQ.ofNQ (NQ.ofFrac 0 1)
  topS := SQ.ofNQ (NQ.ofFrac 1 1)
  topA := SQ.negate (SQ.ofNQ (NQ.ofFrac 5 1))
  divisor := 420
  hmax := 24
  stepped := true
  dropEight := false

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem mixedTrim_checks : mixedTrimBox.extraOK = true ∧
    ∀ d ∈ List.range' 1 15, mixedTrimBox.stepOK d = true := by
  refine ⟨by decide +kernel, fun d hd => ?_⟩
  obtain ⟨h₁, h₂⟩ := List.mem_range'_1.mp hd
  interval_cases d <;> decide +kernel

/-- The translated prefix comparison for the `mixedTrim` region. -/
theorem mixedTrim_prefix {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {s a : ℝ} (hP : StandingProfile U S P a) (hD : ∀ᶠ n in U, 420 ∣ n)
    (hs₀ : 3 / 10 ≤ s) (hs₁ : s ≤ 7 / 23)
    (ha₀ : 33 / 800 ≤ a) (ha₁ : a ≤ 1 / 23)
    : (3 / 4 + 7 / 25 + 1 / 12) * a + (s - 1 / 4 - 5 * a / 4) + P (s - 5 * a) ≤ bound s := by
  have htop : mixedTrimBox.top s a = s - 5 * a := by
    norm_num [mixedTrimBox, Box.top, SQ.val_ofNQ, SQ.val_negate, NQ.val_ofFrac]; ring
  have h := T5b.levScore mixedTrim_checks.1 mixedTrim_checks.2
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

private def fourWindowBox : Box where
  s0 := NQ.ofFrac 3 10
  s1 := NQ.ofFrac 7 23
  a0 := NQ.ofFrac 1 23
  a1 := NQ.ofFrac 19 345
  clip := [row (SQ.negate (SQ.ofNQ (NQ.ofFrac 6 1))) (nat 0) (SQ.ofNQ (NQ.ofFrac 15 1)) (nat 0) (SQ.negate (SQ.ofNQ (NQ.ofFrac 1 1)))]
  rate := SQ.ofNQ (NQ.ofFrac 41 44)
  slope := SQ.ofNQ (NQ.ofFrac 4 11)
  intercept := SQ.negate (SQ.ofNQ (NQ.ofFrac 3 55))
  top0 := SQ.ofNQ (NQ.ofFrac 0 1)
  topS := SQ.ofNQ (NQ.ofFrac 1 1)
  topA := SQ.negate (SQ.ofNQ (NQ.ofFrac 4 1))
  divisor := 420
  hmax := 23
  stepped := true
  dropEight := false

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem fourWindow_checks : fourWindowBox.extraOK = true ∧
    ∀ d ∈ List.range' 1 15, fourWindowBox.stepOK d = true := by
  refine ⟨by decide +kernel, fun d hd => ?_⟩
  obtain ⟨h₁, h₂⟩ := List.mem_range'_1.mp hd
  interval_cases d <;> decide +kernel

/-- The translated prefix comparison for the `fourWindow` region. -/
theorem fourWindow_prefix {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {s a : ℝ} (hP : StandingProfile U S P a) (hD : ∀ᶠ n in U, 420 ∣ n)
    (hs₀ : 3 / 10 ≤ s) (hs₁ : s ≤ 7 / 23)
    (ha₀ : 1 / 23 ≤ a) (ha₁ : a ≤ 19 / 345)
    (hclip1 : -6 * s + 15 * a ≤ -1)
    : (3 / 4 + 2 / 11) * a + P (s - 4 * a) ≤ bound s := by
  have htop : fourWindowBox.top s a = s - 4 * a := by
    norm_num [fourWindowBox, Box.top, SQ.val_ofNQ, SQ.val_negate, NQ.val_ofFrac]; ring
  have h := T5b.levScore fourWindow_checks.1 fourWindow_checks.2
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

private def ninthBox : Box where
  s0 := NQ.ofFrac 3 10
  s1 := NQ.ofFrac 7 23
  a0 := NQ.ofFrac 3 100
  a1 := NQ.ofFrac 7 207
  clip := [row (SQ.ofNQ (NQ.ofFrac 12 1)) (nat 0) (SQ.negate (SQ.ofNQ (NQ.ofFrac 59 1))) (nat 0) (SQ.ofNQ (NQ.ofFrac 9 5)),
    row (SQ.negate (SQ.ofNQ (NQ.ofFrac 210 1))) (nat 0) (SQ.ofNQ (NQ.ofFrac 835 1)) (nat 0) (SQ.negate (SQ.ofNQ (NQ.ofFrac 37 1)))]
  rate := SQ.ofNQ (NQ.ofFrac 15 11)
  slope := SQ.ofNQ (NQ.ofFrac 4 11)
  intercept := SQ.negate (SQ.ofNQ (NQ.ofFrac 3 55))
  top0 := SQ.ofNQ (NQ.ofFrac 0 1)
  topS := SQ.ofNQ (NQ.ofFrac 1 1)
  topA := SQ.negate (SQ.ofNQ (NQ.ofFrac 6 1))
  divisor := 420
  hmax := 33
  stepped := false
  dropEight := false

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem ninth_checks : ninthBox.extraOK = true ∧
    ∀ d ∈ List.range' 1 15, ninthBox.stepOK d = true := by
  refine ⟨by decide +kernel, fun d hd => ?_⟩
  obtain ⟨h₁, h₂⟩ := List.mem_range'_1.mp hd
  interval_cases d <;> decide +kernel

/-- The translated prefix comparison for the `ninth` region. -/
theorem ninth_prefix {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {s a : ℝ} (hP : StandingProfile U S P a) (hD : ∀ᶠ n in U, 420 ∣ n)
    (hs₀ : 3 / 10 ≤ s) (hs₁ : s ≤ 7 / 23)
    (ha₀ : 3 / 100 ≤ a) (ha₁ : a ≤ 7 / 207)
    (hclip1 : 12 * s - 59 * a ≤ 9 / 5) (hclip2 : -210 * s + 835 * a ≤ -37)
    : (15 / 11) * a + P (s - 6 * a) ≤ bound s := by
  have htop : ninthBox.top s a = s - 6 * a := by
    norm_num [ninthBox, Box.top, SQ.val_ofNQ, SQ.val_negate, NQ.val_ofFrac]; ring
  have h := T5b.levScore ninth_checks.1 ninth_checks.2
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

private def eighthBox : Box where
  s0 := NQ.ofFrac 3 10
  s1 := NQ.ofFrac 7 23
  a0 := NQ.ofFrac 7 205
  a1 := NQ.ofFrac 7 184
  clip := [row (SQ.negate (SQ.ofNQ (NQ.ofFrac 210 1))) (nat 0) (SQ.ofNQ (NQ.ofFrac 730 1)) (nat 0) (SQ.negate (SQ.ofNQ (NQ.ofFrac 37 1)))]
  rate := SQ.ofNQ (NQ.ofFrac 102 77)
  slope := SQ.ofNQ (NQ.ofFrac 4 11)
  intercept := SQ.negate (SQ.ofNQ (NQ.ofFrac 3 55))
  top0 := SQ.ofNQ (NQ.ofFrac 0 1)
  topS := SQ.ofNQ (NQ.ofFrac 1 1)
  topA := SQ.negate (SQ.ofNQ (NQ.ofFrac 6 1))
  divisor := 420
  hmax := 29
  stepped := false
  dropEight := false

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem eighth_checks : eighthBox.extraOK = true ∧
    ∀ d ∈ List.range' 1 15, eighthBox.stepOK d = true := by
  refine ⟨by decide +kernel, fun d hd => ?_⟩
  obtain ⟨h₁, h₂⟩ := List.mem_range'_1.mp hd
  interval_cases d <;> decide +kernel

/-- The translated prefix comparison for the `eighth` region. -/
theorem eighth_prefix {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {s a : ℝ} (hP : StandingProfile U S P a) (hD : ∀ᶠ n in U, 420 ∣ n)
    (hs₀ : 3 / 10 ≤ s) (hs₁ : s ≤ 7 / 23)
    (ha₀ : 7 / 205 ≤ a) (ha₁ : a ≤ 7 / 184)
    (hclip1 : -210 * s + 730 * a ≤ -37)
    : (1 + 2 / 11 + 1 / 7) * a + P (s - 6 * a) ≤ bound s := by
  have htop : eighthBox.top s a = s - 6 * a := by
    norm_num [eighthBox, Box.top, SQ.val_ofNQ, SQ.val_negate, NQ.val_ofFrac]; ring
  have h := T5b.levScore eighth_checks.1 eighth_checks.2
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

private def seventhFlatBox : Box where
  s0 := NQ.ofFrac 3 10
  s1 := NQ.ofFrac 2409 8000
  a0 := NQ.ofFrac 6 155
  a1 := NQ.ofFrac 39 1000
  clip := []
  rate := SQ.ofNQ (NQ.ofFrac 49 44)
  slope := SQ.ofNQ (NQ.ofFrac 4 11)
  intercept := SQ.negate (SQ.ofNQ (NQ.ofFrac 3 55))
  top0 := SQ.ofNQ (NQ.ofFrac 0 1)
  topS := SQ.ofNQ (NQ.ofFrac 1 1)
  topA := SQ.negate (SQ.ofNQ (NQ.ofFrac 5 1))
  divisor := 420
  hmax := 25
  stepped := false
  dropEight := false

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem seventhFlat_checks : seventhFlatBox.extraOK = true ∧
    ∀ d ∈ List.range' 1 15, seventhFlatBox.stepOK d = true := by
  refine ⟨by decide +kernel, fun d hd => ?_⟩
  obtain ⟨h₁, h₂⟩ := List.mem_range'_1.mp hd
  interval_cases d <;> decide +kernel

/-- The translated prefix comparison for the `seventhFlat` region. -/
theorem seventhFlat_prefix {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {s a : ℝ} (hP : StandingProfile U S P a) (hD : ∀ᶠ n in U, 420 ∣ n)
    (hs₀ : 3 / 10 ≤ s) (hs₁ : s ≤ 2409 / 8000)
    (ha₀ : 6 / 155 ≤ a) (ha₁ : a ≤ 39 / 1000)
    : (3 / 4 + 4 / 11) * a + P (s - 5 * a) ≤ bound s := by
  have htop : seventhFlatBox.top s a = s - 5 * a := by
    norm_num [seventhFlatBox, Box.top, SQ.val_ofNQ, SQ.val_negate, NQ.val_ofFrac]; ring
  have h := T5b.levScore seventhFlat_checks.1 seventhFlat_checks.2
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

private def seventhTrimBox : Box where
  s0 := NQ.ofFrac 3 10
  s1 := NQ.ofFrac 2409 8000
  a0 := NQ.ofFrac 6 155
  a1 := NQ.ofFrac 39 1000
  clip := []
  rate := SQ.negate (SQ.ofNQ (NQ.ofFrac 3 22))
  slope := SQ.negate (SQ.ofNQ (NQ.ofFrac 7 11))
  intercept := SQ.ofNQ (NQ.ofFrac 43 220)
  top0 := SQ.ofNQ (NQ.ofFrac 0 1)
  topS := SQ.ofNQ (NQ.ofFrac 1 1)
  topA := SQ.negate (SQ.ofNQ (NQ.ofFrac 5 1))
  divisor := 420
  hmax := 25
  stepped := false
  dropEight := false

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem seventhTrim_checks : seventhTrimBox.extraOK = true ∧
    ∀ d ∈ List.range' 1 15, seventhTrimBox.stepOK d = true := by
  refine ⟨by decide +kernel, fun d hd => ?_⟩
  obtain ⟨h₁, h₂⟩ := List.mem_range'_1.mp hd
  interval_cases d <;> decide +kernel

/-- The translated prefix comparison for the `seventhTrim` region. -/
theorem seventhTrim_prefix {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {s a : ℝ} (hP : StandingProfile U S P a) (hD : ∀ᶠ n in U, 420 ∣ n)
    (hs₀ : 3 / 10 ≤ s) (hs₁ : s ≤ 2409 / 8000)
    (ha₀ : 6 / 155 ≤ a) (ha₁ : a ≤ 39 / 1000)
    : (3 / 4 + 4 / 11) * a + (s - 1 / 4 - 5 * a / 4) + P (s - 5 * a) ≤ bound s := by
  have htop : seventhTrimBox.top s a = s - 5 * a := by
    norm_num [seventhTrimBox, Box.top, SQ.val_ofNQ, SQ.val_negate, NQ.val_ofFrac]; ring
  have h := T5b.levScore seventhTrim_checks.1 seventhTrim_checks.2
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

private def shiftedHighFlatBox : Box where
  s0 := NQ.ofFrac 3 10
  s1 := NQ.ofFrac 7 23
  a0 := NQ.ofFrac 8 125
  a1 := NQ.ofFrac 327 5000
  clip := []
  rate := SQ.negate (SQ.ofNQ (NQ.ofFrac 3 44))
  slope := SQ.negate (SQ.ofNQ (NQ.ofFrac 7 11))
  intercept := SQ.ofNQ (NQ.ofFrac 43 220)
  top0 := SQ.ofNQ (NQ.ofFrac 1 2)
  topS := SQ.negate (SQ.ofNQ (NQ.ofFrac 1 1))
  topA := SQ.negate (SQ.ofNQ (NQ.ofFrac 3 2))
  divisor := 420
  hmax := 15
  stepped := true
  dropEight := false

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem shiftedHighFlat_checks : shiftedHighFlatBox.extraOK = true ∧
    ∀ d ∈ List.range' 1 15, shiftedHighFlatBox.stepOK d = true := by
  refine ⟨by decide +kernel, fun d hd => ?_⟩
  obtain ⟨h₁, h₂⟩ := List.mem_range'_1.mp hd
  interval_cases d <;> decide +kernel

/-- The translated prefix comparison for the `shiftedHighFlat` region. -/
theorem shiftedHighFlat_prefix {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {s a : ℝ} (hP : StandingProfile U S P a) (hD : ∀ᶠ n in U, 420 ∣ n)
    (hs₀ : 3 / 10 ≤ s) (hs₁ : s ≤ 7 / 23)
    (ha₀ : 8 / 125 ≤ a) (ha₁ : a ≤ 327 / 5000)
    : s - 1 / 4 - 3 * a / 44 + P (1 / 2 - s - (3 / 2) * a) ≤ bound s := by
  have htop : shiftedHighFlatBox.top s a = 1 / 2 - s - (3 / 2) * a := by
    norm_num [shiftedHighFlatBox, Box.top, SQ.val_ofNQ, SQ.val_negate, NQ.val_ofFrac]; ring
  have h := T5b.levScore shiftedHighFlat_checks.1 shiftedHighFlat_checks.2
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

private def shiftedHighTrimBox : Box where
  s0 := NQ.ofFrac 3 10
  s1 := NQ.ofFrac 7 23
  a0 := NQ.ofFrac 8 125
  a1 := NQ.ofFrac 327 5000
  clip := []
  rate := SQ.negate (SQ.ofNQ (NQ.ofFrac 295 132))
  slope := SQ.negate (SQ.ofNQ (NQ.ofFrac 18 11))
  intercept := SQ.ofNQ (NQ.ofFrac 239 660)
  top0 := SQ.ofNQ (NQ.ofFrac 1 2)
  topS := SQ.negate (SQ.ofNQ (NQ.ofFrac 1 1))
  topA := SQ.negate (SQ.ofNQ (NQ.ofFrac 3 2))
  divisor := 420
  hmax := 15
  stepped := true
  dropEight := false

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem shiftedHighTrim_checks : shiftedHighTrimBox.extraOK = true ∧
    ∀ d ∈ List.range' 1 15, shiftedHighTrimBox.stepOK d = true := by
  refine ⟨by decide +kernel, fun d hd => ?_⟩
  obtain ⟨h₁, h₂⟩ := List.mem_range'_1.mp hd
  interval_cases d <;> decide +kernel

/-- The translated prefix comparison for the `shiftedHighTrim` region. -/
theorem shiftedHighTrim_prefix {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {s a : ℝ} (hP : StandingProfile U S P a) (hD : ∀ᶠ n in U, 420 ∣ n)
    (hs₀ : 3 / 10 ≤ s) (hs₁ : s ≤ 7 / 23)
    (ha₀ : 8 / 125 ≤ a) (ha₁ : a ≤ 327 / 5000)
    : s - 1 / 4 - 3 * a / 44 + (s - 2 * a - (1 + a) / 6) + P (1 / 2 - s - (3 / 2) * a) ≤ bound s := by
  have htop : shiftedHighTrimBox.top s a = 1 / 2 - s - (3 / 2) * a := by
    norm_num [shiftedHighTrimBox, Box.top, SQ.val_ofNQ, SQ.val_negate, NQ.val_ofFrac]; ring
  have h := T5b.levScore shiftedHighTrim_checks.1 shiftedHighTrim_checks.2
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

private def shiftedLowFlatBox : Box where
  s0 := NQ.ofFrac 3 10
  s1 := NQ.ofFrac 7 23
  a0 := NQ.ofFrac 24 385
  a1 := NQ.ofFrac 327 5000
  clip := [row (SQ.ofNQ (NQ.ofFrac 32 77)) (nat 0) (SQ.negate (SQ.ofNQ (NQ.ofFrac 1 1))) (nat 0) (SQ.ofNQ (NQ.ofFrac 24 385))]
  rate := SQ.negate (SQ.ofNQ (NQ.ofFrac 3 44))
  slope := SQ.negate (SQ.ofNQ (NQ.ofFrac 7 11))
  intercept := SQ.ofNQ (NQ.ofFrac 43 220)
  top0 := SQ.ofNQ (NQ.ofFrac 1 2)
  topS := SQ.negate (SQ.ofNQ (NQ.ofFrac 1 1))
  topA := SQ.negate (SQ.ofNQ (NQ.ofFrac 3 2))
  divisor := 420
  hmax := 16
  stepped := true
  dropEight := false

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem shiftedLowFlat_checks : shiftedLowFlatBox.extraOK = true ∧
    ∀ d ∈ List.range' 1 15, shiftedLowFlatBox.stepOK d = true := by
  refine ⟨by decide +kernel, fun d hd => ?_⟩
  obtain ⟨h₁, h₂⟩ := List.mem_range'_1.mp hd
  interval_cases d <;> decide +kernel

/-- The translated prefix comparison for the `shiftedLowFlat` region. -/
theorem shiftedLowFlat_prefix {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {s a : ℝ} (hP : StandingProfile U S P a) (hD : ∀ᶠ n in U, 420 ∣ n)
    (hs₀ : 3 / 10 ≤ s) (hs₁ : s ≤ 7 / 23)
    (ha₀ : 24 / 385 ≤ a) (ha₁ : a ≤ 327 / 5000)
    (hclip1 : (32 / 77) * s - a ≤ 24 / 385)
    : s - 1 / 4 - 3 * a / 44 + P (1 / 2 - s - (3 / 2) * a) ≤ bound s := by
  have htop : shiftedLowFlatBox.top s a = 1 / 2 - s - (3 / 2) * a := by
    norm_num [shiftedLowFlatBox, Box.top, SQ.val_ofNQ, SQ.val_negate, NQ.val_ofFrac]; ring
  have h := T5b.levScore shiftedLowFlat_checks.1 shiftedLowFlat_checks.2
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

private def shiftedLowTrimBox : Box where
  s0 := NQ.ofFrac 3 10
  s1 := NQ.ofFrac 7 23
  a0 := NQ.ofFrac 24 385
  a1 := NQ.ofFrac 327 5000
  clip := [row (SQ.ofNQ (NQ.ofFrac 32 77)) (nat 0) (SQ.negate (SQ.ofNQ (NQ.ofFrac 1 1))) (nat 0) (SQ.ofNQ (NQ.ofFrac 24 385))]
  rate := SQ.negate (SQ.ofNQ (NQ.ofFrac 295 132))
  slope := SQ.negate (SQ.ofNQ (NQ.ofFrac 18 11))
  intercept := SQ.ofNQ (NQ.ofFrac 239 660)
  top0 := SQ.ofNQ (NQ.ofFrac 1 2)
  topS := SQ.negate (SQ.ofNQ (NQ.ofFrac 1 1))
  topA := SQ.negate (SQ.ofNQ (NQ.ofFrac 3 2))
  divisor := 420
  hmax := 16
  stepped := true
  dropEight := false

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem shiftedLowTrim_checks : shiftedLowTrimBox.extraOK = true ∧
    ∀ d ∈ List.range' 1 15, shiftedLowTrimBox.stepOK d = true := by
  refine ⟨by decide +kernel, fun d hd => ?_⟩
  obtain ⟨h₁, h₂⟩ := List.mem_range'_1.mp hd
  interval_cases d <;> decide +kernel

/-- The translated prefix comparison for the `shiftedLowTrim` region. -/
theorem shiftedLowTrim_prefix {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ}
    {s a : ℝ} (hP : StandingProfile U S P a) (hD : ∀ᶠ n in U, 420 ∣ n)
    (hs₀ : 3 / 10 ≤ s) (hs₁ : s ≤ 7 / 23)
    (ha₀ : 24 / 385 ≤ a) (ha₁ : a ≤ 327 / 5000)
    (hclip1 : (32 / 77) * s - a ≤ 24 / 385)
    : s - 1 / 4 - 3 * a / 44 + (s - 2 * a - (1 + a) / 6) + P (1 / 2 - s - (3 / 2) * a) ≤ bound s := by
  have htop : shiftedLowTrimBox.top s a = 1 / 2 - s - (3 / 2) * a := by
    norm_num [shiftedLowTrimBox, Box.top, SQ.val_ofNQ, SQ.val_negate, NQ.val_ofFrac]; ring
  have h := T5b.levScore shiftedLowTrim_checks.1 shiftedLowTrim_checks.2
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
