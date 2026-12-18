module

public import Erdos361.Certificates.Row17MediumUpper.GeometryData
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Upper-middle scale gates in their physical parameters -/

@[expose] public section

namespace Erdos361.Certificates.Row17MediumUpper

/-- The common upper-middle range of cutoffs and positive minimum scales. -/
structure Rectangle (s a : ℝ) : Prop where
  /-- The lower cutoff. -/
  cutoff_low : 3 / 8 ≤ s
  /-- The upper cutoff. -/
  cutoff_high : s ≤ 2 / 5
  /-- The lower minimum scale. -/
  scale_low : 1 / 10 ≤ a
  /-- The upper minimum scale. -/
  scale_high : a ≤ 1 / 8

/-- The running benchmark for the order-seven row. -/
noncomputable def benchmark (s : ℝ) : ℝ := (3 * s - 1 / 2) / 7

/-- The top cutoff allowed by the doubled-window budget. -/
noncomputable def trim (a : ℝ) : ℝ := (1 + 5 * a) / 4

/-- The excess above the benchmark before charging the clipped shell. -/
noncomputable def shellExcess (s a : ℝ) : ℝ := s - trim a + 11 * a / 14 - benchmark s

/-- The two endpoints of the shell exclusion interval. -/
noncomputable def shellLower (s a : ℝ) : ℝ := 1 - 2 * s + 2 * shellExcess s a

/-- The upper endpoint of the shell exclusion interval. -/
noncomputable def shellUpper (s a : ℝ) : ℝ := 1 - 2 * trim a - 2 * shellExcess s a

/-- The window width and padding budgets at the clipped cutoff. -/
structure WindowBudgets (a τ : ℝ) : Prop where
  /-- The bottom goes down to the least positive scale. -/
  bottom_nonneg : 3 * a ≤ τ
  /-- Its physical mass fits within three quarters of a period. -/
  bottom_le : τ - 3 * a ≤ 3 * a / 4
  /-- The doubled outer pair and fourfold middle are available. -/
  doubled : 4 * τ ≤ 1 + 5 * a
  /-- The mixed triple with two top slots is available. -/
  mixed : 3 * τ ≤ 1 + 2 * a
  /-- Shortening the top by its triple budget costs at most a quarter of a period. -/
  shorten : τ ≤ (1 + a) / 3 + a / 4

private theorem holds_cons {f : Plane} {l : List Plane} {s a : ℝ} :
    Holds (f :: l) s a ↔ 0 ≤ f.val s a ∧ Holds l s a := by
  simp only [Holds, List.mem_cons, forall_eq_or_imp]

private theorem holds_nil {s a : ℝ} : Holds [] s a := by simp [Holds]

private theorem holds_append {l r : List Plane} {s a : ℝ} :
    Holds (l ++ r) s a ↔ Holds l s a ∧ Holds r s a := by
  simp only [Holds, List.mem_append, or_imp, forall_and]

@[simp] private theorem benchmark_val (s a : ℝ) : benchmarkForm.val s a = benchmark s := by
  norm_num [benchmarkForm, benchmark, NQ.val, NQ.ofFrac, NQ.den]
  ring

@[simp] private theorem trim_val (s a : ℝ) : trimForm.val s a = trim a := by
  norm_num [trimForm, trim, NQ.val, NQ.ofFrac, NQ.den]
  ring

@[simp] private theorem excess_val (s a : ℝ) : excessForm.val s a = shellExcess s a := by
  norm_num [excessForm, shellExcess, NQ.val, NQ.ofFrac, NQ.den]
  ring

@[simp] private theorem left_val (s a : ℝ) : leftForm.val s a = shellLower s a := by
  norm_num [leftForm, shellLower, NQ.val, NQ.ofFrac, NQ.den]
  ring

@[simp] private theorem right_val (s a : ℝ) : rightForm.val s a = shellUpper s a := by
  norm_num [rightForm, shellUpper, NQ.val, NQ.ofFrac, NQ.den]
  ring

private theorem box_holds {s a : ℝ} (h : Rectangle s a) : Holds boxRows s a := by
  simp only [boxRows, holds_cons, holds_nil, and_true, Plane.val_sub, Plane.val_cutoff,
    Plane.val_minimum, Plane.val_constant]
  norm_num [NQ.val, NQ.ofFrac, NQ.den]
  exact ⟨h.cutoff_low, h.cutoff_high, h.scale_low, h.scale_high⟩

private theorem trimmed_holds {s a : ℝ} (h : Rectangle s a) (hτ : trim a ≤ s) : Holds trimmedRows s a := by
  simp only [trimmedRows, holds_append, holds_cons, holds_nil, and_true, Plane.val_sub,
    Plane.val_cutoff, trim_val]
  exact ⟨box_holds h, sub_nonneg.mpr hτ⟩

private theorem untrimmed_holds {s a : ℝ} (h : Rectangle s a) (hτ : s ≤ trim a) :
    Holds untrimmedRows s a := by
  simp only [untrimmedRows, holds_append, holds_cons, holds_nil, and_true, Plane.val_sub,
    Plane.val_cutoff, trim_val]
  exact ⟨box_holds h, sub_nonneg.mpr hτ⟩

private theorem common_sound {t : Plane} {s a : ℝ} (h : Holds (commonGates t) s a) :
    WindowBudgets a (t.val s a) := by
  simp only [commonGates, holds_cons, holds_nil, and_true, Plane.val_add, Plane.val_sub,
    Plane.val_mul, Plane.val_minimum, Plane.val_constant] at h
  norm_num [NQ.val, NQ.ofFrac, NQ.den] at h
  exact ⟨by linarith [h.1], by linarith [h.2.1], by linarith [h.2.2.1],
    by linarith [h.2.2.2.1], by linarith [h.2.2.2.2]⟩

/-- Both cutoff branches give the same geometric window budgets. -/
theorem window_budgets {s a : ℝ} (h : Rectangle s a) : WindowBudgets a (min s (trim a)) := by
  rcases le_total s (trim a) with hτ | hτ
  · rw [min_eq_left hτ]
    have hs := untrimmedSound (untrimmed_holds h hτ)
    rw [untrimmedGates, holds_append] at hs
    simpa only [Plane.val_cutoff] using common_sound hs.1
  · rw [min_eq_right hτ]
    have hs := trimmedSound (trimmed_holds h hτ)
    rw [trimmedGates, holds_append] at hs
    simpa only [trim_val] using common_sound hs.1

/-- In the untrimmed region the fixed-fourfold estimate already suffices. -/
theorem untrimmed_fixed {s a : ℝ} (h : Rectangle s a) (hτ : s ≤ trim a) :
    19 * a / 28 + 2 * (s - 3 * a) / 7 ≤ benchmark s := by
  have hs := untrimmedSound (untrimmed_holds h hτ)
  rw [untrimmedGates, holds_append] at hs
  have hl := (holds_cons.mp hs.2).1
  norm_num [NQ.val, NQ.ofFrac, NQ.den] at hl
  linarith

/-- In the trimmed region the growing-fourfold estimate already suffices. -/
theorem trimmed_growing {s a : ℝ} (h : Rectangle s a) (hτ : trim a ≤ s) :
    s - trim a + 3 * a / 4 ≤ benchmark s := by
  have hs := trimmedSound (trimmed_holds h hτ)
  rw [trimmedGates, holds_append] at hs
  have hl := (holds_cons.mp hs.2).1
  norm_num [NQ.val, NQ.ofFrac, NQ.den] at hl
  linarith

/-- The shell exclusion interval is ordered, lies in the middle window, and charges the excess. -/
theorem shell_gates {s a : ℝ} (h : Rectangle s a) (hτ : trim a ≤ s) (hk : 0 ≤ shellExcess s a) :
    trim a - 2 * a ≤ shellLower s a ∧ shellUpper s a ≤ trim a - a ∧
      shellLower s a ≤ shellUpper s a ∧ shellExcess s a ≤ 2 * (shellUpper s a - shellLower s a) / 7 := by
  have hr : Holds shellRows s a := by
    simp only [shellRows, holds_append, holds_cons, holds_nil, and_true, excess_val]
    exact ⟨trimmed_holds h hτ, hk⟩
  have hs := shellSound hr
  simp only [shellGates, holds_cons, holds_nil, and_true, Plane.val_sub, Plane.val_mul,
    Plane.val_minimum, trim_val, left_val, right_val, excess_val] at hs
  norm_num [NQ.val, NQ.ofFrac, NQ.den] at hs
  exact ⟨by linarith [hs.1], by linarith [hs.2.1], by linarith [hs.2.2.1], by linarith [hs.2.2.2]⟩

/-- Both radii of the centered eightfold donor satisfy the final growing-index budget. -/
theorem centered_donor_gate {s a : ℝ} (h : Rectangle s a) (hτ : s ≤ trim a) (hk : benchmark s ≤ 3 * a / 4) :
    9 * a / 14 + max (1 / 8 - a) (s - 2 * a - 1 / 8) ≤ benchmark s := by
  have hr : Holds donorRows s a := by
    simp only [donorRows, holds_append, holds_cons, holds_nil, and_true, Plane.val_sub,
      Plane.val_mul, Plane.val_minimum, benchmark_val]
    norm_num [NQ.val, NQ.ofFrac, NQ.den]
    exact ⟨untrimmed_holds h hτ, by linarith⟩
  have hs := donorSound hr
  simp only [donorGates, holds_cons, holds_nil, and_true, Plane.val_sub, Plane.val_add, Plane.val_mul,
    Plane.val_cutoff, Plane.val_minimum, Plane.val_constant, benchmark_val] at hs
  norm_num [NQ.val, NQ.ofFrac, NQ.den] at hs
  rcases max_cases (1 / 8 - a) (s - 2 * a - 1 / 8) with ⟨hw, _⟩ | ⟨hw, _⟩ <;> rw [hw] <;> linarith

end Erdos361.Certificates.Row17MediumUpper
