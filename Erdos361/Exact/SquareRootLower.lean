module

public import Erdos361.Exact.LeadingLower
public import Erdos361.Exact.IntervalCorrection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # A lower bound including the growing correction at every cutoff -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- Linear coefficient of the interval ending at the lower cutoff. -/
noncomputable def intervalSlope (c : ℝ) : ℝ :=
  c - 1 / ((⌊1 / c⌋₊ : ℝ) + 1)

/-- Amount contributed by the initial segment in the interval construction. -/
noncomputable def intervalRoot (c : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt (2 * ((1 - (⌊1 / c⌋₊ : ℝ) * c) * n))

/-- The interval contributes the square-root term even when its leading
coefficient only ties another construction. -/
noncomputable def squareRootCorrection (c : ℝ) (n : ℕ) : ℝ :=
  if c < 1 / 2 ∧ leadingCoefficient c n = intervalSlope c then intervalRoot c n else 0

theorem squareRootCorrection_nonneg (c : ℝ) (n : ℕ) : 0 ≤ squareRootCorrection c n := by
  unfold squareRootCorrection intervalRoot
  split
  · exact Real.sqrt_nonneg _
  · exact le_rfl

/-- No assumption about the upper bound or the shape of maximizers is needed. -/
theorem square_root_lower {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, leadingCoefficient c n * n + squareRootCorrection c n - C ≤
      (maximumSizeReal c n : ℝ) := by
  obtain ⟨C, hC⟩ := leading_lower_bounded hc
  by_cases hs : c < 1 / 2
  · let k := ⌊1 / c⌋₊
    have hk : 2 ≤ k := Nat.le_floor (by rw [le_div_iff₀ hc]; norm_num; linarith)
    have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have hl : 1 / ((k : ℝ) + 1) < c := by
      rw [div_lt_iff₀ (by positivity)]
      simpa only [mul_comm c] using (div_lt_iff₀ hc).mp (Nat.lt_floor_add_one (1 / c))
    have hu : (k : ℝ) * c ≤ 1 := (le_div_iff₀ hc).mp (Nat.floor_le (by positivity))
    rcases hu.eq_or_lt with he | hlt
    · have hz (n : ℕ) : intervalRoot c n = 0 := by
        rw [intervalRoot, show (⌊1 / c⌋₊ : ℝ) * c = 1 from he, sub_self, zero_mul, mul_zero,
          Real.sqrt_zero]
      exact ⟨C, by simpa [squareRootCorrection, hz] using hC⟩
    have hc' : c < 1 / (k : ℝ) := (lt_div_iff₀ hk').mpr (by rwa [mul_comm])
    obtain ⟨D, hD⟩ := interval_correction_lower hk hl hc'
    refine ⟨max C D, ?_⟩
    filter_upwards [hC, hD] with n h₁ h₂
    unfold squareRootCorrection
    split
    · next h =>
        rw [h.2]
        exact (sub_le_sub_left (le_max_right C D) _).trans h₂
    · rw [add_zero]
      exact (sub_le_sub_left (le_max_left C D) _).trans h₁
  · exact ⟨C, by simpa only [squareRootCorrection, hs, false_and, ite_false, add_zero] using hC⟩

end Erdos361.Reciprocal
