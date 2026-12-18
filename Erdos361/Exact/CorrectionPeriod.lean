module

public import Erdos361.Exact.SquareRootBound
public import Erdos361.UpperBound.LeadingCoefficientPeriod
public import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The single progression supporting the square-root term -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

/-- The interval gives the first summand of one band score. At target
zero only band scores are available, and they occur at every target. -/
theorem interval_slope_le {c : ℝ} (hc : 0 < c) (hu : c < 1 / 2) (n : ℕ) :
    intervalSlope c ≤ leadingCoefficient c 0 ∧ leadingCoefficient c 0 ≤ leadingCoefficient c n := by
  let k := ⌊1 / c⌋₊
  have hk : 1 ≤ k := Nat.le_floor (by rw [le_div_iff₀ hc, Nat.cast_one]; linarith)
  have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hck : c ≤ 1 / (k : ℝ) := by
    rw [le_div_iff₀ hk', mul_comm]
    exact (le_div_iff₀ hc).mp (Nat.floor_le (by positivity))
  have hbase := constructionCoefficient_isGreatest hc hu.le 0
  simp only [leadingCoefficient, hu.le, ite_true]
  constructor
  · refine le_trans ?_ (hbase.2 (show bandDensity k c ∈ constructionDensities c 0 from
      Or.inl (Or.inl ⟨k, hk, rfl⟩)))
    unfold bandDensity
    have h := Finset.single_le_sum (s := Finset.Icc 1 k)
      (f := fun j : ℕ => max 0 (min c ((j : ℝ) / k) - (j : ℝ) / (k + 1)))
      (fun _ _ => le_max_left _ _) (Finset.mem_Icc.mpr ⟨le_rfl, hk⟩)
    simp only [Nat.cast_one, min_eq_left hck] at h
    exact (le_max_right _ _).trans h
  · apply (constructionCoefficient_isGreatest hc hu.le n).2
    rcases hbase.1 with (hb | ⟨p, _, h, _⟩) | ⟨p, e, _, _, h, _⟩
    · exact Or.inl (Or.inl hb)
    · exact (h (dvd_zero p)).elim
    · exact (h (dvd_zero (p ^ e))).elim

/-- At a fixed cutoff test the all-divisible score once. If the interval
ties that score, the root occurs precisely on multiples of the least period.
At a reciprocal the root itself is zero. -/
theorem square_root_period {c : ℝ} (hc : 0 < c) (n : ℕ) :
    squareRootCorrection c n =
      if c < 1 / 2 ∧ leadingCoefficient c 0 = intervalSlope c ∧ leadingCoefficientPeriod c ∣ n
      then intervalRoot c n else 0 := by
  unfold squareRootCorrection
  suffices h : (c < 1 / 2 ∧ leadingCoefficient c n = intervalSlope c) ↔
      c < 1 / 2 ∧ leadingCoefficient c 0 = intervalSlope c ∧ leadingCoefficientPeriod c ∣ n by
    simp only [h]
  constructor
  · rintro ⟨hu, he⟩
    obtain ⟨h₁, h₂⟩ := interval_slope_le hc hu n
    have h0 := le_antisymm (h₂.trans he.le) h₁
    exact ⟨hu, h0, leadingCoefficientPeriod_dvd_of_eq_zero hc (he.trans h0.symm)⟩
  · rintro ⟨hu, he, hd⟩
    refine ⟨hu, ?_⟩
    rw [← leadingCoefficient_gcd_period hc n, Nat.gcd_eq_right hd]
    rw [← leadingCoefficient_gcd_period hc 0, Nat.gcd_zero_left] at he
    exact he

/-- One tie forces a growing error on a whole progression. This direction
uses only the lower bound, without any upper bound from the tables. -/
theorem correction_forced {c : ℝ} (hc : 0 < c) (hu : c < 1 / 2)
    (hpos : (⌊1 / c⌋₊ : ℝ) * c < 1) (he : leadingCoefficient c 0 = intervalSlope c) :
    ¬ Asymptotics.IsLittleO atTop
      (fun n : ℕ => (maximumSizeReal c n : ℝ) - leadingCoefficient c n * n)
      (fun n : ℕ => Real.sqrt n) := by
  intro h
  let Q := leadingCoefficientPeriod c
  have hQ : 0 < Q := leadingCoefficientPeriod_pos c
  have ht : Tendsto (fun t : ℕ => Q * t) atTop atTop :=
    tendsto_atTop_mono (fun t => show t ≤ Q * t from Nat.le_mul_of_pos_left t hQ) tendsto_id
  let b := 2 * (1 - (⌊1 / c⌋₊ : ℝ) * c)
  have hb : 0 < b := by unfold b; linarith
  have ha : 0 < Real.sqrt b / 2 := by positivity
  obtain ⟨C, hC⟩ := square_root_lower hc
  have hg : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨t, hl, hh, ht⟩ := (ht.eventually (hC.and
    ((h.def ha).and (hg.eventually_gt_atTop (C / (Real.sqrt b / 2)))))).exists
  rw [square_root_period hc, ite_eq_left ⟨hu, he, dvd_mul_right Q t⟩, intervalRoot,
    ← mul_assoc, Real.sqrt_mul hb.le] at hl
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)] at hh
  have hx := (div_lt_iff₀ ha).mp ht
  linarith only [hl, (abs_le.mp hh).2, hx]

/-- Wherever the two-term estimate is known, failure of the tie test
makes the entire error after the leading term bounded. -/
theorem leading_error_bounded {c : ℝ} {P : ℕ → Prop} (hc : 0 < c)
    (h : SquareRootBound c P)
    (hoff : ¬ (c < 1 / 2 ∧ (⌊1 / c⌋₊ : ℝ) * c < 1 ∧ leadingCoefficient c 0 = intervalSlope c)) :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, P n →
      |(maximumSizeReal c n : ℝ) - leadingCoefficient c n * n| ≤ C := by
  obtain ⟨C, hC⟩ := h
  refine ⟨C, ?_⟩
  filter_upwards [hC] with n hn
  have hz : squareRootCorrection c n = 0 := by
    rw [square_root_period hc]
    split
    · next h =>
        have hk : 1 ≤ (⌊1 / c⌋₊ : ℝ) * c :=
          le_of_not_gt fun hk => hoff ⟨h.1, hk, h.2.1⟩
        exact Real.sqrt_eq_zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by norm_num)
          (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hk) (Nat.cast_nonneg _)))
    · rfl
  rwa [hz, add_zero] at hn

end Erdos361.Reciprocal
