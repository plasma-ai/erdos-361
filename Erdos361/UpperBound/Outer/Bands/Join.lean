module

public import Erdos361.UpperBound.Outer.Bands.ScalarRows
public import Erdos361.UpperBound.Shared.Basic
import Erdos361.UpperBound.Shared.Profile
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Clipping to the join and transferring the quadratic trim -/

@[expose] public section

namespace Erdos361

/-- A baseline bound at the clipped cutoff extends to the whole band with one unit of
rounding loss in the original count. -/
theorem semigroupPrefixCard_le_of_join_clip (S : AddSubmonoid ℕ) {k n : ℕ} {s C : ℝ}
    (hclip : (semigroupPrefixCard S ⌊min s (bandJoin k) * n⌋₊ : ℝ) ≤ n * bandBaseline k + C) :
    (semigroupPrefixCard S ⌊s * n⌋₊ : ℝ) ≤ n * bandBase k s + C + 1 := by
  let t := min s (bandJoin k)
  have ht : t ≤ s := min_le_left _ _
  have hfloor : ⌊t * n⌋₊ ≤ ⌊s * n⌋₊ :=
    Nat.floor_le_floor (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg n))
  have hcount : (semigroupPrefixCard S ⌊s * n⌋₊ : ℝ) ≤
      semigroupPrefixCard S ⌊t * n⌋₊ + ((⌊s * n⌋₊ - ⌊t * n⌋₊ : ℕ) : ℝ) := by
    exact_mod_cast Shared.semigroupPrefixCard_le_add S hfloor
  rw [Nat.cast_sub hfloor] at hcount
  have hdiff : (⌊s * n⌋₊ : ℝ) - ⌊t * n⌋₊ ≤ (s - t) * n + 1 := by
    rcases le_or_gt 0 (s * n) with hn | hn
    · linarith [Nat.floor_le hn, Nat.lt_floor_add_one (t * n)]
    · rw [Nat.floor_eq_zero.mpr (hn.trans zero_lt_one), Nat.cast_zero]
      have := mul_nonneg (sub_nonneg.mpr ht) (Nat.cast_nonneg (α := ℝ) n)
      linarith [Nat.cast_nonneg (α := ℝ) ⌊t * n⌋₊]
  have heq : s - t = max 0 (s - bandJoin k) := by
    rcases le_total s (bandJoin k) with h | h
    · simp [t, min_eq_left h, max_eq_left (sub_nonpos.mpr h)]
    · simp [t, min_eq_right h, max_eq_right (sub_nonneg.mpr h)]
  rw [bandBase_eq_bandBaseline_add, ← heq]
  linarith

/-- The quadratic test for a fixed upper bound A on the refined trim is weakest at the
band join, provided the affine piece above the join has nonpositive slope. -/
theorem bandTrimQuadratic_le_at_join {k : ℕ} {s θ A : ℝ}
    (hs : 1 / ((k : ℝ) + 1) ≤ s) (hslope : 1 / ((k : ℝ) + 1) + θ * A ≤ 1) :
    s ^ 2 - (1 + s) * bandBase k s + θ * A * bandBase k s ≤
      bandJoin k ^ 2 - (1 + bandJoin k) * bandBaseline k + θ * A * bandBaseline k := by
  let c : ℝ := 1 / ((k : ℝ) + 1)
  let B := bandBaseline k
  have hB : 0 ≤ B := by dsimp [B, bandBaseline]; positivity
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hjoin : bandJoin k = B + c := by
    dsimp [bandJoin, B, c, bandBaseline]
    field_simp
    ring
  rcases le_total s (bandJoin k) with h | h
  · rw [bandBase_eq_bandBaseline_add, max_eq_left (sub_nonpos.mpr h), add_zero]
    have hfac : 0 ≤ s + bandJoin k - B := by linarith
    change s ^ 2 - (1 + s) * B + θ * A * B ≤ _
    nlinarith [mul_nonneg (sub_nonneg.mpr h) hfac]
  · rw [bandBase_eq_bandBaseline_add, max_eq_right (sub_nonneg.mpr h), hjoin]
    change s ^ 2 - (1 + s) * (B + (s - (B + c))) + θ * A * (B + (s - (B + c))) ≤
      (B + c) ^ 2 - (1 + (B + c)) * B + θ * A * B
    have hdelta : 0 ≤ s - (B + c) := by linarith
    have hcoeff : 0 ≤ 1 - c - θ * A := by linarith
    nlinarith [mul_nonneg hdelta hcoeff]

end Erdos361
