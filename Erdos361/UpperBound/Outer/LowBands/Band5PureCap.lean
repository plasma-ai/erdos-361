module

public import Erdos361.UpperBound.Outer.LowBands.Band5LevRows
public import Erdos361.UpperBound.Outer.LowBands.Band5Prime
import Mathlib.Tactic.Linarith

/-! # Individual label bounds in the Band 5 preliminary scan -/

@[expose] public section

open Filter

namespace Erdos361

/-- The mass needed for the translated Lev interval to be wider than the high trim. -/
noncomputable def band5PureWidth (h : ℕ) (W : ℝ) : ℝ :=
  if h ≤ 3 then ((4 - (h : ℝ)) * W + 5 / 42) / 4 else (5 / 42) / h

/-- An absent pure word bounds the available span of its label. -/
theorem band5_span_le_of_absent_pure {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} {d h : ℕ} {A : Finset (ZMod d)} {z : ZMod d → ℝ}
    (hP : StandingProfile U S P a) (hZ : PositiveLabelOnsets U S s d A z)
    (hA : ∀ᶠ n : ℕ in U, rowResidues (S n) d ⌊s * n⌋₊ = A)
    {i : ZMod d} (hi : i ∈ A) (hh : 0 < h) (hout : h • i ∉ A) :
    s - z i ≤ s * (1 - 1 / h) := by
  have hrow := hZ.closure hP hA (List.replicate h i)
    (fun r hr => by simpa only [List.eq_of_mem_replicate hr] using hi) (by simp [hh.ne'])
  rw [List.sum_replicate, ite_eq_right hout, List.map_replicate, List.sum_replicate, nsmul_eq_mul] at hrow
  have hhR : (0 : ℝ) < h := Nat.cast_pos.mpr hh
  have hz : s / h ≤ z i := (div_le_iff₀ hhR).mpr (by linarith)
  rw [mul_sub, mul_one, mul_one_div]
  linarith

/-- A pure word at the target bounds its label mass by the width threshold or the available
height per copy. -/
theorem band5_mass_le_of_pure_word {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s W : ℝ} {d h : ℕ} {A : Finset (ZMod d)} {μ z : ZMod d → ℝ}
    (hP : StandingProfile U S P a) (hs : 0 ≤ s) (ha : a ≤ 5 / 42) (hd : 0 < d)
    (hdvd : ∀ᶠ n : ℕ in U, d ∣ leastPositive (S n)) (hL : LabelProfile U S s d μ z)
    (hA : ∀ᶠ n : ℕ in U, rowResidues (S n) d ⌊s * n⌋₊ = A) {b i : ZMod d}
    (hb : ∀ᶠ n : ℕ in U, (n : ZMod d) = b)
    (hW : 0 ≤ W) (hspan : s - z i ≤ W) (hh : 2 ≤ h) (hhit : h • i = b) :
    μ i ≤ max (max (W / 2) (band5PureWidth h W)) (s - 1 / h) := by
  by_contra! hbad
  have hmain := (le_max_left _ _).trans_lt hbad
  have hdense : W < 2 * μ i := by linarith [(le_max_left _ _).trans_lt hmain]
  have hwidth := (le_max_right _ _).trans_lt hmain
  have hhR : 0 < (h : ℝ) := Nat.cast_pos.mpr (by omega)
  have hwide (w : ℝ) (hlo : μ i ≤ w) (hhi : w ≤ W) :
      a < ((h : ℝ) - 4) * w + 4 * μ i := by
    unfold band5PureWidth at hwidth
    by_cases h3 : h ≤ 3
    · rw [ite_eq_left h3] at hwidth
      have h3R : (h : ℝ) ≤ 3 := by exact_mod_cast h3
      nlinarith [mul_nonneg (show 0 ≤ 4 - (h : ℝ) by linarith) (sub_nonneg.mpr hhi)]
    · rw [ite_eq_right h3] at hwidth
      have h4R : (4 : ℝ) ≤ h := by exact_mod_cast (show 4 ≤ h by omega)
      nlinarith [(div_lt_iff₀ hhR).mp hwidth, mul_nonneg (sub_nonneg.mpr h4R) (sub_nonneg.mpr hlo)]
  have hrow := spanDensePackingLevRow_of_profile hP hd hs hdvd hL hA hb
    (by linarith : 0 < μ i) hspan hdense hh hwide [] (by simp) (by simpa using hhit)
  have hshift : s - 1 / h < μ i := (le_max_right _ _).trans_lt hbad
  have hexcess : s - μ i < 1 / h := by linarith
  simp only [List.map_nil, List.sum_nil, List.length_nil, Nat.cast_zero, add_zero] at hrow
  nlinarith [(lt_div_iff₀ hhR).mp hexcess]

end Erdos361
