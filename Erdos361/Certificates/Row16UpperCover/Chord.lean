module

public import Erdos361.Certificates.Row16UpperCover.Checker
public import Erdos361.UpperBound.Rows.Row16.LateInterleavedWitness
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The sparse-prefix chord in the upper cutoff certificate -/

@[expose] public section

namespace Erdos361.Certificates.Row16UpperCover

open Row17MediumUpper (Plane)
open Erdos361.Row16 (g15PrefixCap)

private theorem denominator_pos {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1 / 5) :
    0 < 1 + x - x ^ 2 / 4 := by
  nlinarith only [hx₀, mul_nonneg hx₀ (show 0 ≤ 4 - x by linarith only [hx₁])]

/-- The rational sparse allowance used by the checker has the required real value. -/
theorem capQ_val {x : NQ} (hx₁ : (x.val : ℝ) ≤ 1 / 5) :
    (capQ x).val = g15PrefixCap x.val := by
  have hx₀ : (0 : ℝ) ≤ x.val := Rat.cast_nonneg.mpr x.val_nonneg
  have hpos := (denominator_pos hx₀ hx₁).le
  simp only [capQ, g15PrefixCap, NQ.val_div, NQ.val_tsub, NQ.val_divNat, NQ.val_ofNat,
    NQ.val_add, NQ.val_mul, Rat.cast_div, Rat.cast_max, Rat.cast_sub, Rat.cast_zero,
    Rat.cast_add, Rat.cast_mul, pow_two]
  norm_num only [Rat.cast_ofNat, Rat.cast_one]
  rw [max_eq_left (by simpa only [pow_two] using hpos)]

/-- The exact sparse allowance lies below its chord on each hundredth mesh interval. -/
theorem prefixCap_le_chord {l A u : ℝ} (hl₀ : 0 ≤ l) (hl : l ≤ A) (hu : A ≤ u)
    (hu₁ : u ≤ 1 / 5) (hwidth : u - l = 1 / 100) :
    g15PrefixCap A ≤ g15PrefixCap l + 100 * (g15PrefixCap u - g15PrefixCap l) * (A - l) := by
  let D (x : ℝ) := 1 + x - x ^ 2 / 4
  let p := g15PrefixCap
  have hDl : 0 < D l := denominator_pos hl₀ ((hl.trans hu).trans hu₁)
  have hDA : 0 < D A := denominator_pos (hl₀.trans hl) (hu.trans hu₁)
  have hDu : 0 < D u := denominator_pos ((hl₀.trans hl).trans hu) hu₁
  have hlu : 0 < u - l := by rw [hwidth]; norm_num
  have hA₀ : 0 ≤ A := hl₀.trans hl
  have hu₀ : 0 ≤ u := hA₀.trans hu
  let f := (u - A) * p l + (A - l) * p u - (u - l) * p A
  have hcancel (x : ℝ) (hx : D x ≠ 0) : D x * p x = x ^ 2 := by
    change D x * (x ^ 2 / D x) = x ^ 2
    rw [mul_comm, div_mul_cancel₀ _ hx]
  have hf : D l * D A * D u * f =
      (u - l) * (A - l) * (u - A) * (1 + (A * (l + u) + l * u * (1 + A)) / 4) := by
    calc
      _ = D A * D u * (u - A) * (D l * p l) + D l * D A * (A - l) * (D u * p u) -
          D l * D u * (u - l) * (D A * p A) := by dsimp only [f]; ring
      _ = _ := by
        rw [hcancel l hDl.ne', hcancel u hDu.ne', hcancel A hDA.ne']
        dsimp [D]
        ring
  have hf₀ : 0 ≤ f := by
    apply nonneg_of_mul_nonneg_right _ (mul_pos (mul_pos hDl hDA) hDu)
    rw [hf]
    exact mul_nonneg (mul_nonneg (mul_nonneg hlu.le (sub_nonneg.mpr hl)) (sub_nonneg.mpr hu))
      (by positivity)
  have hchord : f = (u - l) * (p l + 100 * (p u - p l) * (A - l) - p A) := by
    dsimp only [f]
    linear_combination (-100 * (A - l) * (p u - p l)) * hwidth
  rw [hchord] at hf₀
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hf₀ hlu)

private theorem frac_val (n d : ℕ) (hd : 0 < d) :
    ((NQ.ofFrac n d).val : ℝ) = (n : ℝ) / d := by
  simp only [NQ.val_ofFrac _ hd, Rat.cast_div, Rat.cast_natCast]

/-- A checked chord value at the retained cutoff majorizes the sparse allowance. -/
theorem chordForm_sound (j : ℕ) (hj : j < 20) (f : Plane) (s a : ℝ)
    (hl : (j : ℝ) / 100 ≤ f.val s a) (hu : f.val s a ≤ (j + 1 : ℕ) / (100 : ℝ)) :
    g15PrefixCap (f.val s a) ≤ (chordForm j f).val s a := by
  have hU : ((j + 1 : ℕ) : ℝ) / 100 ≤ 1 / 5 := by
    have hnat : j + 1 ≤ 20 := by omega
    have hreal : ((j + 1 : ℕ) : ℝ) ≤ 20 := by exact_mod_cast hnat
    linarith
  have hL : (j : ℝ) / 100 ≤ 1 / 5 := (hl.trans hu).trans hU
  have hwidth : ((j + 1 : ℕ) : ℝ) / 100 - (j : ℝ) / 100 = 1 / 100 := by push_cast; ring
  have h := prefixCap_le_chord (show (0 : ℝ) ≤ (j : ℝ) / 100 by positivity) hl hu hU hwidth
  simp only [chordForm, Plane.val_add, Plane.val_sub, Plane.val_mul, Plane.val_constant,
    NQ.val_nsmul, Rat.cast_mul, Rat.cast_natCast]
  rw [capQ_val (x := NQ.ofFrac j 100)
      (by simpa only [frac_val _ _ (by decide : 0 < 100), Nat.cast_ofNat] using hL),
    capQ_val (x := NQ.ofFrac (j + 1) 100)
      (by simpa only [frac_val _ _ (by decide : 0 < 100), Nat.cast_ofNat] using hU),
    frac_val _ _ (by decide : 0 < 100), frac_val _ _ (by decide : 0 < 100)]
  norm_num only [Nat.cast_ofNat]
  linarith only [h]

end Erdos361.Certificates.Row16UpperCover
