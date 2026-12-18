module

public import Erdos361.UpperBound.Rows.Row22.WindowCosts
public import Erdos361.Certificates.T7Windows.Sound
import Mathlib.Tactic.NormNum

/-! # Rational corner values of the moving Lev rows -/

@[expose] public section

namespace Erdos361.Certificates.Row22Windows

open T7Windows.Kernel

/-- Check the four floor indices at a positive-height corner. -/
def windowCostOK (t C₁₁ C₁₃ : NQ) : Bool :=
  levIndexOK t (NQ.ofNat 1) && levIndexOK t ⟨7, 19⟩ &&
    levIndexOK t C₁₁ && levIndexOK t C₁₃

/-- The exact rational Lev cost at a corner. -/
def windowCost (t C₁₁ C₁₃ : NQ) : NQ :=
  NQ.max (NQ.max (NQ.max (levQ t (NQ.ofNat 1)) (NQ.divNat t 16))
    (NQ.max (NQ.divNat (levQ t ⟨7, 19⟩) 8)
      (NQ.max (NQ.divNat (levQ t ⟨7, 19⟩) 9) (NQ.divNat (levQ t C₁₃) 13))))
    (NQ.divNat (levQ t C₁₁) 11)

/-- At a positive corner, the checked rational cost equals the real Lev cost. -/
theorem windowCost_val {t C₁₁ C₁₃ : NQ} {s : ℝ} (ht : 0 < (t.val : ℝ))
    (h₁₁ : (C₁₁.val : ℝ) = 1 - 2 * s) (h₁₃ : (C₁₃.val : ℝ) = Row22.ceilingThirteen s)
    (h : windowCostOK t C₁₁ C₁₃ = true) :
    Row22.windowLev s t.val = (windowCost t C₁₁ C₁₃).val := by
  simp only [windowCostOK, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h₁, h₈⟩, h₁₁ok⟩, h₁₃ok⟩ := h
  have e₁ : ((NQ.ofNat 1).val : ℝ) = 1 := by simp [NQ.val_ofNat]
  have e₈ : ((⟨7, 19⟩ : NQ).val : ℝ) = 7 / 20 := by norm_num [NQ.val, NQ.den]
  simp only [windowCost, NQ.val_max, NQ.val_divNat, Rat.cast_max, Rat.cast_div, Rat.cast_natCast]
  rw [T7Windows.val_levQ ht h₁, T7Windows.val_levQ ht h₈, T7Windows.val_levQ ht h₁₁ok,
    T7Windows.val_levQ ht h₁₃ok, e₁, e₈, h₁₁, h₁₃]
  norm_num [Row22.windowLev, Row22.levBoundZero, ht, max_eq_left (by positivity : 0 ≤ (t.val : ℝ) / 16)]

/-- An exact comparison with a rational bound at a window corner. -/
theorem windowCost_le {t C₁₁ C₁₃ B : NQ} {s : ℝ} (ht : 0 < (t.val : ℝ))
    (h₁₁ : (C₁₁.val : ℝ) = 1 - 2 * s) (h₁₃ : (C₁₃.val : ℝ) = Row22.ceilingThirteen s)
    (h : windowCostOK t C₁₁ C₁₃ = true) (hB : NQ.le (windowCost t C₁₁ C₁₃) B = true) :
    Row22.windowLev s t.val ≤ B.val := by
  rw [windowCost_val ht h₁₁ h₁₃ h]
  exact_mod_cast (NQ.le_iff _ _).mp hB

/-- The numerical cost check at the left cutoff endpoint. -/
theorem windowCost_left_le {t B : NQ} (ht : 0 < (t.val : ℝ))
    (h : windowCostOK t ⟨29, 119⟩ ⟨7, 29⟩ = true)
    (hB : NQ.le (windowCost t ⟨29, 119⟩ ⟨7, 29⟩) B = true) :
    Row22.windowLev (91 / 240) t.val ≤ B.val :=
  windowCost_le ht (by norm_num [NQ.val, NQ.den])
    (by norm_num [Row22.ceilingThirteen, NQ.val, NQ.den]) h hB

/-- The numerical cost check at the right cutoff endpoint. -/
theorem windowCost_right_le {t B : NQ} (ht : 0 < (t.val : ℝ))
    (h : windowCostOK t ⟨8, 34⟩ ⟨1, 4⟩ = true)
    (hB : NQ.le (windowCost t ⟨8, 34⟩ ⟨1, 4⟩) B = true) :
    Row22.windowLev (27 / 70) t.val ≤ B.val :=
  windowCost_le ht (by norm_num [NQ.val, NQ.den])
    (by norm_num [Row22.ceilingThirteen, NQ.val, NQ.den]) h hB

end Erdos361.Certificates.Row22Windows
