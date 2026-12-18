module

public import Erdos361.Exact.EighthPlateauData
import Erdos361.Exact.EighthPlateauNineteenPower
import Erdos361.Exact.EighthPlateauTwelveDonor
import Erdos361.Exact.EighthPlateauTwelveHigh
import Erdos361.UpperBound.Rows.Row3.PowerIndex
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Minimum scales from one twelfth to one tenth above three eighths

The mixed triple and the reversed pair require a large third window.
Its fivefold projection has bounded order. Three translated copies
in the same labels then exceed the half-density bound from the gap.
-/

@[expose] public section

namespace Erdos361.Reciprocal

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

private theorem eighth_plateau_twelve_low (D : EighthPlateauData U S P a s)
    (hl : 1 / 12 ≤ a) (hu : a ≤ 23 / 240) (hc : WindowPairCap P a)
    (ht : 2 * windowMass P a s + windowMass P a (s - a) ≤ a) : False := by
  have hs := D.hl
  have hs' := D.hu
  have hpair := hc (s - a) (s - 2 * a) (by linarith) (by linarith) (by linarith)
  have hz : a / 5 < windowMass P a (s - 2 * a) := by
    simp only [windowMass, show s - a - a = s - 2 * a by ring,
      show s - 2 * a - a = s - 3 * a by ring] at ht hpair ⊢
    linarith only [ht, hpair, D.hm, eighth_plateau_twelve_donor D hl hu]
  have hx := leastPositive_actualPeriod D.hP D.ha
  obtain ⟨e, T, b, w, C, he, hno, -, hcard, -, -, -, -, -, -, hT, -, hev⟩ :=
    Row3.exists_powerIndexOn (h := 5) (β := 1 / 5) D.hP hx (D.hS.mono fun _ hn => hn.1)
      (by decide) (by decide) (by norm_num) (by linarith : 0 ≤ s - 2 * a)
      (by norm_num; linarith) (by linarith)
  have he8 : 8 ≤ e := by
    by_contra! h
    interval_cases e <;> exact hno (by decide)
  have hr : 4 * (C.card : ℝ) ≤ e := by
    exact_mod_cast (show 4 * C.card ≤ e by omega)
  let _ : NeZero e := ⟨he.ne'⟩
  have hmass := eighth_plateau_nineteen_rank (C := C) D hT
    (hev.mono fun _ h => ⟨h.2.2.2.1, h.2.2.2.2.1⟩) 2 (by linarith) (by norm_num)
  norm_num at hmass
  have he' : (0 : ℝ) < e := Nat.cast_pos.mpr he
  linarith only [hmass, mul_le_mul_of_nonneg_right hr (show 0 ≤ s by linarith),
    mul_lt_mul_of_pos_left hs' he', mul_lt_mul_of_pos_left hz he',
    mul_le_mul_of_nonneg_left hl he'.le, he']

/-- No minimum between one twelfth and one tenth attains the
plateau mass at or above three eighths. -/
theorem eighth_plateau_twelve (D : EighthPlateauData U S P a s)
    (hl : 1 / 12 ≤ a) (hu : a < 1 / 10) (hc : LongThirdCap U S P)
    (ht : 2 * windowMass P a s + windowMass P a (s - a) ≤ a) : False := by
  rcases le_total a (23 / 240) with h | h
  · exact eighth_plateau_twelve_low D hl h (hc (leastPositive_actualPeriod D.hP D.ha)) ht
  · exact eighth_plateau_twelve_high D h hu ht

end Erdos361.Reciprocal
