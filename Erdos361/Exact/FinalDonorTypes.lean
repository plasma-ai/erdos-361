module

public import Erdos361.Exact.FinalDonorFloor
public import Erdos361.Exact.FinalDonor12
import Erdos361.UpperBound.Rows.Row6.O2HeavyDonor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Possible donor types at the second switch

The width bound and the eighth and ninth blocks eliminate all but four
nonunit possibilities, each strictly below the upper range.
-/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Row6 Shared

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a : ℝ}

/-- The surviving alternatives before the individual lower-range certificates. -/
theorem final_donor_types (hP : StandingProfile U S P a)
    (hclass : ∀ᶠ n : ℕ in U, 4620 ∣ n) (ha₁ : 2 / 21 < a) (ha₂ : a ≤ 16 / 147)
    (D : O2Donor U S P a) (hlarge : 37 / 84 - 4 * a < 8 * P (37 / 84 - 3 * a))
    (hcap : WindowPairCap P a) (hm : 3 / 28 ≤ P (37 / 84)) :
    D.d = 1 ∧ D.k = 1 ∨ a < 5 / 48 ∧
      (D.d = 1 ∧ D.k = 3 ∨ D.d = 1 ∧ D.k = 4 ∨
       D.d = 2 ∧ D.k = 1 ∨ D.d = 2 ∧ D.k = 2) := by
  have hp := final_donor_floor hP hclass ha₁.le ha₂ hm
  have hp₀ : 0 < P (37 / 84 - 3 * a) := by linarith
  have hprod (m : ℕ) (h : m ≤ D.d * D.k) : (m : ℝ) * P (37 / 84 - 3 * a) ≤ D.b - a := by
    have h' : (m : ℝ) ≤ (D.d : ℝ) * D.k := by exact_mod_cast h
    exact (mul_le_mul_of_nonneg_right h' hp₀.le).trans D.span
  have hd := D.d_pos
  have hk := D.k_pos
  have h8 : D.d * D.k < 8 := by
    by_contra! h
    have h' := hprod 8 h
    norm_num at h'
    linarith [D.b_le]
  have hd8 := (Nat.le_mul_of_pos_right D.d hk).trans_lt h8
  have hb : a < D.b := by
    have h := hprod 1 (Nat.mul_pos hd hk)
    norm_num at h
    linarith
  have hbound := o2_heavy_donor_bound hP hclass ha₁.le ha₂ hb D.b_le
    (D.actualPeriod (by linarith)) D.mass_eq.symm (D.smallStep hP hd8) hcap
  by_cases hu : D.d * D.k = 1
  · have := Nat.le_mul_of_pos_right D.d hk
    have := Nat.le_mul_of_pos_left D.k hd
    omega
  right
  have h2 := hprod 2 (by have := Nat.mul_pos hd hk; omega)
  norm_num at h2
  have ha : a < 5 / 48 := by
    by_contra! h
    simp only [max_def] at hbound
    split_ifs at hbound <;> linarith
  refine ⟨ha, ?_⟩
  have h4 : D.d * D.k ≤ 4 := by
    by_contra! h
    have h5 := hprod 5 h
    norm_num at h5
    simp only [max_def] at hbound
    split_ifs at hbound <;> linarith
  have hd4 := (Nat.le_mul_of_pos_right D.d hk).trans h4
  rcases (show D.d = 1 ∨ D.d = 2 ∨ D.d = 3 ∨ D.d = 4 by omega) with h | h | h | h
  · rw [h, one_mul] at hu h4
    by_cases h' : D.k = 2
    · exact (final_donor_12 hP hclass ha₁ ha D h h' hp hcap hm).elim
    omega
  · rw [h] at h4
    omega
  · rw [h] at h4
    have h' : D.k = 1 := by omega
    have hn : ∀ᶠ n : ℕ in U, D.d ∣ n :=
      hclass.mono fun _ hn => (show D.d ∣ 4620 by rw [h]; norm_num).trans hn
    have hblock := D.toPrefixDonor.no_straddle_of_dvd hP (h := 9)
      (by rw [h']; norm_num) (by rw [h]; norm_num) hn
    have hw := D.span
    norm_num [h, h', A10.PrefixDonor.left, A10.PrefixDonor.right] at hblock hw
    specialize hblock (by linarith [D.b_le])
    exfalso
    linarith
  · rw [h] at h4
    have h' : D.k = 1 := by omega
    have hn : ∀ᶠ n : ℕ in U, D.d ∣ n :=
      hclass.mono fun _ hn => (show D.d ∣ 4620 by rw [h]; norm_num).trans hn
    have hblock := D.toPrefixDonor.no_straddle_of_dvd hP (h := 8)
      (by rw [h']; norm_num) (by rw [h]; norm_num) hn
    have hw := D.span
    norm_num [h, h', A10.PrefixDonor.left, A10.PrefixDonor.right] at hblock hw
    exfalso
    specialize hblock (by linarith [D.b_le])
    simp only [max_def] at hbound
    split_ifs at hbound <;> linarith


end Erdos361.Reciprocal
