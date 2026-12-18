module

public import Erdos361.UpperBound.Anchors.A10.Donor
import Erdos361.UpperBound.Anchors.A10.DonorPadding
import Erdos361.UpperBound.General.Windows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Analytic comparisons for the retained-donor certificate -/

@[expose] public section

open Filter

namespace Erdos361.Row15

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a t : ℝ}

/-- A positive lower mass and the certificate's span bound bound the product of the
difference step and the Lev parameter. -/
theorem donor_parameter_le (D : A10.PrefixDonor U S P a t) {m : ℝ} {K : ℕ}
    (hm : 0 < m) (hmP : m ≤ P t) (hbound : t - a < ((K : ℝ) + 1) * m) :
    D.d * D.k ≤ K := by
  by_contra! hn
  have hnR : (K : ℝ) + 1 ≤ (D.d : ℝ) * D.k := by
    exact_mod_cast (show K + 1 ≤ D.d * D.k by omega)
  have houter := mul_le_mul_of_nonneg_right hnR hm.le
  have hinner := mul_le_mul_of_nonneg_left hmP (show 0 ≤ (D.d : ℝ) * D.k by positivity)
  linarith only [houter, hinner, D.span, D.b_le, hbound]

/-- The physical upper cutoff and a lower mass bound the donor's left endpoint above. -/
theorem donor_left_le (D : A10.PrefixDonor U S P a t) {m : ℝ} (hm : m ≤ P t) (h : ℕ) :
    D.left h ≤ (h - 2 * (D.k : ℝ)) * a + 2 * D.k * t - D.k * (D.k + 1) * D.d * m := by
  have hb := mul_le_mul_of_nonneg_left D.b_le (show 0 ≤ 2 * (D.k : ℝ) by positivity)
  have hp := mul_le_mul_of_nonneg_left hm
    (show 0 ≤ (D.k : ℝ) * (D.k + 1) * D.d by positivity)
  unfold A10.PrefixDonor.left
  linarith only [hb, hp]

/-- The lower span and mass bound the donor's right endpoint below. -/
theorem donor_right_ge (D : A10.PrefixDonor U S P a t) {m : ℝ} (hm : m ≤ P t)
    {h : ℕ} (hh : 2 * D.k ≤ h) :
    (h : ℝ) * a + D.k * (h - (D.k : ℝ) + 1) * D.d * m ≤ D.right h := by
  have hhR : 2 * (D.k : ℝ) ≤ h := by exact_mod_cast hh
  have hspan := mul_le_mul_of_nonneg_left D.span (sub_nonneg.mpr hhR)
  have hweight : 0 ≤ (D.k : ℝ) * (h - (D.k : ℝ) + 1) * D.d := by
    have hdiff : 0 ≤ (h : ℝ) - D.k + 1 := by linarith [Nat.cast_nonneg (α := ℝ) D.k]
    positivity
  have hp := mul_le_mul_of_nonneg_left hm hweight
  unfold A10.PrefixDonor.right
  linarith only [hspan, hp]

/-- From arity four times the Lev parameter onward, the lower span bounds interval width. -/
theorem donor_width_of_lower (D : A10.PrefixDonor U S P a t) {m : ℝ} (hm : m ≤ P t)
    {h : ℕ} (hh : 4 * D.k ≤ h) :
    (D.k : ℝ) * (h - 2 * (D.k : ℝ) + 2) * D.d * m ≤ D.right h - D.left h := by
  have hhR : 4 * (D.k : ℝ) ≤ h := by exact_mod_cast hh
  have hspan := mul_le_mul_of_nonneg_left D.span (sub_nonneg.mpr hhR)
  have hweight : 0 ≤ (D.k : ℝ) * (h - 2 * (D.k : ℝ) + 2) * D.d := by
    have hdiff : 0 ≤ (h : ℝ) - 2 * (D.k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) D.k]
    positivity
  have hp := mul_le_mul_of_nonneg_left hm hweight
  unfold A10.PrefixDonor.right A10.PrefixDonor.left
  linarith only [hspan, hp]

/-- Below arity four times the Lev parameter, the physical upper span bounds the
negative span contribution to the interval width. -/
theorem donor_width_of_span (D : A10.PrefixDonor U S P a t) {m : ℝ} (hm : m ≤ P t)
    {h : ℕ} (hh : h ≤ 4 * D.k) :
    (h - 4 * (D.k : ℝ)) * (t - a) + 2 * D.k * (D.k + 1) * D.d * m ≤
      D.right h - D.left h := by
  have hhR : (h : ℝ) ≤ 4 * (D.k : ℝ) := by exact_mod_cast hh
  have hb := mul_le_mul_of_nonpos_left (sub_le_sub_right D.b_le a) (sub_nonpos.mpr hhR)
  have hp := mul_le_mul_of_nonneg_left hm
    (show 0 ≤ 2 * (D.k : ℝ) * (D.k + 1) * D.d by positivity)
  unfold A10.PrefixDonor.right A10.PrefixDonor.left
  linarith only [hb, hp]

/-- When both arity and target are divisible by the donor step, width greater than
that step times the least scale allows padding to the target lattice. -/
theorem no_donor_width (D : A10.PrefixDonor U S P a t) (hP : StandingProfile U S P a)
    (ha : 0 < a) {h : ℕ} (hh : 2 * D.k ≤ h) (hdh : D.d ∣ h)
    (hdn : ∀ᶠ n in U, D.d ∣ n) :
    ¬ (D.left h < 1 ∧ (D.d : ℝ) * a < D.right h - D.left h) := by
  let x (n : ℕ) := leastPositive (S n)
  let y (n : ℕ) := D.d * x n
  have hx := leastPositive_actualPeriod hP ha
  have hy : IsActualPeriod U S y ((D.d : ℝ) * a) := by
    refine ⟨hx.mem.mono (fun n hn => ?_), ?_, mul_pos (Nat.cast_pos.mpr D.d_pos) ha⟩
    · simpa only [y, x, Nat.nsmul_eq_mul] using (S n).nsmul_mem hn D.d
    · simpa only [y, Nat.cast_mul, mul_div_assoc] using hP.scale.const_mul (D.d : ℝ)
  have hclass : ∀ᶠ n : ℕ in U, (n : ZMod D.d) = h * D.r := by
    filter_upwards [hdn] with n hn
    rw [(ZMod.natCast_eq_zero_iff n D.d).mpr hn, (ZMod.natCast_eq_zero_iff h D.d).mpr hdh, zero_mul]
  exact D.no_padded hP hh hy hclass (Eventually.of_forall fun n => dvd_mul_right _ _)

end Erdos361.Row15
