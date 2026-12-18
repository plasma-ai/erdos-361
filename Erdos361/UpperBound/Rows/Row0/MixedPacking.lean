module

public import Erdos361.UpperBound.Rows.Row0.MixedWindow
import Erdos361.UpperBound.General.Windows
import Mathlib.Tactic.Linarith

/-! # Ordinary packing for mixed central windows -/

@[expose] public section

open Filter

namespace Erdos361.Row0

/-- The order floor makes the ordinary mixed-word packing bound uniform over all quotients. -/
theorem mixed_window_packing {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a : ℝ} {j h : ℕ} (hP : StandingProfile U S P a)
    (hdiv : ∀ᶠ n in U, 60060 ∣ n) (hexcess : 1 / 30 < P (7 / 30))
    (ha₁ : 11 / 1000 ≤ a) (ha₂ : a ≤ 2 / 45) (hh : 1 ≤ h)
    (hslot : (j : ℝ) * a ≤ 7 / 30)
    (hbudget : 4 * (7 / 30) + h * (7 / 30 - j * a) ≤ 1 + a) :
    4 * windowMass P a (7 / 30) + h * windowMass P a (7 / 30 - j * a) ≤
      (1 + ((h : ℝ) + 2) / 64) * a := by
  have ha : 0 ≤ a := by linarith
  have hhR : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  rcases mixed_window_bound hP hdiv hexcess ha₁ ha₂ hh hslot hbudget with hlarge |
    ⟨e, r₀, rⱼ, he, -, -, hr, hp₀, hpⱼ, -⟩
  · exact hlarge.trans (mul_le_mul_of_nonneg_right (by linarith) ha)
  · have heR : (64 : ℝ) ≤ e := by exact_mod_cast he
    have he₀ : (0 : ℝ) < e := by linarith
    have hcost : (4 : ℝ) * r₀ + h * (rⱼ : ℝ) ≤ e + h + 2 := by exact_mod_cast hr.2.2.1
    have hweight : (4 * (r₀ : ℝ) + h * rⱼ) / e ≤ 1 + ((h : ℝ) + 2) / 64 := by
      rw [div_le_iff₀ he₀]
      nlinarith only [hcost, mul_nonneg (sub_nonneg.mpr heR) (show 0 ≤ (h : ℝ) + 2 by linarith)]
    calc
      _ ≤ 4 * ((r₀ : ℝ) / e * a) + h * ((rⱼ : ℝ) / e * a) :=
        add_le_add (mul_le_mul_of_nonneg_left hp₀ (by norm_num))
          (mul_le_mul_of_nonneg_left hpⱼ hhR)
      _ = ((4 * (r₀ : ℝ) + h * rⱼ) / e) * a := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hweight ha

end Erdos361.Row0
