module

public import Erdos361.UpperBound.Rows.T7.LevPrefix
public import Erdos361.UpperBound.Rows.Row22.Ceilings
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The moving Lev cost in the window cells of Row 22 -/

@[expose] public section

open Filter

namespace Erdos361.Row22

open Shared

/-- The Lev cost vanishes at a nonpositive height. -/
noncomputable def levBoundZero (t C : ℝ) : ℝ := if 0 < t then T7.levBound t C else 0

/-- The maximum of the Lev rows after the four conductor ceilings on the ramp. -/
noncomputable def windowLev (s t : ℝ) : ℝ :=
  max (max (max (levBoundZero t 1) (max (t / 16) 0))
    (max (levBoundZero t (7 / 20) / 8)
      (max (levBoundZero t (7 / 20) / 9) (levBoundZero t (ceilingThirteen s) / 13))))
    (levBoundZero t (1 - 2 * s) / 11)

/-- A height at or below zero has zero window prefix cost. -/
theorem windowLev_of_nonpos {s t : ℝ} (ht : t ≤ 0) : windowLev s t = 0 := by
  have ht' : t / 16 ≤ 0 := by linarith
  simp [windowLev, levBoundZero, not_lt.mpr ht, max_eq_right ht']

/-- The physical prefix satisfies the moving Lev cost at every height. -/
theorem profile_le_windowLev {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s t : ℝ} (hP : StandingProfile U S P a) (h420 : ∀ᶠ n in U, 420 ∣ n)
    (hs₁ : 91 / 240 ≤ s) (hs₂ : s ≤ 27 / 70) (ha : 0 ≤ a)
    (hex : (4 * s - 3 / 5) / 11 < P s) : P t ≤ windowLev s t := by
  by_cases ht : 0 < t
  · simpa only [windowLev, levBoundZero, ite_eq_left ht, max_eq_left (by positivity : 0 ≤ t / 16),
      T7.levPrefix] using T7.levPrefix_le_of_ceilings hP h420 ht (by norm_num) (by norm_num)
        (by linarith : 0 ≤ 1 - 2 * s) (by unfold ceilingThirteen; linarith)
        (not_labelTail_eight_nine (Or.inl rfl) hP h420 hs₁ hs₂ ha hex)
        (not_labelTail_eight_nine (Or.inr rfl) hP h420 hs₁ hs₂ ha hex)
        (not_labelTail_eleven hP hs₁ hs₂ hex) (not_labelTail_thirteen_affine hP hs₁ hs₂ hex)
  · rw [profile_of_nonpos hP.toIsProfile (le_of_not_gt ht)]
    rw [windowLev_of_nonpos (le_of_not_gt ht)]

private theorem levBoundZero_nonneg {t C : ℝ} (hC : 0 ≤ C) : 0 ≤ levBoundZero t C := by
  unfold levBoundZero
  split_ifs with ht
  · exact (T7.levBound_pos_le ht hC).1.le
  · exact le_rfl

private theorem levTerm_le_levBoundZero {t C : ℝ} (hC : 0 ≤ C) (i : ℕ) :
    (2 * t - C / (i + 1)) / (i + 2) ≤ levBoundZero t C := by
  unfold levBoundZero
  split_ifs with ht
  · exact T7.levTerm_le_levBound ht hC i
  · exact div_nonpos_of_nonpos_of_nonneg
      (by linarith [div_nonneg hC (show (0 : ℝ) ≤ i + 1 by positivity)]) (by positivity)

/-- The largest Lev term is jointly convex in the height and conductor ceiling. -/
private theorem levBound_mix {t u C D θ η : ℝ}
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hθ : 0 ≤ θ) (hη : 0 ≤ η) :
    levBoundZero (θ * t + η * u) (θ * C + η * D) ≤
      θ * levBoundZero t C + η * levBoundZero u D := by
  by_cases ht : 0 < θ * t + η * u
  · rw [levBoundZero, ite_eq_left ht]
    let k := ⌊(θ * C + η * D) / (θ * t + η * u)⌋₊
    have hsplit : T7.levBound (θ * t + η * u) (θ * C + η * D) =
        θ * ((2 * t - C / (k + 1)) / (k + 2)) + η * ((2 * u - D / (k + 1)) / (k + 2)) := by
      unfold T7.levBound
      change (2 * (θ * t + η * u) - (θ * C + η * D) / (k + 1)) / (k + 2) = _
      ring
    rw [hsplit]
    exact add_le_add (mul_le_mul_of_nonneg_left (levTerm_le_levBoundZero hC k) hθ)
      (mul_le_mul_of_nonneg_left (levTerm_le_levBoundZero hD k) hη)
  · rw [levBoundZero, ite_eq_right ht]
    exact add_nonneg (mul_nonneg hθ (levBoundZero_nonneg hC))
      (mul_nonneg hη (levBoundZero_nonneg hD))

/-- Interpolation in both the cutoff and the window height bounds the moving Lev cost. -/
theorem windowLev_mix {s r t u θ η : ℝ}
    (_hs₁ : 91 / 240 ≤ s) (hs₂ : s ≤ 27 / 70) (_hr₁ : 91 / 240 ≤ r) (hr₂ : r ≤ 27 / 70)
    (hθ : 0 ≤ θ) (hη : 0 ≤ η) (hsum : θ + η = 1) :
    windowLev (θ * s + η * r) (θ * t + η * u) ≤
      θ * windowLev s t + η * windowLev r u := by
  have hmax {x y x' y' z z' : ℝ} (hx : x ≤ θ * y + η * z)
      (hx' : x' ≤ θ * y' + η * z') :
      max x x' ≤ θ * max y y' + η * max z z' :=
    max_le (hx.trans (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hθ)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hη)))
      (hx'.trans (add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) hθ)
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hη)))
  have hrow {C D d : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (hd : 0 ≤ d) :
      levBoundZero (θ * t + η * u) (θ * C + η * D) / d ≤
        θ * (levBoundZero t C / d) + η * (levBoundZero u D / d) := by
    rw [mul_div_assoc', mul_div_assoc', ← add_div]
    exact div_le_div_of_nonneg_right (levBound_mix hC hD hθ hη) hd
  have h1 : θ * (1 : ℝ) + η * 1 = 1 := by linarith only [hsum]
  have h7 : θ * (7 / 20 : ℝ) + η * (7 / 20) = 7 / 20 := by linarith only [hsum]
  have h11 : 1 - 2 * (θ * s + η * r) = θ * (1 - 2 * s) + η * (1 - 2 * r) := by
    nlinarith only [hsum]
  have h13 : ceilingThirteen (θ * s + η * r) = θ * ceilingThirteen s + η * ceilingThirteen r := by
    unfold ceilingThirteen
    nlinarith only [hsum]
  unfold windowLev
  apply hmax
  · apply hmax
    · apply hmax
      · simpa only [h1] using levBound_mix (t := t) (u := u) zero_le_one zero_le_one hθ hη
      · exact hmax (le_of_eq (by ring)) (by simp)
    · apply hmax
      · simpa only [h7] using hrow (C := 7 / 20) (D := 7 / 20) (d := 8)
          (by norm_num) (by norm_num) (by norm_num)
      · apply hmax
        · simpa only [h7] using hrow (C := 7 / 20) (D := 7 / 20) (d := 9)
            (by norm_num) (by norm_num) (by norm_num)
        · rw [h13]
          exact hrow (by unfold ceilingThirteen; linarith) (by unfold ceilingThirteen; linarith) (by norm_num)
  · rw [h11]
    exact hrow (by linarith) (by linarith) (by norm_num)

end Erdos361.Row22
