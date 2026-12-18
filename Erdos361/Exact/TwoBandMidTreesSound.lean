module

public import Erdos361.Certificates.T6HighDonor.Sound
import Erdos361.Certificates.T6HighDonor.Three
import Erdos361.Certificates.T6HighDonor.Unit
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push

/-!
# The two receiver trees with a closed mass floor

The affine bound for the donor enters only the box estimate and
the Lev leaves. Both comparisons are non-strict. The remaining
leaves use the same reflected intervals and strict overlap tests.
-/

@[expose] public section

namespace Erdos361.Certificates.T6HighDonor

open T6HighShell

/-- The affine donor constraints at the seam `(d, h)` in the variables `a`, the span
excess `Δ = b - a - d p` and `w = a + d p`. -/
structure ClosedSeam (d h : ℕ) (a Δ w : ℝ) : Prop where
  /-- Packing bounds the span below. -/
  nonneg : 0 ≤ Δ
  /-- The donor ends at the cutoff `S - 4 a`. -/
  top : Δ + 4 * a + w ≤ 921 / 3080
  /-- The donor mass is at least `B - 7 a / 8`. -/
  floor : d * (3 / 56) + (1 - 7 * d / 8) * a ≤ w
  /-- The donor interval of arity `h` ends at or below the target. -/
  right : h * w + ((h : ℝ) - 2) * Δ ≤ 1
  /-- The donor interval of arity `h + d` begins at or above the target. -/
  left : 1 ≤ ((h : ℝ) + d) * a + 2 * Δ
  /-- Packing bounds the span above. -/
  packing : Δ ≤ w - a

/-- The box of a node contains the actual variables. -/
private theorem closed_bounds_sound {d h : ℕ} (hh : 2 < h) {l u D₀ D₁ : ℚ} {a Δ w : ℝ}
    (hs : ClosedSeam d h a Δ w) (hl : (l : ℝ) ≤ a) (hu : a ≤ u) (h₀ : (D₀ : ℝ) ≤ Δ) (h₁ : Δ ≤ D₁) :
    ((bounds d h l u D₀ D₁).K : ℝ) ≤ w ∧ ((bounds d h l u D₀ D₁).lower : ℝ) ≤ Δ ∧
      Δ ≤ (bounds d h l u D₀ D₁).upper := by
  set K := (bounds d h l u D₀ D₁).K with hKdef
  have hK : (K : ℝ) ≤ w := by
    have hf := hs.floor
    simp only [hKdef, bounds]
    split_ifs with hslope
    · have hs' := (Rat.cast_le (K := ℝ)).mpr hslope.le
      push_cast [benchmark] at hs' ⊢
      nlinarith only [hf, mul_le_mul_of_nonneg_left hl hs']
    · have hs' := (Rat.cast_le (K := ℝ)).mpr (le_of_not_gt hslope)
      push_cast [benchmark] at hs' ⊢
      nlinarith only [hf, mul_le_mul_of_nonpos_left hu hs']
  have hh' : (2 : ℝ) < h := by exact_mod_cast hh
  have hlower : (bounds d h l u D₀ D₁).lower = max D₀ (max 0 ((1 - (h + d) * u) / 2)) := rfl
  have hupper : (bounds d h l u D₀ D₁).upper =
      min D₁ (min (anchor - 4 * l - K) ((1 - h * K) / (h - 2))) := rfl
  refine ⟨hK, ?_, ?_⟩
  · rw [hlower, Rat.cast_max, Rat.cast_max, Rat.cast_zero]
    refine max_le h₀ (max_le hs.nonneg ?_)
    push_cast
    have := hs.left
    have hd : (0 : ℝ) ≤ h + d := by positivity
    nlinarith only [this, mul_le_mul_of_nonneg_left hu hd]
  · rw [hupper, Rat.cast_min, Rat.cast_min]
    refine le_min h₁ (le_min ?_ ?_)
    · rw [Rat.cast_sub, Rat.cast_sub, show ((anchor : ℚ) : ℝ) = 921 / 3080 by norm_num [anchor]]
      push_cast
      linarith only [hs.top, hl, hK]
    · rw [Rat.cast_div, le_div_iff₀ (by push_cast; linarith only [hh'])]
      push_cast
      have hhw := mul_le_mul_of_nonneg_left hK (by linarith only [hh'] : (0 : ℝ) ≤ h)
      linarith only [hs.right, hhw]

/-- A Lev leaf excludes the seam on its scale interval. -/
private theorem closed_lev_sound {d h : ℕ} {l u : ℚ} (hc : infeasible (levRows d h l u) = true)
    {a Δ w : ℝ} (hs : ClosedSeam d h a Δ w) (hl : (l : ℝ) ≤ a) (hu : a ≤ u) : False := by
  apply infeasible_sound hc ![Δ, a, w]
  intro r hr
  simp only [levRows, List.mem_cons, List.not_mem_nil, or_false] at hr
  have hf := hs.floor
  have hr' := hs.right
  have hl' := hs.left
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Bound.Holds, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;> push_cast [anchor, benchmark] <;>
    linarith only [hs.nonneg, hs.top, hf, hr', hl', hs.packing, hl, hu]

section Physical

variable {d g : ℕ} {a Δ w : ℝ} {P : ℝ → ℝ} {Forb : ℕ → ℝ → ℝ → Prop}

/-- The checked leaves give strict mass loss even at the closed floor. -/
private theorem closed_check_sound {h : ℕ} (hh : 2 < h) (hg : g < d)
    (hp : Physical d g a Δ w P Forb) (hs : ClosedSeam d h a Δ w) :
    ∀ (t : Node) (l u D₀ D₁ : ℚ), check d h t l u D₀ D₁ = true → (l : ℝ) ≤ a → a ≤ u →
      (D₀ : ℝ) ≤ Δ → Δ ≤ D₁ → P (921 / 3080) < 3 / 56 := by
  intro t
  induction t with
  | lev =>
    intro l u D₀ D₁ hc hl hu _ _
    exact (closed_lev_sound hc hs hl hu).elim
  | empty =>
    intro l u D₀ D₁ hc hl hu h₀ h₁
    simp only [check, decide_eq_true_eq] at hc
    obtain ⟨-, hlo, hup⟩ := closed_bounds_sound hh hs hl hu h₀ h₁
    have hc' : ((bounds d h l u D₀ D₁).upper : ℝ) < (bounds d h l u D₀ D₁).lower := by
      exact_mod_cast hc
    exact (hc'.not_ge (hlo.trans hup)).elim
  | leaf ms =>
    intro l u D₀ D₁ hc hl hu h₀ h₁
    simp only [check, List.all_eq_true, List.mem_range] at hc
    obtain ⟨hK, hlo, hup⟩ := closed_bounds_sound hh hs hl hu h₀ h₁
    exact mode_sound hp hl hu hK hlo hup (hc g hg)
  | splitScale t₁ t₂ ih₁ ih₂ =>
    intro l u D₀ D₁ hc hl hu h₀ h₁
    simp only [check, Bool.and_eq_true] at hc
    obtain ⟨-, hlo, hup⟩ := closed_bounds_sound hh hs hl hu h₀ h₁
    rcases le_total a (((l + u) / 2 : ℚ) : ℝ) with hm | hm
    · exact ih₁ _ _ _ _ hc.1 hl hm hlo hup
    · exact ih₂ _ _ _ _ hc.2 hm hu hlo hup
  | splitSpan t₁ t₂ ih₁ ih₂ =>
    intro l u D₀ D₁ hc hl hu h₀ h₁
    simp only [check, Bool.and_eq_true] at hc
    obtain ⟨-, hlo, hup⟩ := closed_bounds_sound hh hs hl hu h₀ h₁
    rcases le_total Δ ((((bounds d h l u D₀ D₁).lower + (bounds d h l u D₀ D₁).upper) / 2 : ℚ) : ℝ)
      with hm | hm
    · exact ih₁ _ _ _ _ hc.1 hl hu hlo hm
    · exact ih₂ _ _ _ _ hc.2 hl hu hm hup

end Physical

/-- At the unit-step seam `h = 16`, the physical facts bound the anchor mass below `B`
throughout `[1223/23100, S/5]`. -/
theorem unit_closed_bound {d g : ℕ} (hd : d = 1) (hg : g < d) {a Δ w : ℝ} {P : ℝ → ℝ}
    {Forb : ℕ → ℝ → ℝ → Prop} (hp : Physical d g a Δ w P Forb) (hs : ClosedSeam d 16 a Δ w)
    (hl : 1223 / 23100 ≤ a) (hu : a ≤ 921 / 15400) : P (921 / 3080) < 3 / 56 := by
  subst hd
  exact closed_check_sound (by norm_num) hg hp hs unitTree _ _ _ _ unitTree_checked
    (by norm_num; exact hl) (by norm_num; exact hu) (by norm_num; exact hs.nonneg)
    (by norm_num; linarith only [hs.top, hs.floor, hl, hu])

/-- At the step-three seam `h = 15`, the physical facts bound the anchor mass below `B`
throughout `[1223/23100, S/5]`, for every residue of the least element. -/
theorem three_closed_bound {d g : ℕ} (hd : d = 3) (hg : g < d) {a Δ w : ℝ} {P : ℝ → ℝ}
    {Forb : ℕ → ℝ → ℝ → Prop} (hp : Physical d g a Δ w P Forb) (hs : ClosedSeam d 15 a Δ w)
    (hl : 1223 / 23100 ≤ a) (hu : a ≤ 921 / 15400) : P (921 / 3080) < 3 / 56 := by
  subst hd
  exact closed_check_sound (by norm_num) hg hp hs threeTree _ _ _ _ threeTree_checked
    (by norm_num; exact hl) (by norm_num; exact hu) (by norm_num; exact hs.nonneg)
    (by norm_num; linarith only [hs.top, hs.floor, hl, hu])

end Erdos361.Certificates.T6HighDonor
