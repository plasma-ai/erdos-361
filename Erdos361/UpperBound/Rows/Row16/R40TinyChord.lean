module

public import Erdos361.UpperBound.Rows.Row16.R40TinyRates
public import Erdos361.UpperBound.Rows.Row16.R40DonorGates
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Chord domination between the reciprocal knots of the tiny loss -/

@[expose] public section

open scoped BigOperators

namespace Erdos361.Row16

/-- An affine interpolation between the checked values at the two endpoints. -/
noncomputable def r40TinyChord (l u w L U : ℝ) : ℝ :=
  let θ := (w - l) / (u - l)
  (1 - θ) * L + θ * U

private theorem r40TinyGain_mono : Monotone r40TinyGain := by
  intro x y hxy
  unfold r40TinyGain
  apply Finset.sum_le_sum
  intro h hh
  by_cases hx : r40TinyKnot h ≤ x
  · rw [ite_eq_left hx, ite_eq_left (hx.trans hxy)]
  · rw [ite_eq_right hx]
    split_ifs
    · exact r40TinyDelta_nonneg hh
    · exact le_rfl

/-- The endpoint interpolation bounds the exact tiny loss between consecutive
reciprocal knots. A correction jump is charged at the right endpoint. -/
theorem r40TinyLoss_le_chord {U l u w : ℝ} (hlu : l < u) (hl : l ≤ w) (hu : w ≤ u)
    (hno : ∀ h ∈ Finset.Icc 5 15, ¬ (l < r40TinyKnot h ∧ r40TinyKnot h < u)) :
    r40TinyLoss U w ≤ r40TinyChord l u w (r40TinyLoss U l) (r40TinyLoss U u) := by
  let θ := (w - l) / (u - l)
  have hD := sub_pos.mpr hlu
  have hθ₀ : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hl) hD.le
  have hW : w = (1 - θ) * l + θ * u := by
    dsimp [θ]
    field_simp [hD.ne']
    ring
  have hP : r40TinyPrimitive w = (1 - θ) * r40TinyPrimitive l + θ * r40TinyPrimitive u := by
    have hH (h : ℕ) (hh : h ∈ Finset.Icc 5 15) :
        max 0 (w - r40TinyKnot h) = (1 - θ) * max 0 (l - r40TinyKnot h) +
          θ * max 0 (u - r40TinyKnot h) := by
      by_cases hk : r40TinyKnot h ≤ l
      · rw [max_eq_right (sub_nonneg.mpr (hk.trans hl)), max_eq_right (sub_nonneg.mpr hk),
          max_eq_right (sub_nonneg.mpr (hk.trans hlu.le))]
        linarith only [hW]
      · have hk' : u ≤ r40TinyKnot h := le_of_not_gt fun hlt => hno h hh ⟨lt_of_not_ge hk, hlt⟩
        simp only [max_eq_left (sub_nonpos.mpr (hu.trans hk')), max_eq_left (sub_nonpos.mpr hk'),
          max_eq_left (sub_nonpos.mpr (hlu.le.trans hk')), mul_zero, add_zero]
    have hsum :
        (∑ h ∈ Finset.Icc 5 15, r40TinyDelta h * max 0 (w - r40TinyKnot h)) =
          (1 - θ) * (∑ h ∈ Finset.Icc 5 15, r40TinyDelta h * max 0 (l - r40TinyKnot h)) +
            θ * (∑ h ∈ Finset.Icc 5 15, r40TinyDelta h * max 0 (u - r40TinyKnot h)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun h hh => by rw [hH h hh]; ring
    have hBase := congrArg (fun x : ℝ => pureRate 4 * x) hW
    unfold r40TinyPrimitive
    linarith only [hsum, hBase]
  have hG : r40TinyGain w ≤ (1 - θ) * r40TinyGain l + θ * r40TinyGain u := by
    by_cases h : w = u
    · have h1 : θ = 1 := by dsimp [θ]; rw [h, div_self hD.ne']
      rw [h, h1, sub_self, zero_mul, one_mul, zero_add]
    · have hwu := lt_of_le_of_ne hu h
      have heq : r40TinyGain w = r40TinyGain l := by
        unfold r40TinyGain
        apply Finset.sum_congr rfl
        intro j hj
        have hiff : r40TinyKnot j ≤ w ↔ r40TinyKnot j ≤ l := by
          refine ⟨?_, fun h => h.trans hl⟩
          intro hk
          by_contra! h
          exact hno j hj ⟨h, hk.trans_lt hwu⟩
        by_cases hk : r40TinyKnot j ≤ w
        · rw [ite_eq_left hk, ite_eq_left (hiff.mp hk)]
        · rw [ite_eq_right hk, ite_eq_right (fun h => hk (hiff.mpr h))]
      have hm := mul_le_mul_of_nonneg_left (r40TinyGain_mono hlu.le) hθ₀
      linarith only [heq, hm]
  change _ ≤ (1 - θ) * r40TinyLoss U l + θ * r40TinyLoss U u
  unfold r40TinyLoss
  by_cases hU : U ≤ 6 / 23
  · simp only [ite_eq_left hU]
    rw [hW]
    ring_nf
    exact le_rfl
  · simp only [ite_eq_right hU]
    linarith only [hP, hG]

/-- Raising the certified donor mass preserves all of its analytic alternatives. -/
theorem r40DonorGates_mono_mass {retain : Bool} {a v b z z' : ℝ} (hz : z ≤ z')
    (hg : R40DonorGates retain a v b z) : R40DonorGates retain a v b z' := by
  have hspan : b - v < 6 * z' := by linarith only [hg.2.1, hz]
  refine ⟨hg.1.trans_le hz, hspan, fun d k hd hk hdk => ?_⟩
  rcases hg.2.2 d k hd hk hdk with h | ⟨h, hh, hdvd, hL, hR⟩
  · exact Or.inl (h.trans_le (mul_le_mul_of_nonneg_left hz (by positivity)))
  have hhR : (2 : ℝ) * k ≤ h := by exact_mod_cast hh
  have hC : 0 ≤ (h : ℝ) - k + 1 := by linarith only [hhR, Nat.cast_nonneg (α := ℝ) k]
  have hRz := mul_le_mul_of_nonneg_left hz (show 0 ≤ (k : ℝ) * (h - (k : ℝ) + 1) * d by positivity)
  have hLz := mul_le_mul_of_nonneg_left hz (show 0 ≤ (k : ℝ) * (k + 1) * d by positivity)
  have hLeft : r40Left retain v b z' d k h ≤ r40Left retain v b z d k h := by
    unfold r40Left
    split_ifs
    · linarith only [hLz]
    · linarith only [hRz]
  refine Or.inr ⟨h, hh, hdvd, hLeft.trans_lt hL, ?_⟩
  rcases hR with h | ⟨hwide, hw⟩ | ⟨hshort, hw | hw⟩
  · exact Or.inl (h.trans_le (by unfold r40Right; linarith only [hRz]))
  · have hgap : 0 ≤ (h : ℝ) - 2 * k + 2 := by linarith only [hhR]
    have hW := mul_le_mul_of_nonneg_left hz
      (show 0 ≤ (k : ℝ) * (h - 2 * k + 2) * d by positivity)
    exact Or.inr (Or.inl ⟨hwide, hw.trans_le hW⟩)
  · have hgap : 0 ≤ (h : ℝ) - 2 * k := sub_nonneg.mpr hhR
    have hW := mul_le_mul_of_nonneg_left hz
      (show 0 ≤ ((h : ℝ) - 2 * k) * (k + 1) * d by positivity)
    exact Or.inr (Or.inr ⟨hshort, Or.inl (hw.trans_le hW)⟩)
  · have hW := mul_le_mul_of_nonneg_left hz
      (show 0 ≤ (2 : ℝ) * k * (k + 1) * d by positivity)
    exact Or.inr (Or.inr ⟨hshort, Or.inr (hw.trans_le (by unfold r40WidthSpan; linarith only [hW]))⟩)

end Erdos361.Row16
