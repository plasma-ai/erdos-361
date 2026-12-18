module

public import Erdos361.UpperBound.Rows.Row16.R40Pure
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Reciprocal steps and the exact R40 tiny-loss envelope -/

@[expose] public section

open Filter Topology
open scoped BigOperators

namespace Erdos361.Row16

open Certificates (NQ)
open Certificates.Row16R40Rates (rate)

/-- As the trimmed distance reaches this knot, arity h becomes available. -/
noncomputable def r40TinyKnot (h : ℕ) : ℝ := 1 / 4 - 1 / (h : ℝ)

/-- The decrease of the checked pure-window rate at the knot. -/
noncomputable def r40TinyDelta (h : ℕ) : ℝ := pureRate (h - 1) - pureRate h

/-- Total decrease of the pure-window rate at all knots reached by the trim. -/
noncomputable def r40TinyGain (w : ℝ) : ℝ :=
  ∑ h ∈ Finset.Icc 5 15, if r40TinyKnot h ≤ w then r40TinyDelta h else 0

/-- The continuous piecewise-linear part of the tiny loss, before the rectangle charge. -/
noncomputable def r40TinyPrimitive (w : ℝ) : ℝ :=
  pureRate 4 * w - ∑ h ∈ Finset.Icc 5 15, r40TinyDelta h * max 0 (w - r40TinyKnot h)

/-- The upper window rate at the indicated trim distance. -/
noncomputable def r40TinyRate (w : ℝ) : ℝ := pureRate 4 - r40TinyGain w

/-- The exact R40 tiny loss used in the donor certificate. -/
noncomputable def r40TinyLoss (U w : ℝ) : ℝ :=
  if U ≤ 6 / 23 then pureRate 4 * w else r40TinyPrimitive w + (1 / 1000) * r40TinyGain w

private theorem rateDescends_ok :
    (List.range' 5 11).all (fun h => NQ.le (rate h) (rate (Nat.sub h 1))) = true := by
  decide +kernel

/-- Every step of the checked tiny rate is a decrease. -/
theorem r40TinyDelta_nonneg {h : ℕ} (hh : h ∈ Finset.Icc 5 15) : 0 ≤ r40TinyDelta h := by
  obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hh
  have hm : h ∈ List.range' 5 11 := List.mem_range'.mpr ⟨h - 5, by omega, by omega⟩
  have hc := (NQ.le_iff _ _).mp (List.all_eq_true.mp rateDescends_ok h hm)
  exact sub_nonneg.mpr ((Rat.cast_le (K := ℝ)).mpr hc)

private theorem knot_mono {h k : ℕ} (hh : 0 < h) (hk : h ≤ k) :
    r40TinyKnot h ≤ r40TinyKnot k := by
  unfold r40TinyKnot
  exact sub_le_sub_left (one_div_le_one_div_of_le (Nat.cast_pos.mpr hh) (Nat.cast_le.mpr hk)) _

private theorem knot_pos {h : ℕ} (hh : 5 ≤ h) : 0 < r40TinyKnot h := by
  have h₅ : (5 : ℝ) ≤ h := Nat.cast_le.mpr hh
  have hb := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 5) h₅
  unfold r40TinyKnot
  linarith only [hb]

private theorem sum_rateSteps {k : ℕ} (hk : 4 ≤ k) :
    (∑ h ∈ Finset.Icc 5 k, r40TinyDelta h) = pureRate 4 - pureRate k := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, r40TinyDelta, Nat.add_sub_cancel]
    ring

/-- The step rate is attained by a checked arity that meets the reciprocal budget. -/
theorem r40TinyRate_exists {w : ℝ} (hw : 0 ≤ w) :
    ∃ h : ℕ, 4 ≤ h ∧ h ≤ 15 ∧ (h : ℝ) * (1 / 4 - w) ≤ 1 ∧ r40TinyRate w = pureRate h := by
  classical
  let E := (Finset.Icc 4 15).filter fun h => r40TinyKnot h ≤ w
  have h₄ : 4 ∈ E := Finset.mem_filter.mpr ⟨by simp, by simpa [r40TinyKnot] using hw⟩
  let h := E.max' ⟨4, h₄⟩
  have hh := Finset.mem_filter.mp (E.max'_mem ⟨4, h₄⟩)
  obtain ⟨hh₄, hh₁₅⟩ := Finset.mem_Icc.mp hh.1
  have hhr : (0 : ℝ) < h := Nat.cast_pos.mpr (by omega)
  have hBudget : (h : ℝ) * (1 / 4 - w) ≤ 1 := by
    rw [mul_comm, ← le_div_iff₀ hhr]
    have hm : r40TinyKnot h ≤ w := hh.2
    unfold r40TinyKnot at hm
    linarith only [hm]
  have hSet : (Finset.Icc 5 15).filter (fun k => r40TinyKnot k ≤ w) = Finset.Icc 5 h := by
    ext k
    constructor
    · intro hk
      obtain ⟨hkI, hkW⟩ := Finset.mem_filter.mp hk
      have hkI' := Finset.mem_Icc.mp hkI
      have hkE : k ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hkI'.2⟩, hkW⟩
      exact Finset.mem_Icc.mpr ⟨hkI'.1, Finset.le_max' _ _ hkE⟩
    · intro hk
      obtain ⟨hk₅, hkh⟩ := Finset.mem_Icc.mp hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk₅, hkh.trans hh₁₅⟩,
        (knot_mono (by omega) hkh).trans hh.2⟩
  refine ⟨h, hh₄, hh₁₅, hBudget, ?_⟩
  rw [r40TinyRate, r40TinyGain, ← Finset.sum_filter, hSet, sum_rateSteps hh₄]
  ring

private theorem tinyGain_zero : r40TinyGain 0 = 0 := by
  unfold r40TinyGain
  exact Finset.sum_eq_zero fun h hh => ite_eq_right (not_le.mpr (knot_pos (Finset.mem_Icc.mp hh).1))

private theorem tinyPrimitive_zero : r40TinyPrimitive 0 = 0 := by
  unfold r40TinyPrimitive
  rw [mul_zero, Finset.sum_eq_zero, sub_zero]
  intro h hh
  rw [zero_sub, max_eq_left (neg_nonpos.mpr (knot_pos (Finset.mem_Icc.mp hh).1).le), mul_zero]

/-- The primitive is continuous, including all of its reciprocal knots. -/
theorem continuous_r40TinyPrimitive : Continuous r40TinyPrimitive := by
  unfold r40TinyPrimitive
  exact (continuous_const.mul continuous_id).sub (continuous_finsetSum _ fun h _ =>
    continuous_const.mul (continuous_const.max (continuous_id.sub continuous_const)))

/-- The total reduction in the window rate is nonnegative and nondecreasing. -/
theorem r40TinyGain_nonneg (w : ℝ) : 0 ≤ r40TinyGain w := by
  unfold r40TinyGain
  apply Finset.sum_nonneg
  intro h hh
  split_ifs
  · exact r40TinyDelta_nonneg hh
  · exact le_rfl

/-- A sequence approaching a trim knot has eventual gain bounded by the gain at
that knot. This is the one-sided continuity needed by the rounding error. -/
theorem r40TinyGain_eventually_le {ι : Type*} {l : Filter ι} {W : ι → ℝ} {w : ℝ}
    (hW : Tendsto W l (𝓝 w)) : ∀ᶠ n in l, r40TinyGain (W n) ≤ r40TinyGain w := by
  have hstep : ∀ᶠ n in l, ∀ h ∈ Finset.Icc 5 15, r40TinyKnot h ≤ W n → r40TinyKnot h ≤ w := by
    apply (eventually_all_finset _).mpr
    intro h _
    by_cases hh : r40TinyKnot h ≤ w
    · exact Eventually.of_forall fun _ _ => hh
    · exact (hW.eventually (gt_mem_nhds (lt_of_not_ge hh))).mono fun _ hn hp => (not_le_of_gt hn hp).elim
  filter_upwards [hstep] with n hn
  unfold r40TinyGain
  refine Finset.sum_le_sum fun h hh => ?_
  by_cases hp : r40TinyKnot h ≤ W n
  · rw [ite_eq_left hp, ite_eq_left (hn h hh hp)]
  · rw [ite_eq_right hp]
    split_ifs
    · exact r40TinyDelta_nonneg hh
    · exact le_rfl

private theorem hinge_increment_le {u α τ : ℝ} (hα : 0 ≤ α) :
    max 0 (u + α - τ) - max 0 (u - τ) ≤ if τ ≤ u + α then α else 0 := by
  by_cases h : τ ≤ u + α
  · rw [ite_eq_left h, max_eq_right (sub_nonneg.mpr h)]
    linarith only [le_max_right 0 (u - τ)]
  · rw [ite_eq_right h, max_eq_left (sub_nonpos.mpr (le_of_not_ge h)),
      max_eq_left (sub_nonpos.mpr (by linarith only [le_of_not_ge h, hα]))]
    simp

private theorem tiny_step_bound {u α : ℝ} (hα : 0 ≤ α) :
    α * r40TinyRate u ≤ r40TinyPrimitive (u + α) - r40TinyPrimitive u +
      α * (r40TinyGain (u + α) - r40TinyGain u) := by
  unfold r40TinyRate r40TinyPrimitive r40TinyGain
  have hsum := Finset.sum_le_sum (s := Finset.Icc 5 15) fun h hh =>
    mul_le_mul_of_nonneg_left (hinge_increment_le (u := u) (τ := r40TinyKnot h) hα)
      (r40TinyDelta_nonneg hh)
  simp_rw [mul_sub] at hsum
  rw [Finset.sum_sub_distrib] at hsum
  have hE : (∑ h ∈ Finset.Icc 5 15, r40TinyDelta h * (if r40TinyKnot h ≤ u + α then α else 0)) =
      α * ∑ h ∈ Finset.Icc 5 15, (if r40TinyKnot h ≤ u + α then r40TinyDelta h else 0) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro h _
    split_ifs <;> ring
  rw [hE] at hsum
  linarith only [hsum]

/-- The rectangle error telescopes across an arbitrary number of whole periods.
The only error term is one period times the total rate decrease. -/
theorem r40_tiny_rectangles {α : ℝ} (hα : 0 ≤ α) (j : ℕ) :
    (∑ i ∈ Finset.range j, α * r40TinyRate ((i : ℝ) * α)) ≤
      r40TinyPrimitive ((j : ℝ) * α) + α * r40TinyGain ((j : ℝ) * α) := by
  induction j with
  | zero => simp [tinyPrimitive_zero, tinyGain_zero]
  | succ j ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ, add_mul, one_mul]
    linarith only [ih, tiny_step_bound (u := (j : ℝ) * α) hα]

end Erdos361.Row16
