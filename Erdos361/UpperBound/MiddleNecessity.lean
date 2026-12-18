module

public import Erdos361.UpperBound.MiddleCertificate
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Necessity of the middle row bounds -/

public section

namespace Erdos361

private def MiddleScore.rationalValue (d : MiddleScore) (s : ℚ) : ℚ :=
  match d with
  | .seed k => ∑ j ∈ Finset.Icc 1 k,
      max 0 (min s ((j : ℚ) / k) - (j : ℚ) / (k + 1 : ℕ))
  | .ramp p => (∑ j ∈ Finset.range p, max 0 (s - (j : ℚ) / (p - 1 : ℕ))) / p
  | .four => s / 4

private theorem MiddleScore.cast_rationalValue (d : MiddleScore) (s : ℚ) :
    (d.rationalValue s : ℝ) = d.value (s : ℝ) := by
  cases d <;> simp only [rationalValue, MiddleScore.value, reciprocalSeedScore, primeRampScore]
  all_goals simp only [Rat.cast_sum, Rat.cast_max, Rat.cast_min, Rat.cast_sub, Rat.cast_div,
    Rat.cast_natCast, Rat.cast_zero, Rat.cast_ofNat]

private def MiddleScore.grid : MiddleScore → ℕ
  | .seed k => k
  | _ => 1

private def cellLo (r : MiddleRow) (d : MiddleScore) (i : ℕ) : ℚ :=
  max r.lo ((i : ℚ) / d.grid)

private def cellHi (r : MiddleRow) (d : MiddleScore) (i : ℕ) : ℚ :=
  min r.hi (((i + 1 : ℕ) : ℚ) / d.grid)

private def endpointCheck (r : MiddleRow) (d : MiddleScore) (i : ℕ) : Prop :=
  cellLo r d i ≤ cellHi r d i →
    d.rationalValue (cellLo r d i) ≤ r.slope * cellLo r d i + r.bias ∧
    d.rationalValue (cellHi r d i) ≤ r.slope * cellHi r d i + r.bias

private instance (r : MiddleRow) (d : MiddleScore) (i : ℕ) :
    Decidable (endpointCheck r d i) := by unfold endpointCheck; infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
private theorem endpoint_checks :
    ∀ r ∈ middleRows, ∀ d ∈ MiddleScore.all, d.Available r.divisor →
      ∀ i ∈ List.range (d.grid + 1), endpointCheck r d i := by
  decide +kernel

private theorem row_bounds : ∀ r ∈ middleRows, 0 ≤ r.lo ∧ r.hi ≤ 1 := by decide +kernel

private theorem grid_positive : ∀ d ∈ MiddleScore.all, 0 < d.grid := by decide +kernel

private theorem no_cap_inside (r : MiddleRow) (d : MiddleScore) (i : ℕ) :
    match d with
    | .seed k => ∀ j ∈ Finset.Icc 1 k, (j : ℚ) / k ≤ cellLo r d i ∨
        cellHi r d i ≤ (j : ℚ) / k
    | _ => True := by
  cases d with
  | seed k =>
    intro j _
    rcases le_or_gt j i with hj | hj
    · left
      exact (div_le_div_of_nonneg_right (by exact_mod_cast hj) (Nat.cast_nonneg k)).trans
        (le_max_right ..)
    · right
      exact (min_le_right ..).trans
        (div_le_div_of_nonneg_right (by exact_mod_cast hj : ((i+1 : ℕ) : ℚ) ≤ j) (Nat.cast_nonneg k))
  | ramp p => trivial
  | four => trivial

namespace MiddleScore

/-- An affine upper bound at both endpoints controls the score between them
when no seed band reaches its cap in the open interval. -/
theorem value_le_affine_on {d : MiddleScore} {a b m h : ℚ} {s : ℝ}
    (ha : (a : ℝ) ≤ s) (hb : s ≤ (b : ℝ))
    (hcut : match d with
      | .seed k => ∀ j ∈ Finset.Icc 1 k, (j : ℚ) / k ≤ a ∨ b ≤ (j : ℚ) / k
      | _ => True)
    (hleft : d.value (a : ℝ) ≤ (m : ℝ) * a + h)
    (hright : d.value (b : ℝ) ≤ (m : ℝ) * b + h) :
    d.value s ≤ (m : ℝ) * s + h := by
  by_cases hab : (a : ℝ) = b
  · have heq : s = a := by linarith
    simpa [heq] using hleft
  let D := (b : ℝ) - a
  let A := (b : ℝ) - s
  let B := s - (a : ℝ)
  have hD : 0 < D := sub_pos.mpr (lt_of_le_of_ne (ha.trans hb) hab)
  have hA : 0 ≤ A := sub_nonneg.mpr hb
  have hB : 0 ≤ B := sub_nonneg.mpr ha
  have hinge (t : ℝ) : D * max 0 (s - t) ≤
      A * max 0 ((a : ℝ) - t) + B * max 0 ((b : ℝ) - t) := by
    rw [mul_max_of_nonneg _ _ hD.le, mul_zero]
    apply max_le (add_nonneg (mul_nonneg hA (le_max_left ..)) (mul_nonneg hB (le_max_left ..)))
    calc
      D * (s - t) = A * ((a : ℝ) - t) + B * ((b : ℝ) - t) := by dsimp [D, A, B]; ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (le_max_right ..) hA)
        (mul_le_mul_of_nonneg_left (le_max_right ..) hB)
  have hscore : D * d.value s ≤ A * d.value a + B * d.value b := by
    cases d with
    | seed k =>
      simp only [value, reciprocalSeedScore, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro j hj
      rcases hcut j hj with hcap | hcap
      · have ht : (j : ℝ) / k ≤ a := by
          simpa only [Rat.cast_div, Rat.cast_natCast] using (Rat.cast_le (K := ℝ)).mpr hcap
        rw [min_eq_right (ht.trans ha), min_eq_right ht, min_eq_right ((ht.trans ha).trans hb)]
        dsimp [D, A, B]
        exact le_of_eq (by ring)
      · have ht : (b : ℝ) ≤ (j : ℝ) / k := by
          simpa only [Rat.cast_div, Rat.cast_natCast] using (Rat.cast_le (K := ℝ)).mpr hcap
        rw [min_eq_left (hb.trans ht), min_eq_left ((ha.trans hb).trans ht), min_eq_left ht]
        exact hinge _
    | ramp p =>
      simp only [value, primeRampScore, ← mul_div_assoc, ← add_div]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg p)
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun j _ => hinge _
    | four =>
      simp only [value, D, A, B]
      exact le_of_eq (by ring)
  apply (mul_le_mul_iff_right₀ hD).mp
  calc
    D * d.value s ≤ A * d.value a + B * d.value b := hscore
    _ ≤ A * ((m : ℝ) * a + h) + B * ((m : ℝ) * b + h) :=
      add_le_add (mul_le_mul_of_nonneg_left hleft hA) (mul_le_mul_of_nonneg_left hright hB)
    _ = D * ((m : ℝ) * s + h) := by dsimp [D, A, B]; ring

end MiddleScore

/-- Every construction available on a middle row lies below that row's
affine upper bound throughout its closed interval. -/
theorem middle_row_score_le {r : MiddleRow} (hr : r ∈ middleRows) {s : ℝ}
    (hlo : (r.lo : ℝ) ≤ s) (hhi : s ≤ (r.hi : ℝ)) {d : MiddleScore}
    (hd : d ∈ MiddleScore.all) (hav : d.Available r.divisor) :
    d.value s ≤ (r.slope : ℝ) * s + r.bias := by
  obtain ⟨h0, h1⟩ := row_bounds r hr
  have hs0 : 0 ≤ s := (by exact_mod_cast h0 : (0 : ℝ) ≤ r.lo).trans hlo
  have hs1 : s ≤ 1 := hhi.trans (by exact_mod_cast h1)
  have hgrid : (0 : ℝ) < d.grid := by exact_mod_cast grid_positive d hd
  let i := ⌊s * d.grid⌋₊
  have hleft : (i : ℝ) ≤ s * d.grid := Nat.floor_le (mul_nonneg hs0 hgrid.le)
  have hright : s * d.grid < (i : ℝ) + 1 := Nat.lt_floor_add_one _
  have hi : i ≤ d.grid := by
    have h := mul_le_mul_of_nonneg_right hs1 hgrid.le
    rw [one_mul] at h
    exact_mod_cast hleft.trans h
  have ha : (cellLo r d i : ℝ) ≤ s := by
    unfold cellLo
    push_cast
    apply max_le hlo
    exact (div_le_iff₀ hgrid).mpr hleft
  have hb : s ≤ (cellHi r d i : ℝ) := by
    unfold cellHi
    push_cast
    apply le_min hhi
    exact (le_div_iff₀ hgrid).mpr hright.le
  have hcheck := endpoint_checks r hr d hd hav i (List.mem_range.mpr (by omega))
  unfold endpointCheck at hcheck
  have hab : cellLo r d i ≤ cellHi r d i := by exact_mod_cast ha.trans hb
  obtain ⟨hcheckA, hcheckB⟩ := hcheck hab
  apply MiddleScore.value_le_affine_on ha hb (no_cap_inside r d i)
  · rw [← MiddleScore.cast_rationalValue]
    exact_mod_cast hcheckA
  · rw [← MiddleScore.cast_rationalValue]
    exact_mod_cast hcheckB

end Erdos361
