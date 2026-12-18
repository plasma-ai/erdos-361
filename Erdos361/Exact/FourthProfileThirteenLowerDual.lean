module

public import Erdos361.Exact.FourthProfileThirteenLowerCosts
public import Erdos361.Exact.FourthProfileThirteenData
import Erdos361.Certificates.Dual
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The strict objective on a checked lower-wedge cell -/

@[expose] public section

open Filter

namespace Erdos361.Reciprocal

open Row25 Shared Certificates.Row3Gap

/-- Telescoping to the first empty prefix pays only the checked fee
for moving to the seam. The dual cost then rules out equality. -/
theorem fourth_thirteen_cell {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ}
    {P : ℝ → ℝ} {a s : ℝ} {L : LowerWedgeCell} {rows : List Row}
    (D : FourthThirteenData U S P a s) (ha : 1 / 40 ≤ a)
    (hcheck : lowerWedgeGeometryOK L = true) (hdual : lowerWedgeDualOK L rows = true)
    (hstrict : fourthThirteenStrict (L, rows) = true)
    (hsl : (L.slo : ℝ) ≤ s) (hsh : s ≤ (L.shi : ℝ))
    (hz₀ : (L.zlo : ℝ) * s ≤ a) (hz₁ : a ≤ (L.zhi : ℝ) * s)
    (hrow : ∀ r ∈ rows, ∑ i ∈ Finset.range L.windows, (coeff r i : ℝ) *
      windowMass P a (L.cutoff s a - (i : ℝ) * a) ≤ (r.cap : ℝ)) : False := by
  have hs := D.hl
  have hspos : 0 ≤ s := by linarith
  have hcut : L.cutoff s a ≤ s := by
    by_cases h : L.seam = true
    · simp only [lowerWedgeGeometryOK, h, ite_true, decide_eq_true_eq] at hcheck
      simp only [LowerWedgeCell.cutoff, h, ite_true]
      have hcap : 9 * (L.zhi : ℝ) ≤ 1 := by exact_mod_cast hcheck.2.1
      nlinarith only [hz₁, mul_le_mul_of_nonneg_right hcap hspos]
    · simp [LowerWedgeCell.cutoff, h]
  have hfee : s - L.cutoff s a ≤ (L.fee : ℝ) := by
    by_cases h : L.seam = true
    · simp only [lowerWedgeGeometryOK, h, ite_true, decide_eq_true_eq] at hcheck
      simp only [LowerWedgeCell.cutoff, h, ite_true] at hcut ⊢
      have hC : (L.shi : ℝ) * (1 - 9 * (L.zlo : ℝ)) ≤ (L.fee : ℝ) := by
        exact_mod_cast hcheck.2.2
      have hr : 0 ≤ 1 - 9 * (L.zlo : ℝ) := by
        have hspos' : 0 < s := by linarith
        by_contra! hneg
        have hb := mul_neg_of_neg_of_pos hneg hspos'
        nlinarith only [hcut, hz₀, hb]
      nlinarith only [hC, hz₀, mul_le_mul_of_nonneg_right hsh hr]
    · rw [lowerWedgeGeometryOK, ite_eq_right h, decide_eq_true_eq] at hcheck
      rw [LowerWedgeCell.cutoff, ite_eq_right h, sub_self]
      exact_mod_cast hcheck.2
  have hb : L.cutoff s a - (L.windows : ℝ) * a ≤ a := by
    by_cases h : L.seam = true
    · simp only [lowerWedgeGeometryOK, h, ite_true, decide_eq_true_eq] at hcheck
      simp only [LowerWedgeCell.cutoff, h, ite_true, hcheck.1, Nat.cast_ofNat]
      linarith
    · rw [lowerWedgeGeometryOK, ite_eq_right h, decide_eq_true_eq] at hcheck
      rw [LowerWedgeCell.cutoff, ite_eq_right h]
      have hK : 1 ≤ ((L.windows : ℝ) + 1) * (L.zlo : ℝ) := by exact_mod_cast hcheck.1
      have hK₀ : 0 ≤ (L.windows : ℝ) + 1 := by positivity
      nlinarith only [mul_le_mul_of_nonneg_left hz₀ hK₀, mul_le_mul_of_nonneg_right hK hspos]
  let m (i : ℕ) := windowMass P a (L.cutoff s a - (i : ℝ) * a)
  have hsum := windowTelescoping D.hP (L.cutoff s a) L.windows hb
  have hp : P s ≤ (∑ i ∈ Finset.range L.windows, m i) + (L.fee : ℝ) := by
    unfold m
    linarith only [hsum, hfee, profile_sub_le D.hP.toIsProfile hcut]
  have hm (i : ℕ) : 0 ≤ m i :=
    ((windowMassBounds U S P _ a D.hP.toIsProfile
      (leastPositive_actualPeriod D.hP (by linarith))).2.2 _).1
  simp only [lowerWedgeDualOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hdual
  obtain ⟨⟨hweight, hload⟩, -⟩ := hdual
  have hsum' : (∑ i ∈ Finset.range L.windows, m i) ≤
      (rows.map fun r => (r.weight : ℝ) * (r.cap : ℝ)).sum := by
    refine Certificates.sum_le_of_dual rows L.windows (fun r => (r.weight : ℝ))
      (fun r i => (coeff r i : ℝ)) (fun r => (r.cap : ℝ)) m hm ?_ hrow ?_
    · intro r hr
      have hw : (0 : ℚ) < r.weight := (hweight r hr).1
      exact_mod_cast hw.le
    · intro i hi
      have h : (1 : ℚ) ≤ load rows i := hload i (List.mem_range.mpr hi)
      have hc : (1 : ℝ) ≤ (load rows i : ℝ) := by exact_mod_cast h
      simpa only [load, Rat.cast_list_sum, List.map_map, Function.comp_def,
        Rat.cast_mul, Rat.cast_intCast] using hc
  have hcost : (rows.map fun r => (r.weight : ℝ) * (r.cap : ℝ)).sum + (L.fee : ℝ) <
      3 / 13 * (L.slo : ℝ) - 1 / 52 := by
    simp only [fourthThirteenStrict, decide_eq_true_eq] at hstrict
    simpa [Rat.cast_list_sum, List.map_map, Function.comp_def] using
      (Rat.cast_lt (K := ℝ)).mpr hstrict
  apply D.hm.not_lt
  unfold bound
  linarith only [hsl, hp, hsum', hcost]

end Erdos361.Reciprocal
