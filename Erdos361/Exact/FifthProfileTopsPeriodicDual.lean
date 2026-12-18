module

public import Erdos361.Certificates.LowBandsDense.Band5Dividing.Checker
public import Erdos361.Certificates.LowBandsDense.Sound
import all Erdos361.Certificates.LowBandsDense.Band5Dividing
import all Erdos361.Certificates.LowBandsDense.Band5Dividing.Sound
import Erdos361.Certificates.LowBandsDense.Band5Dividing.Data
import Erdos361.Certificates.LowBandsDense.Band5ScanCoverage
import Erdos361.Certificates.LowBandsDense.Band5Onset.Sound
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! # Strict duals for a majority at dividing order twelve -/

@[expose] public section

namespace Erdos361.Reciprocal.FifthDividing

open Certificates
open Certificates.Band5Dividing
open Certificates.Band5Transport (Column columns)
open Certificates.Band5Onset (coeff labels value u sum_count sum_coeff cast_sum sum_mass)
open Certificates.LowBandsDense (Support WordSum labelList)
open Certificates.LowBandsDense.Band5ShiftedScan (labels_reach_one)

/-- Every order-twelve certificate is a single feasible dual with strict slack. -/
private def strictEntry : Entry → Bool
  | ((12, _, _), .dual false scale rows) =>
    decide ((rows.map fun t => (t.2 : ℤ) * t.1.bound 12).sum < 12 * (scale : ℤ))
  | ((12, _, _), _) => false
  | _ => true

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem strict_entries : entries.all strictEntry = true := by
  decide +kernel

private theorem strict_dual {r : ℕ} {A : List ℕ} {a : ℝ} {m z : ℕ → ℝ}
    {scale : ℕ} {dual : Dual}
    (hc : dualOK 12 r A [] [] false scale dual = true)
    (hlt : (dual.map fun t => (t.2 : ℤ) * t.1.bound 12).sum < 12 * (scale : ℤ))
    (hp : Physical 12 r A a m z) : (A.map m).sum < 12 / 42 := by
  simp only [dualOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    List.contains_iff_mem, Bool.false_eq_true, ite_false] at hc
  let F := (columns A).toFinset
  let v := value a m z
  let w (t : Row × ℕ) : ℝ := t.2
  let c (t : Row × ℕ) (j : Column) : ℝ := coeff (t.1.terms 12 A) j
  let rhs (t : Row × ℕ) : ℝ := t.1.bound 12
  have hpos : ∀ j ∈ A.map Column.mass, j ∈ F := by
    intro j hj
    simp only [F, List.mem_toFinset, columns, List.mem_cons, List.mem_append]
    exact Or.inl (Or.inr hj)
  have hcost : ∑ j ∈ F, (dual.map fun t => w t * c t j).sum * v j ≤
      (dual.map fun t => w t * rhs t).sum := by
    rw [sum_load_mul_finset dual F w c v]
    apply List.sum_le_sum
    intro t ht
    obtain ⟨⟨hrow, hp'⟩, hn'⟩ := hc.1.1.2 t ht
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    have hdot := sum_coeff v (t.1.terms 12 A) F
      (fun i hi => List.mem_toFinset.mpr (hp' i hi))
      (fun i hi => List.mem_toFinset.mpr (hn' i hi))
    simpa only [c, rhs, hdot] using Band5Dividing.row_sound hp (by simp) (by simp) hrow
  have hload (j : Column) (hj : j ∈ F) :
      (scale : ℝ) * ((A.map Column.mass).count j : ℝ) ≤
        (dual.map fun t => w t * c t j).sum := by
    have hq := hc.1.2 j (List.mem_toFinset.mp hj)
    simpa [cast_sum, w, c, Function.comp_def] using (Int.cast_le (R := ℝ)).mpr hq
  have h := Finset.sum_le_sum fun j hj =>
    mul_le_mul_of_nonneg_right (hload j hj) (Band5Onset.value_nonneg hp.onset j (List.mem_toFinset.mp hj))
  have ht := h.trans hcost
  have hreal : (0 : ℝ) < (scale : ℝ) := Nat.cast_pos.mpr hc.1.1.1
  simp only [mul_assoc, ← Finset.mul_sum, sum_count v (A.map Column.mass) F hpos,
    v, sum_mass] at ht
  have hbound : (dual.map fun t => w t * rhs t).sum < 12 * (scale : ℝ) := by
    simpa [cast_sum, w, rhs, Function.comp_def] using (Int.cast_lt (R := ℝ)).mpr hlt
  have hh := ht.trans_lt hbound
  rw [mul_comm (12 : ℝ), mul_lt_mul_iff_right₀ hreal] at hh
  linarith

private theorem strict_mask {r mask : ℕ} {a : ℝ} {m z : ℕ → ℝ}
    (hm : (12, r, mask) ∈ entries.map Prod.fst)
    (hp : Physical 12 r (labels 12 mask) a m z) :
    ((labels 12 mask).map m).sum < 12 / 42 := by
  obtain ⟨⟨⟨d, r', mask'⟩, tree⟩, he, heq⟩ := List.mem_map.mp hm
  simp only [Prod.mk.injEq] at heq
  obtain ⟨rfl, rfl, rfl⟩ := heq
  have hc := List.all_eq_true.mp checkedEntries _ he
  have hs := List.all_eq_true.mp strict_entries _ he
  cases tree with
  | split => simp [strictEntry] at hs
  | dual empty scale rows =>
    cases empty
    · simp only [strictEntry, decide_eq_true_eq] at hs
      exact strict_dual hc hs hp
    · simp [strictEntry] at hs

theorem strict_sum {A : Finset (ZMod 12)} {r : ZMod 12} {a : ℝ} {m z : ℕ → ℝ}
    (hA : Support 12 3 A) (hr : r ∈ A) (hmiss : ¬ WordSum A 3 (-(r + r)))
    (hp : Physical 12 r.val (0 :: labelList A) a m z) :
    ((0 :: labelList A).map m).sum < 12 / 42 := by
  have hm := Band5Dividing.key_of_support (Or.inl rfl) hA hr hmiss
  rw [← checkedKeys] at hm
  have hlabels : labels 12 (LowBandsDense.Kernel.reach 12 (labelList A) 1) = 0 :: labelList A :=
    labels_reach_one A
  rw [← hlabels] at hp ⊢
  exact strict_mask hm hp

end Erdos361.Reciprocal.FifthDividing
