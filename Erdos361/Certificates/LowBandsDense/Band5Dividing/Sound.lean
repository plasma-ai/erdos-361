module

public import Erdos361.Certificates.LowBandsDense.Band5Dividing.Checker
import Erdos361.Certificates.LowBandsDense.Band5Onset.Sound
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Soundness of the dividing Band 5 duals -/

@[expose] public section

namespace Erdos361.Certificates.Band5Dividing

open Band5Transport (Column columns)
open Band5Onset (coeff labels value u sum_count sum_coeff cast_sum sum_mass)

private theorem row_sound {d r : ℕ} {A sparse dense : List ℕ}
    {a : ℝ} {m z : ℕ → ℝ} {row : Row}
    (hp : Physical d r A a m z)
    (hsp : ∀ i ∈ sparse, 2 * m i ≤ u) (hde : ∀ i ∈ dense, u < 2 * m i)
    (hr : rowOK d r A sparse dense row = true) :
    (((row.terms d A).1.map (value a m z)).sum -
      ((row.terms d A).2.map (value a m z)).sum) ≤ (row.bound d : ℝ) := by
  cases row with
  | ordinary row =>
    exact Band5Onset.row_sound hp.onset hsp hde hr
  | span i h j num den =>
    have hOK : SpanOK d A i h j num den := of_decide_eq_true (by simpa only [rowOK] using hr)
    obtain ⟨hi, hh, hhit, hspan, hden, hspanBound, hwidthBound, hlevelBound⟩ := hOK
    have hhR : (0 : ℝ) < h := Nat.cast_pos.mpr (by omega)
    have hdenR : (0 : ℝ) < den := Nat.cast_pos.mpr hden
    have hwidthDen : (0 : ℝ) < widthDen j := Nat.cast_pos.mpr (by unfold widthDen; omega)
    have hspanR : ((4 : ℝ) * widthNum j) / widthDen j ≤ (num : ℝ) / den :=
      (div_le_div_iff₀ hwidthDen hdenR).mpr (by exact_mod_cast hspanBound)
    have hwidthR : (5 : ℝ) / h ≤ (num : ℝ) / den :=
      (div_le_div_iff₀ hhR hdenR).mpr (by exact_mod_cast hwidthBound)
    have hlevelR : (8 : ℝ) - 42 / h ≤ (num : ℝ) / den := by
      rw [show (8 : ℝ) - 42 / h = (8 * (h : ℝ) - 42) / h by field_simp [hhR.ne']]
      exact (div_le_div_iff₀ hhR hdenR).mpr (by exact_mod_cast hlevelBound)
    have hmass := (hp.spanCap i hi h j hh hhit hspan).trans (max_le (max_le hspanR hwidthR) hlevelR)
    have hprod := (le_div_iff₀ hdenR).mp hmass
    simpa [Row.terms, Row.bound, value, List.map_replicate, List.sum_replicate, nsmul_eq_mul,
      mul_comm] using hprod

/-- A checked dual proves the mass bound or rules out its entire branch. -/
theorem dualOK_sound {d r : ℕ} {A sparse dense : List ℕ} {a : ℝ} {m z : ℕ → ℝ}
    {empty : Bool} {scale : ℕ} {dual : Dual}
    (hc : dualOK d r A sparse dense empty scale dual = true)
    (hp : Physical d r A a m z)
    (hsp : ∀ i ∈ sparse, 2 * m i ≤ u) (hde : ∀ i ∈ dense, u < 2 * m i) :
    (A.map m).sum ≤ (d : ℝ) / 42 := by
  simp only [dualOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    List.contains_iff_mem] at hc
  let F := (columns A).toFinset
  let v := value a m z
  let w (t : Row × ℕ) : ℝ := t.2
  let c (t : Row × ℕ) (j : Column) : ℝ := coeff (t.1.terms d A) j
  let rhs (t : Row × ℕ) : ℝ := t.1.bound d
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
    have hdot := sum_coeff v (t.1.terms d A) F
      (fun i hi => List.mem_toFinset.mpr (hp' i hi))
      (fun i hi => List.mem_toFinset.mpr (hn' i hi))
    simpa only [c, rhs, hdot] using row_sound hp hsp hde hrow
  have hload (j : Column) (hj : j ∈ F) :
      (if empty then 0 else (scale : ℝ) * ((A.map Column.mass).count j : ℝ)) ≤
        (dual.map fun t => w t * c t j).sum := by
    have hq := hc.1.2 j (List.mem_toFinset.mp hj)
    have hr := (Int.cast_le (R := ℝ)).mpr hq
    cases empty <;> simpa [cast_sum, w, c, Function.comp_def] using hr
  have h := Finset.sum_le_sum fun j hj =>
    mul_le_mul_of_nonneg_right (hload j hj) (Band5Onset.value_nonneg hp.onset j (List.mem_toFinset.mp hj))
  have ht := h.trans hcost
  have hsc := hc.1.1.1
  have hreal : (0 : ℝ) < (scale : ℝ) := Nat.cast_pos.mpr hsc
  cases empty with
  | false =>
    simp only [Bool.false_eq_true, ite_false, decide_eq_true_eq] at hc ht
    simp only [mul_assoc, ← Finset.mul_sum, sum_count v (A.map Column.mass) F hpos,
      v, sum_mass] at ht
    have hq := (Int.cast_le (R := ℝ)).mpr hc.2
    have hbound : (dual.map fun t => w t * rhs t).sum ≤ (d : ℝ) * (scale : ℝ) := by
      simpa [cast_sum, w, rhs, Function.comp_def] using hq
    have hh := ht.trans hbound
    rw [mul_comm (d : ℝ), mul_le_mul_iff_right₀ hreal] at hh
    linarith
  | true =>
    simp only [ite_true, zero_mul, Finset.sum_const_zero] at ht
    simp only [ite_true, decide_eq_true_eq] at hc
    have hq := (Int.cast_lt (R := ℝ)).mpr hc.2
    have hbound : (dual.map fun t => w t * rhs t).sum < 0 := by
      simpa [cast_sum, w, rhs, Function.comp_def] using hq
    exact False.elim (not_lt_of_ge ht hbound)

/-- A checked tree proves the mass bound in both half-mass branches. -/
theorem treeOK_sound {d r : ℕ} {A sparse dense : List ℕ} {a : ℝ} {m z : ℕ → ℝ}
    {tree : Tree} (hc : treeOK d r A sparse dense tree = true)
    (hp : Physical d r A a m z)
    (hsp : ∀ i ∈ sparse, 2 * m i ≤ u) (hde : ∀ i ∈ dense, u < 2 * m i) :
    (A.map m).sum ≤ (d : ℝ) / 42 := by
  induction tree generalizing sparse dense with
  | dual empty scale rows => exact dualOK_sound hc hp hsp hde
  | split i left right ihl ihr =>
    simp only [treeOK, Bool.and_eq_true] at hc
    by_cases hi : 2 * m i ≤ u
    · apply ihl hc.1.2 _ hde
      simpa [List.mem_cons, forall_eq_or_imp, hi] using hsp
    · apply ihr hc.2 hsp
      simpa [List.mem_cons, forall_eq_or_imp, lt_of_not_ge hi] using hde

/-- Transfer a checked dividing witness to its matching case. -/
theorem bound_of_mem {entries : List Entry} {d r mask : ℕ} {a : ℝ} {m z : ℕ → ℝ}
    (hc : entries.all entryOK = true) (hm : (d, r, mask) ∈ entries.map Prod.fst)
    (hp : Physical d r (labels d mask) a m z) :
    ((labels d mask).map m).sum ≤ (d : ℝ) / 42 := by
  obtain ⟨⟨⟨d', r', mask'⟩, tree⟩, he, heq⟩ := List.mem_map.mp hm
  simp only [Prod.mk.injEq] at heq
  obtain ⟨rfl, rfl, rfl⟩ := heq
  exact treeOK_sound (List.all_eq_true.mp hc _ he) hp (by simp) (by simp)

end Erdos361.Certificates.Band5Dividing
