module

public import Erdos361.Certificates.LowBandsDense.Band5Transport.Checker
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Soundness of the Band 5 transport checker -/

@[expose] public section

namespace Erdos361.Certificates.Band5Transport

/-- Evaluate one column on the physical variables. -/
def value (s : ℝ) (m z : ℕ → ℝ) : Column → ℝ
  | .cutoff => s
  | .mass i => m i
  | .onset i => z i

private theorem wordOK_sound {A W : List ℕ} (h : wordOK A W = true) : Word A W := by
  simpa [wordOK, Word, List.all_eq_true] using h

private theorem completes_sound {p i j : ℕ} {A : List ℕ}
    (h : completes p A i j = true) : Completes p A i j := by
  simpa [completes, Completes, List.any_eq_true] using h

private theorem val_columns_nonneg {p r : ℕ} {A : List ℕ} {s top : ℝ} {m z : ℕ → ℝ}
    (h : Physical p A r s top m z) (c : Column) (hc : c ∈ columns A) :
    0 ≤ value s m z c := by
  cases c with
  | cutoff => exact h.cutoff_nonneg
  | mass i => exact h.mass_nonneg i (by simpa [columns] using hc)
  | onset i => exact h.onset_nonneg i (by simpa [columns] using hc)

private theorem sum_count (v : Column → ℝ) (cs : List Column) (F : Finset Column)
    (hcs : ∀ c ∈ cs, c ∈ F) :
    (∑ c ∈ F, (cs.count c : ℝ) * v c) = (cs.map v).sum := by
  rw [Finset.sum_list_map_count]
  simp only [nsmul_eq_mul]
  symm
  apply Finset.sum_subset
  · intro c hc
    exact hcs c (List.mem_toFinset.mp hc)
  · intro c _ hc
    simp [List.count_eq_zero.mpr (fun h => hc (List.mem_toFinset.mpr h))]

private theorem sum_coeff (v : Column → ℝ) (ts : List Column × List Column) (F : Finset Column)
    (hpos : ∀ c ∈ ts.1, c ∈ F) (hneg : ∀ c ∈ ts.2, c ∈ F) :
    (∑ c ∈ F, (coeff ts c : ℝ) * v c) = (ts.1.map v).sum - (ts.2.map v).sum := by
  simp only [coeff, Rat.cast_sub, Rat.cast_natCast, sub_mul, Finset.sum_sub_distrib]
  rw [sum_count v ts.1 F hpos, sum_count v ts.2 F hneg]

private theorem row_sound {p r : ℕ} {A sparse dense : List ℕ} {seg : Segment}
    {s : ℝ} {m z : ℕ → ℝ} {row : Row}
    (hs : (seg.lo : ℝ) ≤ s) (ht : s ≤ (seg.hi : ℝ))
    (h : Physical p A r s (seg.top s) m z)
    (hsp : ∀ i ∈ sparse, 2 * m i ≤ s) (hde : ∀ i ∈ dense, s < 2 * m i)
    (hr : rowOK p A r sparse dense row = true) :
    (((row.terms p A seg).1.map (value s m z)).sum -
      ((row.terms p A seg).2.map (value s m z)).sum) ≤ (row.bound seg : ℝ) := by
  cases row with
  | box i =>
    have hi : i ∈ A := by simpa [rowOK] using hr
    simpa [Row.terms, Row.bound, value] using sub_nonpos.mpr (h.box i hi)
  | onset i =>
    have hi : i ∈ A := by simpa [rowOK] using hr
    simpa [Row.terms, Row.bound, value] using sub_nonpos.mpr (h.onset i hi)
  | closure W =>
    have hW := wordOK_sound (by simpa [rowOK] using hr)
    have hc := h.closure W hW
    by_cases hj : label p W ∈ A
    · simpa [Row.terms, Row.bound, value, hj, List.map_map, Function.comp_def] using
        sub_nonpos.mpr (by simpa [hj] using hc : z (label p W) ≤ (W.map z).sum)
    · simpa [Row.terms, Row.bound, value, hj, List.map_map, Function.comp_def] using
        sub_nonpos.mpr (by simpa [hj] using hc : s ≤ (W.map z).sum)
  | shifted W =>
    simp only [rowOK, Bool.and_eq_true, beq_iff_eq] at hr
    have hh := h.shifted W (wordOK_sound hr.1) hr.2
    cases hrst : seg.restricted <;>
      simp [Row.terms, Row.bound, Segment.top, value, hrst, List.map_map, Function.comp_def] at hh ⊢ <;>
      norm_num at hh ⊢ <;> linarith
  | pair i j =>
    simp only [rowOK, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      List.contains_iff_mem, Bool.eq_false_iff] at hr
    have hp := h.pair i hr.1.1 j hr.1.2 (hr.2.imp
      (fun hnot hm => hnot (List.contains_iff_mem.mpr hm)) completes_sound)
    simpa [Row.terms, Row.bound, value] using sub_nonpos.mpr hp
  | zero W =>
    simp only [rowOK, Bool.and_eq_true, List.contains_iff_mem, beq_iff_eq] at hr
    have hh := h.zero (hde 0 hr.1.1) W (wordOK_sound hr.1.2) hr.2
    simp [Row.terms, Row.bound, value, List.map_map, Function.comp_def]
    linarith
  | dense i W =>
    simp only [rowOK, Bool.and_eq_true, List.contains_iff_mem, bne_iff_ne,
      beq_iff_eq, decide_eq_true_eq] at hr
    obtain ⟨⟨⟨⟨⟨hi, hne⟩, hdi⟩, hW⟩, hj⟩, hn⟩ := hr
    have hh := h.dense i hi hne (hde i hdi) W (wordOK_sound hW) hj hn
    simp [Row.terms, Row.bound, value, List.map_map, Function.comp_def, nsmul_eq_mul]
    linarith
  | lower => simpa [Row.terms, Row.bound, value] using neg_le_neg hs
  | upper => simpa [Row.terms, Row.bound, value] using ht
  | sparseHalf i =>
    have hi : i ∈ sparse := by simpa [rowOK] using hr
    have hh := hsp i hi
    simp [Row.terms, Row.bound, value]
    linarith
  | denseHalf i =>
    have hi : i ∈ dense := by simpa [rowOK] using hr
    have hh := hde i hi
    simp [Row.terms, Row.bound, value]
    linarith

private theorem cast_sum {α : Type*} (f : α → ℚ) (L : List α) :
    (((L.map f).sum : ℚ) : ℝ) = (L.map fun a => (f a : ℝ)).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [ih]

/-- A passing dual bounds the objective on every solution of the physical inequalities. -/
theorem dualOK_sound {p r : ℕ} {A sparse dense : List ℕ} {seg : Segment}
    {s : ℝ} {m z : ℕ → ℝ} {dual : Dual}
    (hc : dualOK p A r seg sparse dense dual = true)
    (hs : (seg.lo : ℝ) ≤ s) (ht : s ≤ (seg.hi : ℝ))
    (hp : Physical p A r s (seg.top s) m z)
    (hsp : ∀ i ∈ sparse, 2 * m i ≤ s) (hde : ∀ i ∈ dense, s < 2 * m i) :
    (A.map m).sum ≤ (seg.slope : ℝ) * s + (seg.intercept : ℝ) := by
  simp only [dualOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    List.contains_iff_mem] at hc
  let F := (columns A).toFinset
  let v := value s m z
  let weight (t : Row × ℚ) : ℝ := t.2
  let c (t : Row × ℚ) (i : Column) : ℝ := coeff (t.1.terms p A seg) i
  let b (t : Row × ℚ) : ℝ := t.1.bound seg
  have hpos : ∀ i ∈ (objective A seg).1, i ∈ F := by
    intro i hi
    simp [F, columns, objective] at hi ⊢
    exact Or.inr (Or.inl hi)
  have hneg : ∀ i ∈ (objective A seg).2, i ∈ F := by
    intro i hi
    have heq : i = .cutoff := List.eq_of_mem_replicate hi
    simp [heq, F, columns]
  have hobj : (∑ i ∈ F, (coeff (objective A seg) i : ℝ) * v i) =
      (A.map m).sum - (seg.slope : ℝ) * s := by
    rw [sum_coeff v _ F hpos hneg]
    simp [v, objective, value, List.map_map, Function.comp_def, nsmul_eq_mul]
  have hload (i : Column) (hi : i ∈ F) :
      (coeff (objective A seg) i : ℝ) ≤ (dual.map fun t => weight t * c t i).sum := by
    have hq := hc.1.2 i (List.mem_toFinset.mp hi)
    have hr : (coeff (objective A seg) i : ℝ) ≤
        (((dual.map fun (row, w) => w * coeff (row.terms p A seg) i).sum : ℚ) : ℝ) := Rat.cast_le.mpr hq
    simpa only [cast_sum, Rat.cast_mul, weight, c, Prod.casesOn] using hr
  have hbound : (dual.map fun t => weight t * b t).sum ≤ (seg.intercept : ℝ) := by
    have hr : (((dual.map fun (row, w) => w * row.bound seg).sum : ℚ) : ℝ) ≤
        (seg.intercept : ℝ) := Rat.cast_le.mpr hc.2
    simpa only [cast_sum, Rat.cast_mul, weight, b, Prod.casesOn] using hr
  have hh : (A.map m).sum - (seg.slope : ℝ) * s ≤ (seg.intercept : ℝ) := by
    rw [← hobj]
    calc
      _ ≤ ∑ i ∈ F, (dual.map fun t => weight t * c t i).sum * v i :=
        Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hload i hi)
          (val_columns_nonneg hp i (List.mem_toFinset.mp hi))
      _ = (dual.map fun t => weight t * ∑ i ∈ F, c t i * v i).sum :=
        sum_load_mul_finset dual F weight c v
      _ ≤ (dual.map fun t => weight t * b t).sum := by
        apply List.sum_le_sum
        intro t hmem
        obtain ⟨⟨⟨hrow, hw⟩, hpos⟩, hneg⟩ := hc.1.1 t hmem
        apply mul_le_mul_of_nonneg_left _ (Rat.cast_nonneg.mpr hw)
        have hdot := sum_coeff v (t.1.terms p A seg) F
          (fun i hi => List.mem_toFinset.mpr (hpos i hi))
          (fun i hi => List.mem_toFinset.mpr (hneg i hi))
        simpa only [c, b, hdot] using row_sound hs ht hp hsp hde hrow
      _ ≤ _ := hbound
  linarith

/-- A passing tree covers both physical half-mass cases at every split. -/
theorem treeOK_sound {p r : ℕ} {A sparse dense : List ℕ} {seg : Segment}
    {s : ℝ} {m z : ℕ → ℝ} {tree : Tree}
    (hc : treeOK p A r seg sparse dense tree = true)
    (hs : (seg.lo : ℝ) ≤ s) (ht : s ≤ (seg.hi : ℝ))
    (hp : Physical p A r s (seg.top s) m z)
    (hsp : ∀ i ∈ sparse, 2 * m i ≤ s) (hde : ∀ i ∈ dense, s < 2 * m i) :
    (A.map m).sum ≤ (seg.slope : ℝ) * s + (seg.intercept : ℝ) := by
  induction tree generalizing sparse dense with
  | dual dual => exact dualOK_sound hc hs ht hp hsp hde
  | split i left right ihl ihr =>
    simp only [treeOK, Bool.and_eq_true] at hc
    by_cases hi : 2 * m i ≤ s
    · apply ihl hc.1.2 _ hde
      simpa [List.mem_cons, forall_eq_or_imp, hi] using hsp
    · apply ihr hc.2 hsp
      simpa [List.mem_cons, forall_eq_or_imp, lt_of_not_ge hi] using hde

end Erdos361.Certificates.Band5Transport
