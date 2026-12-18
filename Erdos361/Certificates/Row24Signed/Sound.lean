module

public import Erdos361.Certificates.Dual
public import Erdos361.Certificates.Row24Signed.Checker
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.List.GetD
import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Soundness of the signed packing-band certificates -/

@[expose] public section

namespace Erdos361.Certificates.Row24Signed

structure Point where
  a : ℝ
  s : ℝ
  p : ℝ
  w : ℝ

noncomputable def Form.val (f : Form) (x : Point) : ℝ :=
  f.ca * x.a + f.cs * x.s + f.cp * x.p + f.cw * x.w + f.c₀

@[simp] theorem Form.val_const (q : ℚ) (x : Point) : (Form.const q).val x = (q : ℝ) := by
  simp [Form.const, Form.val]

@[simp] theorem Form.val_add (f g : Form) (x : Point) :
    (f.add g).val x = f.val x + g.val x := by
  simp only [Form.add, Form.val, Rat.cast_add]
  ring

@[simp] theorem Form.val_sub (f g : Form) (x : Point) :
    (f.sub g).val x = f.val x - g.val x := by
  simp only [Form.sub, Form.val, Rat.cast_sub]
  ring

@[simp] theorem Form.val_smul (f : Form) (q : ℚ) (x : Point) :
    (f.smul q).val x = (q : ℝ) * f.val x := by
  simp only [Form.smul, Form.val, Rat.cast_mul]
  ring

@[simp] theorem Form.val_sum (fs : List Form) (x : Point) :
    (Form.sum fs).val x = (fs.map fun f => f.val x).sum := by
  induction fs with
  | nil => simp [Form.sum]
  | cons f fs ih =>
    change (f.add (Form.sum fs)).val x = f.val x + (fs.map fun g => g.val x).sum
    rw [Form.val_add, ih]

@[simp] theorem val_least (x : Point) : least.val x = x.a := by simp [least, Form.val]

@[simp] theorem val_cutoff (x : Point) : cutoff.val x = x.s := by simp [cutoff, Form.val]

@[simp] theorem val_mass (x : Point) : mass.val x = x.p := by simp [mass, Form.val]

@[simp] theorem val_span (x : Point) : span.val x = x.w := by simp [span, Form.val]

@[simp] theorem val_ramp (x : Point) : ramp.val x = (5 * x.s - 1) / 11 := by
  norm_num [ramp, Form.val]
  ring

theorem val_left (h : ℕ) (x : Point) : (left h).val x = h * x.a + 2 * (x.w - x.p) := by
  simp [left]

theorem val_right (h : ℕ) (x : Point) :
    (right h).val x = h * x.a + (h - 2) * x.w + 2 * x.p := by
  simp [right]

/-- The weighted constraints and a nonnegative constant prove the requested affine bound. -/
theorem witness_sound {cs : List Form} {f : Form} {ws : Witness} {x : Point}
    (h : witnessOK cs f ws = true) (hcs : ∀ g ∈ cs, 0 ≤ g.val x) : 0 ≤ f.val x := by
  simp only [witnessOK, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq, decide_eq_true_eq] at h
  obtain ⟨hw, ha, hs, hp, hspan, hc⟩ := h
  have hr : 0 ≤ (residual cs f ws).val x := by
    simp only [Form.val, ha, hs, hp, hspan, Rat.cast_zero, zero_mul, zero_add]
    exact_mod_cast hc
  have hsum : 0 ≤ (ws.map fun v => (v.2 : ℝ) * (cs.getD v.1 (.const 0)).val x).sum := by
    refine List.sum_nonneg fun y hy => ?_
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hy
    have ⟨hi, hq⟩ := hw v hv
    refine mul_nonneg (by exact_mod_cast hq) (hcs _ ?_)
    rw [List.getD_eq_getElem _ _ hi]
    exact List.getElem_mem hi
  simp only [residual, Form.val_sub, Form.val_sum, List.map_map, Function.comp_def, Form.val_smul] at hr
  linarith

/-- Every validity condition of a checked row holds at a point satisfying the constraints. -/
theorem allGates_sound {cs : List Form} {x : Point} (hcs : ∀ g ∈ cs, 0 ≤ g.val x)
    {fs : List Form} {ws : List Witness} (h : allGatesOK cs fs ws = true) :
    ∀ f ∈ fs, 0 ≤ f.val x := by
  induction fs generalizing ws with
  | nil => simp
  | cons g fs ih =>
    cases ws with
    | nil => simp [allGatesOK] at h
    | cons w ws =>
      simp only [allGatesOK, Bool.and_eq_true] at h
      intro f hf
      rcases List.mem_cons.mp hf with rfl | hf
      · exact witness_sound h.1 hcs
      · exact ih h.2 f hf

/-- A checked empty certificate rules out every real point of the indicated cell and threshold. -/
theorem Cell.false_of_empty {c : Cell} {ws : Witness} {x : Point}
    (he : c.emptyOK ws = true) (hcs : ∀ f ∈ c.constraints, 0 ≤ f.val x) : False := by
  have h : 0 ≤ (Form.const (-1)).val x := witness_sound he hcs
  norm_num at h

noncomputable def termsValue {α : Type} (terms : List (α × ℚ)) (F : α → ℝ) : ℝ :=
  (terms.map fun t => (t.2 : ℝ) * F t.1).sum

theorem termsValue_append {α : Type} (xs ys : List (α × ℚ)) (F : α → ℝ) :
    termsValue (xs ++ ys) F = termsValue xs F + termsValue ys F := by
  simp [termsValue]

theorem termsValue_smul {α : Type} (terms : List (α × ℚ)) (F : α → ℝ) (q : ℚ) :
    termsValue (terms.map fun t => (t.1, q * t.2)) F = (q : ℝ) * termsValue terms F := by
  induction terms with
  | nil => simp [termsValue]
  | cons t ts ih =>
    simp only [termsValue, List.map_cons, List.sum_cons, Rat.cast_mul] at ih ⊢
    rw [ih]
    ring

private theorem termsValue_flatMap (rows : List WeightedRow) (F : Form → ℝ) :
    termsValue (rows.flatMap fun wr => wr.row.terms.map fun t => (t.1, wr.weight * t.2)) F =
      (rows.map fun wr => (wr.weight : ℝ) * termsValue wr.row.terms F).sum := by
  induction rows with
  | nil => simp [termsValue]
  | cons r rs ih =>
    rw [List.flatMap_cons]
    rw [termsValue_append, termsValue_smul, ih]
    rfl

theorem termsValue_eq_sum {α : Type} [DecidableEq α] (terms : List (α × ℚ)) (F : α → ℝ)
    (fs : Finset α) (hfs : ∀ t ∈ terms, t.1 ∈ fs) :
    termsValue terms F = ∑ f ∈ fs, (coefficient terms f : ℝ) * F f := by
  classical
  let c (t : α × ℚ) (f : α) : ℝ := if t.1 = f then 1 else 0
  calc
    termsValue terms F = (terms.map fun t => (t.2 : ℝ) * ∑ f ∈ fs, c t f * F f).sum := by
      exact congrArg List.sum (List.map_congr_left fun t ht => by
        simp only [c, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq_of_mem fs t.1 F (hfs t ht)])
    _ = ∑ f ∈ fs, (terms.map fun t => (t.2 : ℝ) * c t f).sum * F f :=
      (sum_load_mul_finset terms fs (fun t => (t.2 : ℝ)) c F).symm
    _ = ∑ f ∈ fs, (coefficient terms f : ℝ) * F f := by
      refine Finset.sum_congr rfl fun f _ => ?_
      congr 1
      simp only [coefficient, Rat.cast_list_sum, List.map_map, Function.comp_def]
      exact congrArg List.sum (List.map_congr_left fun t _ => by
        by_cases ht : t.1 = f <;> simp [c, ht])

private theorem termsValue_eq_cutoff {cs : List Form} {d : Certificate} {x : Point}
    (hc : d.cancelOK = true)
    (hz : d.zeroes.all (fun z => witnessOK cs ((Form.const 0).sub z.1) z.2) = true)
    (hcs : ∀ f ∈ cs, 0 ≤ f.val x) {P : ℝ → ℝ}
    (hzero : ∀ t ≤ 0, P t = 0) :
    termsValue d.terms (fun f => P (f.val x)) = P (cutoff.val x) := by
  classical
  simp only [Certificate.cancelOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
  let fs := insert cutoff (d.terms.map Prod.fst).toFinset
  have hfs (t : Term) (ht : t ∈ d.terms) : t.1 ∈ fs :=
    Finset.mem_insert_of_mem (List.mem_toFinset.mpr (List.mem_map_of_mem ht))
  rw [termsValue_eq_sum d.terms _ fs hfs]
  change (∑ f ∈ fs, (d.coeff f : ℝ) * P (f.val x)) = _
  have heval (f : Form) (hf : f ∈ fs) :
      (d.coeff f : ℝ) * P (f.val x) = if f = cutoff then P (cutoff.val x) else 0 := by
    by_cases he : f = cutoff
    · simp [he, hc.1]
    have hm : f ∈ (d.terms.map Prod.fst).toFinset :=
      (Finset.mem_insert.mp hf).resolve_left he
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
    simp only [ite_eq_right he]
    have ht' := hc.2 t ht
    simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at ht'
    rcases ht' with (ht' | ht') | ⟨z, hz', hzf⟩
    · exact (he ht').elim
    · simp [ht']
    · have hneg := witness_sound (List.all_eq_true.mp hz z hz') hcs
      simp only [Form.val_sub, Form.val_const, Rat.cast_zero, zero_sub, neg_nonneg] at hneg
      rw [← hzf, hzero _ hneg, mul_zero]
  rw [Finset.sum_congr rfl heval]
  have hcutoff : cutoff ∈ fs := Finset.mem_insert_self _ _
  exact Finset.sum_ite_eq_of_mem' fs cutoff (fun _ => P (cutoff.val x)) hcutoff

/-- Checked gates and coefficient cancellation make the selected physical rows imply the ramp. -/
theorem Certificate.soundWith {cs : List Form} {shapeOK : Row → Bool}
    {d : Certificate} {x : Point} (h : d.okWith cs shapeOK = true)
    (hcs : ∀ f ∈ cs, 0 ≤ f.val x) {P : ℝ → ℝ} (hzero : ∀ t ≤ 0, P t = 0)
    (hrow : ∀ wr ∈ d.rows, shapeOK wr.row = true → (∀ f ∈ wr.row.gates, 0 ≤ f.val x) →
      termsValue wr.row.terms (fun f => P (f.val x)) ≤ wr.row.cost.val x) :
    P (cutoff.val x) ≤ ramp.val x := by
  simp only [Certificate.okWith, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨hrows, hcancel⟩, hzeroes⟩, hbound⟩ := h
  have hcost : d.cost.val x ≤ ramp.val x := by
    have hf := witness_sound hbound hcs
    simpa only [Form.val_sub, sub_nonneg] using hf
  calc
    P (cutoff.val x) = termsValue d.terms (fun f => P (f.val x)) :=
      (termsValue_eq_cutoff hcancel (List.all_eq_true.mpr hzeroes) hcs hzero).symm
    _ ≤ d.cost.val x := by
      rw [Certificate.terms, termsValue_flatMap, Certificate.cost, Form.val_sum, List.map_map]
      refine List.sum_le_sum fun wr hr => ?_
      have hok := hrows wr hr
      simp only [WeightedRow.ok, Bool.and_eq_true, decide_eq_true_eq] at hok
      rw [Function.comp_apply, Form.val_smul]
      exact mul_le_mul_of_nonneg_left (hrow wr hr hok.1.2 (allGates_sound hcs hok.2))
        (by exact_mod_cast hok.1.1)
    _ ≤ ramp.val x := hcost

theorem Certificate.sound {c : Cell} {d : Certificate} {x : Point} (h : d.ok c = true)
    (hcs : ∀ f ∈ c.constraints, 0 ≤ f.val x) {P : ℝ → ℝ} (hzero : ∀ t ≤ 0, P t = 0)
    (hrow : ∀ wr ∈ d.rows, wr.row.shapeOK = true → (∀ f ∈ wr.row.gates, 0 ≤ f.val x) →
      termsValue wr.row.terms (fun f => P (f.val x)) ≤ wr.row.cost.val x) :
    P (cutoff.val x) ≤ ramp.val x :=
  Certificate.soundWith h hcs hzero hrow

end Erdos361.Certificates.Row24Signed
