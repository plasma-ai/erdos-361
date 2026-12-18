module

public import Erdos361.Certificates.Row24Signed.ClassSound
import all Erdos361.Certificates.Row24Signed.Sound
import all Erdos361.Certificates.Row24Signed.ClassSound

/-!
# Equality in a signed packing certificate

At equality the affine bound is tight. Any strict physical row
of positive weight would make the whole weighted sum strict.
-/

@[expose] public section

namespace Erdos361.Certificates.Row24Signed

private theorem weighted_tight {ι : Type} (rows : List ι) (w : ι → ℚ) (F C : ι → ℝ)
    {B : ℝ} (hrows : ∀ i ∈ rows, 0 ≤ w i ∧ F i ≤ C i)
    (he : (rows.map fun i => (w i : ℝ) * F i).sum = B)
    (hc : (rows.map fun i => (w i : ℝ) * C i).sum ≤ B) :
    (rows.map fun i => (w i : ℝ) * C i).sum = B ∧
      ∀ i ∈ rows, 0 < w i → F i = C i := by
  have hle (i : ι) (hi : i ∈ rows) : (w i : ℝ) * F i ≤ (w i : ℝ) * C i :=
    mul_le_mul_of_nonneg_left (hrows i hi).2 (by exact_mod_cast (hrows i hi).1)
  refine ⟨le_antisymm hc (he.ge.trans (List.sum_le_sum hle)), ?_⟩
  intro i hi hw
  refine (hrows i hi).2.eq_or_lt.resolve_right fun h => ?_
  have hlt := mul_lt_mul_of_pos_left h (show (0 : ℝ) < w i by exact_mod_cast hw)
  exact (List.sum_lt_sum _ _ hle ⟨i, hi, hlt⟩).not_ge (hc.trans he.ge)

/-- The cost reaches the ramp and every positively weighted row is tight. -/
def Certificate.Tight (d : Certificate) (x : Point) (P : ℝ → ℝ) : Prop :=
  d.cost.val x = ramp.val x ∧ ∀ wr ∈ d.rows, 0 < wr.weight →
    termsValue wr.row.terms (fun f => P (f.val x)) = wr.row.cost.val x

theorem Certificate.tightWith {cs : List Form} {shapeOK : Row → Bool}
    {d : Certificate} {x : Point} (h : d.okWith cs shapeOK = true)
    (hcs : ∀ f ∈ cs, 0 ≤ f.val x) {P : ℝ → ℝ} (hzero : ∀ t ≤ 0, P t = 0)
    (hrow : ∀ wr ∈ d.rows, shapeOK wr.row = true → (∀ f ∈ wr.row.gates, 0 ≤ f.val x) →
      termsValue wr.row.terms (fun f => P (f.val x)) ≤ wr.row.cost.val x)
    (heq : P (cutoff.val x) = ramp.val x) : d.Tight x P := by
  simp only [Certificate.okWith, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨hrows, hcancel⟩, hzeroes⟩, hbound⟩ := h
  have hc := witness_sound hbound hcs
  have he := (termsValue_eq_cutoff hcancel (List.all_eq_true.mpr hzeroes) hcs hzero).trans heq
  rw [Certificate.terms, termsValue_flatMap] at he
  simp only [Form.val_sub, sub_nonneg, Certificate.Tight, Certificate.cost, Form.val_sum,
    List.map_map, Function.comp_def, Form.val_smul] at hc ⊢
  refine weighted_tight d.rows WeightedRow.weight
    (fun wr => termsValue wr.row.terms (fun f => P (f.val x)))
    (fun wr => wr.row.cost.val x) ?_ he hc
  intro wr hr
  have hok := hrows wr hr
  simp only [WeightedRow.ok, Bool.and_eq_true, decide_eq_true_eq] at hok
  exact ⟨hok.1.1, hrow wr hr hok.1.2 (allGates_sound hcs hok.2)⟩

theorem Certificate.tight {c : Cell} {d : Certificate} {x : Point} (h : d.ok c = true)
    (hcs : ∀ f ∈ c.constraints, 0 ≤ f.val x) {P : ℝ → ℝ} (hzero : ∀ t ≤ 0, P t = 0)
    (hrow : ∀ wr ∈ d.rows, wr.row.shapeOK = true → (∀ f ∈ wr.row.gates, 0 ≤ f.val x) →
      termsValue wr.row.terms (fun f => P (f.val x)) ≤ wr.row.cost.val x)
    (heq : P (cutoff.val x) = ramp.val x) : d.Tight x P :=
  Certificate.tightWith h hcs hzero hrow heq

/-- The same conclusion for rows that use the four class profiles separately. -/
def ClassCertificate.Tight (d : ClassCertificate) (r : ClassIndex) (x : Point)
    (Q : ClassIndex → ℝ → ℝ) : Prop :=
  d.cost.val x = ramp.val x ∧ ∀ wr ∈ d.rows, 0 < wr.weight →
    termsValue (wr.row.terms r) (fun f => Q f.1 (f.2.val x)) = wr.row.cost.val x

theorem ClassCertificate.tight {c : Cell} {r : ClassIndex} {d : ClassCertificate} {x : Point}
    (h : d.ok c r = true) (hcs : ∀ f ∈ c.fourConstraints r, 0 ≤ f.val x)
    {Q : ClassIndex → ℝ → ℝ} (hzero : ∀ c t, t ≤ 0 → Q c t = 0)
    (hrow : ∀ wr ∈ d.rows, wr.row.shapeOK r = true → (∀ f ∈ wr.row.gates, 0 ≤ f.val x) →
      termsValue (wr.row.terms r) (fun f => Q f.1 (f.2.val x)) ≤ wr.row.cost.val x)
    (heq : (∑ i, Q i (cutoff.val x)) = ramp.val x) : d.Tight r x Q := by
  simp only [ClassCertificate.ok, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨hrows, hcancel⟩, hzeroes⟩, hbound⟩ := h
  have hc := witness_sound hbound hcs
  have he := (termsValue_eq_classCutoffs hcancel (List.all_eq_true.mpr hzeroes) hcs hzero).trans heq
  rw [ClassCertificate.terms, termsValue_classRows] at he
  simp only [Form.val_sub, sub_nonneg, ClassCertificate.Tight, ClassCertificate.cost, Form.val_sum,
    List.map_map, Function.comp_def, Form.val_smul] at hc ⊢
  refine weighted_tight d.rows ClassWeightedRow.weight
    (fun wr => termsValue (wr.row.terms r) (fun f => Q f.1 (f.2.val x)))
    (fun wr => wr.row.cost.val x) ?_ he hc
  intro wr hr
  have hok := hrows wr hr
  simp only [ClassWeightedRow.ok, Bool.and_eq_true, decide_eq_true_eq] at hok
  exact ⟨hok.1.1, hrow wr hr hok.1.2 (allGates_sound hcs hok.2)⟩

end Erdos361.Certificates.Row24Signed
