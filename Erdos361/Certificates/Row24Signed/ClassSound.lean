module

public import Erdos361.Certificates.Row24Signed.ClassChecker
public import Erdos361.Certificates.Row24Signed.Sound
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Soundness of the class-resolved packing certificates -/

@[expose] public section

namespace Erdos361.Certificates.Row24Signed

/-- Expanding a word over all four class profiles gives its ordinary profile value. -/
theorem allClassTerms_value (terms : List Term) (x : Point) (Q : ClassIndex → ℝ → ℝ) (P : ℝ → ℝ)
    (hsum : ∀ u, ∑ c, Q c u = P u) :
    termsValue (allClassTerms terms) (fun f => Q f.1 (f.2.val x)) =
      termsValue terms (fun f => P (f.val x)) := by
  induction terms with
  | nil => simp [allClassTerms, termsValue]
  | cons t ts ih =>
    simp only [allClassTerms, List.flatMap_cons, termsValue_append] at ih ⊢
    rw [ih]
    have h := hsum (t.1.val x)
    simp only [Fin.sum_univ_four] at h
    simp [inClass, termsValue, ← h]
    ring

private theorem termsValue_classRows (rows : List ClassWeightedRow) (r : ClassIndex) (F : ClassPoint → ℝ) :
    termsValue (rows.flatMap fun wr => (wr.row.terms r).map fun t => (t.1, wr.weight * t.2)) F =
      (rows.map fun wr => (wr.weight : ℝ) * termsValue (wr.row.terms r) F).sum := by
  induction rows with
  | nil => simp [termsValue]
  | cons w ws ih =>
    rw [List.flatMap_cons, termsValue_append, termsValue_smul, ih]
    rfl

private theorem termsValue_eq_classCutoffs {c : Cell} {r : ClassIndex} {d : ClassCertificate} {x : Point}
    (hc : d.cancelOK r = true)
    (hz : d.zeroes.all (fun z => witnessOK (c.fourConstraints r) ((Form.const 0).sub z.1.2) z.2) = true)
    (hcs : ∀ f ∈ c.fourConstraints r, 0 ≤ f.val x) {Q : ClassIndex → ℝ → ℝ}
    (hzero : ∀ c t, t ≤ 0 → Q c t = 0) :
    termsValue (d.terms r) (fun f => Q f.1 (f.2.val x)) = ∑ c, Q c (cutoff.val x) := by
  classical
  simp only [ClassCertificate.cancelOK, Bool.and_eq_true, List.all_eq_true] at hc
  let targets : Finset ClassPoint := Finset.univ.image (fun i => (i, cutoff))
  let fs := targets ∪ ((d.terms r).map Prod.fst).toFinset
  have hfs (t : ClassTerm) (ht : t ∈ d.terms r) : t.1 ∈ fs :=
    Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨t, ht, rfl⟩))
  rw [termsValue_eq_sum (d.terms r) _ fs hfs]
  have heval (f : ClassPoint) (hf : f ∈ fs) :
      (coefficient (d.terms r) f : ℝ) * Q f.1 (f.2.val x) =
        if f.2 = cutoff then Q f.1 (cutoff.val x) else 0 := by
    by_cases he : f.2 = cutoff
    · rcases f with ⟨i, u⟩
      change u = cutoff at he
      subst u
      have hi : i ∈ ([0, 1, 2, 3] : List ClassIndex) := by fin_cases i <;> decide
      have hopen := of_decide_eq_true (hc.1 i hi)
      simp [hopen]
    have hm : f ∈ ((d.terms r).map Prod.fst).toFinset := by
      rcases Finset.mem_union.mp hf with hf | hf
      · obtain ⟨i, -, h⟩ := Finset.mem_image.mp hf
        exact (he (congrArg Prod.snd h).symm).elim
      · exact hf
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
    simp only [ite_eq_right he]
    have ht' := hc.2 t ht
    simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at ht'
    rcases ht' with (ht' | ht') | ⟨z, hz', hzf⟩
    · exact (he ht').elim
    · simp [ht']
    · have hneg := witness_sound (List.all_eq_true.mp hz z hz') hcs
      simp only [Form.val_sub, Form.val_const, Rat.cast_zero, zero_sub, neg_nonneg] at hneg
      rw [← hzf, hzero _ _ hneg, mul_zero]
  rw [Finset.sum_congr rfl heval, ← Finset.sum_filter]
  have hfilter : fs.filter (fun f => f.2 = cutoff) = targets := by
    ext f
    obtain ⟨i, u⟩ := f
    simp only [Finset.mem_filter, fs, Finset.mem_union, targets, Finset.mem_image, Finset.mem_univ,
      true_and, Prod.mk.injEq]
    constructor
    · rintro ⟨-, rfl⟩
      exact ⟨i, rfl, rfl⟩
    · rintro ⟨j, -, rfl⟩
      exact ⟨Or.inl ⟨i, rfl, rfl⟩, rfl⟩
  rw [hfilter]
  exact Finset.sum_image (fun i _ j _ hij => (congrArg Prod.fst hij : i = j))

/-- Checked class rows prove the bound on the sum of the four profile classes at the cutoff. -/
theorem ClassCertificate.sound {c : Cell} {r : ClassIndex} {d : ClassCertificate} {x : Point}
    (h : d.ok c r = true) (hcs : ∀ f ∈ c.fourConstraints r, 0 ≤ f.val x)
    {Q : ClassIndex → ℝ → ℝ} (hzero : ∀ c t, t ≤ 0 → Q c t = 0)
    (hrow : ∀ wr ∈ d.rows, wr.row.shapeOK r = true → (∀ f ∈ wr.row.gates, 0 ≤ f.val x) →
      termsValue (wr.row.terms r) (fun f => Q f.1 (f.2.val x)) ≤ wr.row.cost.val x) :
    (∑ c, Q c (cutoff.val x)) ≤ ramp.val x := by
  simp only [ClassCertificate.ok, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨hrows, hcancel⟩, hzeroes⟩, hbound⟩ := h
  have hcost : d.cost.val x ≤ ramp.val x := by
    have hf := witness_sound hbound hcs
    simpa only [Form.val_sub, sub_nonneg] using hf
  calc
    (∑ c, Q c (cutoff.val x)) = termsValue (d.terms r) (fun f => Q f.1 (f.2.val x)) :=
      (termsValue_eq_classCutoffs hcancel (List.all_eq_true.mpr hzeroes) hcs hzero).symm
    _ ≤ d.cost.val x := by
      rw [ClassCertificate.terms, termsValue_classRows, ClassCertificate.cost, Form.val_sum, List.map_map]
      refine List.sum_le_sum fun wr hr => ?_
      have hok := hrows wr hr
      simp only [ClassWeightedRow.ok, Bool.and_eq_true, decide_eq_true_eq] at hok
      rw [Function.comp_apply, Form.val_smul]
      exact mul_le_mul_of_nonneg_left (hrow wr hr hok.1.2 (allGates_sound hcs hok.2))
        (by exact_mod_cast hok.1.1)
    _ ≤ ramp.val x := hcost

end Erdos361.Certificates.Row24Signed
