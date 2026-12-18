module

public import Erdos361.Certificates.Row24Signed.ClassSound
public import Erdos361.UpperBound.Rows.Row24.DonorFourWords
public import Erdos361.UpperBound.Rows.Row24.UnitSigned
import Erdos361.UpperBound.Rows.Row6.O2DonorData
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Row 24: interpreting signed class certificates -/

@[expose] public section

open Filter Topology

namespace Erdos361.Row24

open Shared Row19
open Certificates.Row24Signed

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

def actualClass (mirror : Bool) (c : ClassIndex) : ℕ :=
  if mirror then (4 - c.val) % 4 else c.val

private theorem actualClass_lt (mirror : Bool) (c : ClassIndex) : actualClass mirror c < 4 := by
  cases mirror <;> fin_cases c <;> decide

private theorem actualClass_injective (mirror : Bool) : Function.Injective (actualClass mirror) := by
  intro c d h
  cases mirror <;> fin_cases c <;> fin_cases d <;> first | rfl | norm_num [actualClass] at h

private theorem actualClass_cast (mirror : Bool) (c : ClassIndex) :
    (actualClass mirror c : ZMod 4) = (if mirror then -1 else 1) * (c.val : ZMod 4) := by
  cases mirror <;> fin_cases c <;> decide

private theorem classProfile_actual_sum (hP : StandingProfile U S P a) (mirror : Bool) (u : ℝ) :
    (∑ c : ClassIndex, classProfile U S 4 (actualClass mirror c) u) = P u := by
  have h := sum_classProfile hP (d := 4) (by decide) u
  norm_num [Finset.sum_range_succ] at h
  cases mirror <;> (norm_num [Fin.sum_univ_four, actualClass]; linarith)

theorem val_leftFour (D : A10.PrefixDonor U S P a (s - 3 * a)) (hd : D.d = 4) (hk : D.k = 1)
    (h : ℕ) : (leftFour h).val ⟨a, s, P (s - 3 * a), D.b - a⟩ = D.left h := by
  norm_num [leftFour, A10.PrefixDonor.left, hd, hk]

theorem val_rightFour (D : A10.PrefixDonor U S P a (s - 3 * a)) (hd : D.d = 4) (hk : D.k = 1)
    (h : ℕ) : (rightFour h).val ⟨a, s, P (s - 3 * a), D.b - a⟩ = D.right h := by
  norm_num [rightFour, A10.PrefixDonor.right, hd, hk]

/-- A reflected gap has the compatibility after either class orientation. -/
theorem actualClass_gap {t : ℝ} (D : A10.PrefixDonor U S P a t) (hd : D.d = 4)
    {mirror : Bool} {r c : ClassIndex} (hr : actualClass mirror r = D.r.val)
    {h j : ℕ} (hm : (j * c.val + h * r.val) % 4 = 0) :
    (h : ZMod D.d) * D.r + (j : ZMod D.d) * (actualClass mirror c : ZMod D.d) = 0 := by
  let _ : NeZero D.d := ⟨D.d_pos.ne'⟩
  have hmod := (ZMod.natCast_eq_zero_iff (j * c.val + h * r.val) 4).mpr (Nat.dvd_of_mod_eq_zero hm)
  have h' : ((h * D.r.val + j * actualClass mirror c : ℕ) : ZMod 4) = 0 := by
    push_cast at hmod ⊢
    rw [← hr, actualClass_cast, actualClass_cast]
    calc
      _ = (if mirror then -1 else 1) * ((j : ZMod 4) * c.val + (h : ZMod 4) * r.val) := by ring
      _ = 0 := by rw [hmod, mul_zero]
  have hdiv := (ZMod.natCast_eq_zero_iff _ 4).mp h'
  have hD := (ZMod.natCast_eq_zero_iff (h * D.r.val + j * actualClass mirror c) D.d).mpr
    (by simpa only [← hd] using hdiv)
  push_cast at hD
  simpa only [ZMod.natCast_zmod_val] using hD

private theorem actualClass_filled {t : ℝ} (D : A10.PrefixDonor U S P a t) (hd : D.d = 4)
    {mirror : Bool} {r c : ClassIndex} (hr : actualClass mirror r = D.r.val)
    {h : ℕ} (hm : h * r.val % 4 = c.val) :
    ((h : ZMod D.d) * D.r).val = actualClass mirror c := by
  let _ : NeZero D.d := ⟨D.d_pos.ne'⟩
  have hmod := (ZMod.natCast_eq_natCast_iff' (h * r.val) c.val 4).mpr
    (by rw [Nat.mod_eq_of_lt c.isLt]; exact hm)
  have h' : ((h * D.r.val : ℕ) : ZMod 4) = (actualClass mirror c : ZMod 4) := by
    push_cast at hmod ⊢
    rw [← hr, actualClass_cast, actualClass_cast, ← hmod]
    ring
  have hcong := (ZMod.natCast_eq_natCast_iff' _ _ 4).mp h'
  have hD := (ZMod.natCast_eq_natCast_iff' (h * D.r.val) (actualClass mirror c) D.d).mpr
    (by simpa only [← hd] using hcong)
  push_cast at hD
  rw [ZMod.natCast_zmod_val] at hD
  rw [hD, ZMod.val_natCast]
  exact Nat.mod_eq_of_lt ((actualClass_lt mirror c).trans_le hd.ge)

/-- A checked class-resolved certificate forces the ramp for its actual step-four donor. -/
theorem profile_le_of_four_signed (hP : StandingProfile U S P a)
    (h420 : ∀ᶠ n in U, 420 ∣ n) (ha : 0 < a) (_hs : s ≤ 4 / 9)
    (D : A10.PrefixDonor U S P a (s - 3 * a)) (hd : D.d = 4) (hk : D.k = 1)
    (hp : 0 < P (s - 3 * a)) (hw : D.b - a ≤ 8 * P (s - 3 * a))
    {y : ℕ → ℕ} (hy : Tendsto (fun n => (y n : ℝ) / n) U (𝓝 D.b))
    (hdata : ∀ᶠ n in U, prefixMembers (S n) ⌊(s - 3 * a) * n⌋₊ ⊆
      Finset.Icc (leastPositive (S n)) (y n) ∧
      differenceStep (prefixMembers (S n) ⌊(s - 3 * a) * n⌋₊) (leastPositive (S n)) = D.d)
    {mirror : Bool} {r : ClassIndex} (hr : actualClass mirror r = D.r.val) (hr₀ : D.r.val ≠ 0)
    {c : Cell} {cert : ClassCertificate} (hok : cert.ok c r = true)
    (hcs : ∀ f ∈ c.fourConstraints r, 0 ≤ f.val ⟨a, s, P (s - 3 * a), D.b - a⟩) :
    P s ≤ (5 * s - 1) / 11 := by
  let x : Point := ⟨a, s, P (s - 3 * a), D.b - a⟩
  let Q (c : ClassIndex) := classProfile U S D.d (actualClass mirror c)
  have hsum (u : ℝ) : ∑ c, Q c u = P u := by
    simpa only [Q, hd] using classProfile_actual_sum hP mirror u
  have hstep := Row6.smallStep_above_prefixTop hP hy D.d_pos (by rw [hd]; decide) hdata
  have hleft (h : ℕ) : (leftFour h).val x = D.left h := val_leftFour D hd hk h
  have hright (h : ℕ) : (rightFour h).val x = D.right h := val_rightFour D hd hk h
  have hdvd : D.d ∣ 420 := by rw [hd]; decide
  have hD := classProfile_donor_rows hP ha.le D
  suffices h : (∑ c, Q c (cutoff.val x)) ≤ ramp.val x by simpa only [hsum, val_cutoff, val_ramp, x] using h
  refine ClassCertificate.sound (x := x) hok hcs (fun c u hu => classProfile_zero_below_scale hP _ _
    (hu.trans ha.le)) ?_
  rintro ⟨row, weight, proofs⟩ _ hshape hg
  cases row with
  | mono c u v =>
    have huv := hg (v.sub u) (by simp [ClassRow.gates])
    simp only [Form.val_sub, sub_nonneg] at huv
    simpa [ClassRow.terms, termsValue, ClassRow.cost, sub_eq_add_neg, Q] using
      sub_nonpos.mpr (classProfile_mono hP D.d (actualClass mirror c) huv)
  | site c u v =>
    have huv := hg (v.sub u) (by simp [ClassRow.gates])
    simp only [Form.val_sub, sub_nonneg] at huv
    simpa [ClassRow.terms, termsValue, ClassRow.cost, sub_eq_add_neg, Q, div_eq_mul_inv, mul_comm, hd] using
      classProfile_site hP ha.le D.d_pos (actualClass mirror c) huv
  | zero c u =>
    have hu := hg (least.sub u) (by simp [ClassRow.gates])
    simp only [Form.val_sub, val_least, x, sub_nonneg] at hu
    have hz := classProfile_zero_below_scale hP D.d (actualClass mirror c)
      (show u.val x ≤ a from hu)
    simpa [ClassRow.terms, termsValue, ClassRow.cost, Q, x] using hz.le
  | zeroDonor c u =>
    simp only [ClassRow.shapeOK, decide_eq_true_eq] at hshape
    have hu := hg ((cutoff.sub (least.smul 3)).sub u) (by simp [ClassRow.gates])
    simp only [Form.val_sub, val_cutoff, Form.val_smul, val_least, Rat.cast_ofNat, x, sub_nonneg] at hu
    have hc : actualClass mirror c ≠ D.r.val := by
      rw [← hr]
      exact fun h => hshape (actualClass_injective mirror h)
    have hz := classProfile_eq_donor_prefix hP D (actualClass mirror c)
      (show u.val x ≤ s - 3 * a from hu)
    rw [ite_eq_right hc] at hz
    simpa [ClassRow.terms, termsValue, ClassRow.cost, Q, x] using hz.le
  | donorUpper u =>
    have hu := hg ((cutoff.sub (least.smul 3)).sub u) (by simp [ClassRow.gates])
    simp only [Form.val_sub, val_cutoff, Form.val_smul, val_least, Rat.cast_ofNat, x, sub_nonneg] at hu
    simpa [ClassRow.terms, termsValue, ClassRow.cost, Q, hr, x] using hD.1 _ hu
  | donorLower u =>
    have hu := hg (u.sub (least.add span)) (by simp [ClassRow.gates])
    simp only [Form.val_sub, Form.val_add, val_least, val_span, x, sub_nonneg] at hu
    have hm := hD.2.1 (u.val x) (by linarith)
    simpa [ClassRow.terms, termsValue, ClassRow.cost, Q, hr, x] using neg_le_neg hm
  | donorSlope u =>
    have hu := hg ((least.add span).sub u) (by simp [ClassRow.gates])
    simp only [Form.val_sub, Form.val_add, val_least, val_span, x, sub_nonneg] at hu
    have hm := hD.2.2 (u.val x) (by linarith)
    have hdR : (D.d : ℝ) = 4 := by exact_mod_cast hd
    rw [hdR] at hm
    simp [ClassRow.terms, termsValue, ClassRow.cost, Q, hr, x]
    dsimp [x] at hm
    linarith only [hm]
  | empty c u v h j =>
    simp only [ClassRow.shapeOK, decide_eq_true_eq] at hshape
    have huv := hg (v.sub u) (by simp [ClassRow.gates])
    have hu := hg (u.sub (((Form.const 1).sub (rightFour h)).smul (1 / (j : ℚ))))
      (by simp [ClassRow.gates])
    have hv := hg ((((Form.const 1).sub (leftFour h)).smul (1 / (j : ℚ))).sub v)
      (by simp [ClassRow.gates])
    simp only [Form.val_sub, sub_nonneg] at huv
    simp only [Form.val_sub, Form.val_smul, Form.val_const, Rat.cast_div, Rat.cast_one,
      Rat.cast_natCast, hright, one_div_mul_eq_div, sub_nonneg] at hu
    simp only [Form.val_sub, Form.val_smul, Form.val_const, Rat.cast_div, Rat.cast_one,
      Rat.cast_natCast, hleft, one_div_mul_eq_div, sub_nonneg] at hv
    have h := classProfile_eq_of_donor_gap hP h420 ha.le D hdvd
      (by simpa [hk] using hshape.1) hshape.2.1 (actualClass_gap D hd hr hshape.2.2) huv hu hv
    simp [ClassRow.terms, termsValue, ClassRow.cost, Q, h]
  | filled c u v h =>
    simp only [ClassRow.shapeOK, decide_eq_true_eq] at hshape
    have huv := hg (v.sub u) (by simp [ClassRow.gates])
    have hu := hg (u.sub (leftFour h)) (by simp [ClassRow.gates])
    have hv := hg ((rightFour h).sub v) (by simp [ClassRow.gates])
    simp only [Form.val_sub, sub_nonneg] at huv
    simp only [Form.val_sub, hleft, sub_nonneg] at hu
    simp only [Form.val_sub, hright, sub_nonneg] at hv
    have h := classProfile_eq_of_donor_fill hP D hd (by simpa [hk] using hshape.1) huv hu hv
    rw [actualClass_filled D hd hr hshape.2] at h
    simp [ClassRow.terms, termsValue, ClassRow.cost, Q, hd]
    linarith
  | purity u v w =>
    have hu := hg u (by simp [ClassRow.gates])
    have hv := hg v (by simp [ClassRow.gates])
    have hw := hg w (by simp [ClassRow.gates])
    have hbud := hg (((least.add (.const 1)).sub span).sub ((u.add v).add w)) (by simp [ClassRow.gates])
    simp only [Form.val_sub, Form.val_add, val_least, val_span, Form.val_const, Rat.cast_one, x] at hbud
    have h := packingDonor_purity_triple hP h420 ha D.b_ge (by linarith [D.b_le])
      hstep hu hv hw (by linarith)
    simpa [ClassRow.terms, allClassTerms_value _ x Q P hsum, termsValue_append, windowTerms_value,
      ClassRow.cost, x, add_assoc] using h
  | dense ts i j =>
    simp only [ClassRow.shapeOK, decide_eq_true_eq] at hshape
    obtain ⟨hi, hj, hij⟩ := hshape
    let v (l : Fin ts.length) := ts[l.val].val x
    have hv (l : Fin ts.length) : 0 ≤ v l := hg (ts[l.val]) (by simp [ClassRow.gates])
    have hbud := hg ((least.add (.const 1)).sub (Form.sum ts)) (by simp [ClassRow.gates])
    simp only [Form.val_sub, Form.val_add, val_least, Form.val_const, Rat.cast_one, x] at hbud
    have hsum' : (∑ l, v l) = (Form.sum ts).val x := by
      simp only [v, Form.val_sum, ← List.ofFn_getElem_eq_map, List.sum_ofFn]
    have hreach (l : ℕ) (hl : l ∈ [i, j]) (hlt : l < ts.length) : D.b ≤ v ⟨l, hlt⟩ := by
      have hmem := List.mem_map_of_mem (f := fun l => (ts.getD l (.const 0)).sub (least.add span)) hl
      have ht := hg ((ts.getD l (.const 0)).sub (least.add span))
        (by simp only [ClassRow.gates, List.mem_append, hmem, or_true])
      rw [List.getD_eq_getElem _ _ hlt] at ht
      simp only [Form.val_sub, Form.val_add, val_least, val_span, x] at ht
      change D.b ≤ (ts[l]).val x
      linarith
    have h := stepFour_word_le hP h420 ha (by linarith [D.b_le, D.b_ge]) D hd hr₀ hp hw hy
      (hdata.mono fun _ hn => hn.1) v hv (by rw [hsum']; linarith) (i := ⟨i, hi⟩) (j := ⟨j, hj⟩)
      (fun h => hij (congrArg Fin.val h)) (hreach i (by simp) hi) (hreach j (by simp) hj)
    simpa [ClassRow.terms, allClassTerms_value _ x Q P hsum, denseTerms_value, ClassRow.cost, v, x] using h

end Erdos361.Row24
