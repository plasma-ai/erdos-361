module

public import Erdos361.UpperBound.Rows.Row24.ParameterFourGrowth
public import Erdos361.UpperBound.Rows.Row24.ParameterFourWords
public import Erdos361.UpperBound.Rows.Row24.UnitSigned
import Erdos361.UpperBound.Rows.Row6.O2DonorData
import Erdos361.UpperBound.Shared.Profile
import Erdos361.UpperBound.Shared.Window
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Row 24: interpreting parameter-four certificate rows -/

@[expose] public section

open Filter Topology

namespace Erdos361.Row24

open Shared
open Certificates.Row24Signed

variable {U : Ultrafilter ℕ} {S : ℕ → AddSubmonoid ℕ} {P : ℝ → ℝ} {a s : ℝ}

/-- The parameter-four signed checker proves the ramp on the indicated donor box. -/
theorem profile_le_of_parameterFour_signed (hP : StandingProfile U S P a)
    (h420 : ∀ᶠ n in U, 420 ∣ n) (ha : 0 < a) (_hs : s ≤ 4 / 9)
    (D : PackingPrefix U S P a (s - 3 * a)) (hd : D.d = 1) (hk : D.k = 4)
    (hp : 0 < P (s - 3 * a))
    {cs : List Form} {cert : Certificate} (hok : cert.okWith cs Row.shapeParameterFourOK = true)
    (hcs : ∀ f ∈ cs, 0 ≤ f.val ⟨a, s, P (s - 3 * a), D.b - a⟩) :
    P s ≤ (5 * s - 1) / 11 := by
  have hword : ParameterFourCopyWords P a s D.b := parameterFour_copyWords hP h420 ha D hd hk hp
  let x : Point := ⟨a, s, P (s - 3 * a), D.b - a⟩
  have hz := profileZeroBelowScale U S P a hP.toIsProfile hP.scale
  have hstep := Row6.smallStep_above_prefixTop hP D.top_limit D.d_pos (by rw [hd]; decide)
    (by filter_upwards [D.members, D.step_const] with n h₁ h₂; exact ⟨h₁.2.2, h₂⟩)
  suffices h : P (cutoff.val x) ≤ ramp.val x by simpa only [val_cutoff, val_ramp, x] using h
  refine Certificate.soundWith (x := x) hok hcs (fun t ht => hz t (by linarith)) ?_
  rintro ⟨row, w, proofs⟩ _ hshape hg
  cases row with
  | mono u v =>
    have huv := hg (v.sub u) (by simp [Row.gates])
    simp only [Form.val_sub, sub_nonneg] at huv
    have hle := profile_monotone hP.toIsProfile huv
    simpa [Row.terms, termsValue, Row.cost, sub_eq_add_neg] using sub_nonpos.mpr hle
  | site u v =>
    have huv := hg (v.sub u) (by simp [Row.gates])
    simp only [Form.val_sub, sub_nonneg] at huv
    simpa [Row.terms, termsValue, Row.cost, sub_eq_add_neg] using profile_sub_le hP.toIsProfile huv
  | zeroUpper t =>
    have hlt := hg (least.sub t) (by simp [Row.gates])
    simp only [Form.val_sub, val_least, sub_nonneg, x] at hlt
    simpa [Row.terms, termsValue, Row.cost] using (hz (t.val x) hlt).le
  | zeroLower t =>
    simpa [Row.terms, termsValue, Row.cost] using neg_nonpos.mpr (profile_nonneg hP.toIsProfile (t.val x))
  | donorUpper t =>
    have ht := hg ((cutoff.sub (least.smul 3)).sub t) (by simp [Row.gates])
    simp only [Form.val_sub, val_cutoff, Form.val_smul, val_least, Rat.cast_ofNat, sub_nonneg, x] at ht
    simpa [Row.terms, termsValue, Row.cost, x] using profile_monotone hP.toIsProfile ht
  | donorLower t =>
    have ht := hg (t.sub (least.add span)) (by simp [Row.gates])
    simp only [Form.val_sub, Form.val_add, val_least, val_span, sub_nonneg, x] at ht
    have hle := profile_monotone hP.toIsProfile (show D.b ≤ t.val x by linarith)
    rw [← D.mass_eq] at hle
    simpa [Row.terms, termsValue, Row.cost, x] using neg_le_neg hle
  | purity u v w =>
    have hu := hg u (by simp [Row.gates])
    have hv := hg v (by simp [Row.gates])
    have hw' := hg w (by simp [Row.gates])
    have hbud := hg (((least.add (.const 1)).sub span).sub ((u.add v).add w)) (by simp [Row.gates])
    simp only [Form.val_sub, Form.val_add, val_least, val_span, Form.val_const, Rat.cast_one, x] at hbud
    have hle := packingDonor_purity_triple hP h420 ha D.b_ge
      (by linarith [D.b_le]) hstep hu hv hw' (by linarith)
    simpa [Row.terms, termsValue_append, windowTerms_value, Row.cost, x, add_assoc] using hle
  | donorSlope u =>
    have hu := hg ((least.add span).sub u) (by simp [Row.gates])
    simp only [Form.val_sub, Form.val_add, val_least, val_span, sub_nonneg, x] at hu
    have hle := profile_sub_le hP.toIsProfile (show u.val x ≤ D.b by linarith)
    rw [← D.mass_eq] at hle
    simp [Row.terms, termsValue, Row.cost, x]
    linarith
  | windowMono u v =>
    have huv := hg (v.sub u) (by simp [Row.gates])
    simp only [Form.val_sub, sub_nonneg] at huv
    have h := packingWindow_mono hP ha huv
    simp only [windowMass] at h
    simp [Row.terms, termsValue, Row.cost, windowTerms, x]
    linarith
  | growth h shift =>
    cases shift with
    | none =>
      simp only [Row.shapeParameterFourOK, decide_eq_true_eq] at hshape
      have hle := parameterFour_growth hP D hd hk hp (by omega) hshape.2
      simp [Row.terms, growthEnds, termsValue, Row.cost, x]
      linarith
    | least =>
      simp only [Row.shapeParameterFourOK, decide_eq_true_eq] at hshape
      have hle := (parameterFour_half_growth hP ha D hd hk hp hshape.1 hshape.2).1
      simp [Row.terms, growthEnds, termsValue, Row.cost, x]
      simp only [Nat.cast_add, Nat.cast_one, add_mul, one_mul] at hle
      linarith only [hle]
    | greatest =>
      simp only [Row.shapeParameterFourOK, decide_eq_true_eq] at hshape
      have hle := (parameterFour_half_growth hP ha D hd hk hp hshape.1 hshape.2).2
      simp [Row.terms, growthEnds, termsValue, Row.cost, x]
      simp only [Nat.cast_add, Nat.cast_one, add_mul, one_mul] at hle
      linarith only [hle]
  | fourCopies shape slots margin =>
    simp only [Row.shapeParameterFourOK, decide_eq_true_eq] at hshape
    let r (i : Fin slots.length) := slots[i.val].1
    let t (i : Fin slots.length) := slots[i.val].2.val x
    have hr : List.ofFn r = shape.copies :=
      (List.ofFn_getElem_eq_map slots Prod.fst).trans hshape.1
    have ht (i : Fin slots.length) : 0 ≤ t i := by
      apply hg
      simp only [Row.gates, List.append_assoc, List.mem_append]
      exact Or.inl (List.mem_map_of_mem (f := Prod.snd) (List.getElem_mem i.isLt))
    have hsum : (∑ i, t i) = (Form.sum (slots.map Prod.snd)).val x := by
      rw [Form.val_sum, List.map_map]
      simp only [t, ← List.ofFn_getElem_eq_map, List.sum_ofFn, Function.comp_apply]
    have hbud := hg ((least.add (.const 1)).sub (Form.sum (slots.map Prod.snd))) (by simp [Row.gates])
    have hlo := hg (((Form.const 1).sub (least.smul 9)).sub (.const margin)) (by simp [Row.gates])
    have hhi := hg ((((least.smul 9).add (mass.smul 45)).sub (.const 1)).sub (.const margin))
      (by simp [Row.gates])
    have hmargin : (0 : ℝ) < margin := by exact_mod_cast hshape.2
    simp only [Form.val_sub, Form.val_add, Form.val_smul, Form.val_const, val_least, val_mass,
      Rat.cast_one, Rat.cast_ofNat, x] at hlo hhi
    have hreach (i : Fin slots.length) : r i * D.b < t i := by
      have h := hg ((slots[i.val].2.sub ((least.add span).smul slots[i.val].1)).sub (.const margin))
        (by
          simp only [Row.gates, List.append_assoc, List.mem_append]
          exact Or.inr (Or.inr (List.mem_map_of_mem (List.getElem_mem i.isLt))))
      simp only [Form.val_sub, Form.val_add, Form.val_smul, Form.val_const, val_least, val_span,
        Rat.cast_natCast, x] at h
      rw [show a + (D.b - a) = D.b by ring] at h
      dsimp only [r, t]
      linarith
    have hle := hword shape r hr t ht hreach (by
      rw [hsum]
      simp only [Form.val_sub, Form.val_add, val_least, Form.val_const, Rat.cast_one, x] at hbud
      linarith) (by linarith) (by linarith)
    simp only [Row.terms, denseTerms_value, Row.cost, val_least, List.get_eq_getElem]
    rw [← List.sum_ofFn, List.ofFn_getElem_eq_map (slots.map Prod.snd)
      (fun f => windowMass P x.a (f.val x)), List.map_map]
    rw [← List.ofFn_getElem_eq_map slots ((fun f => windowMass P x.a (f.val x)) ∘ Prod.snd),
      List.sum_ofFn]
    exact hle
  | empty => simp [Row.shapeParameterFourOK] at hshape
  | emptyThree => simp [Row.shapeParameterFourOK] at hshape
  | filled => simp [Row.shapeParameterFourOK] at hshape
  | dense => simp [Row.shapeParameterFourOK] at hshape
  | pair => simp [Row.shapeParameterFourOK] at hshape
  | copies => simp [Row.shapeParameterFourOK] at hshape

end Erdos361.Row24
